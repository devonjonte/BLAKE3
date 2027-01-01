"""Tests for `tools/verify/api/proc.py` stdlib POSIX process-group timeout helper."""
from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest

API = Path(__file__).resolve().parent / "api"
if str(API) not in sys.path:
    sys.path.insert(0, str(API))

import proc  # noqa: E402


def _pid_alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    # Minimal containers may leave a dead grandchild as a zombie until PID 1 reaps it.
    stat = Path(f"/proc/{pid}/stat")
    if stat.is_file():
        try:
            after_comm = stat.read_text(encoding="ascii", errors="replace").rsplit(")", 1)[1].split()
            if after_comm and after_comm[0] == "Z":
                return False
        except OSError:
            return False
    return True


def _wait_pid_dead(pid: int, timeout: float = 1.0) -> bool:
    """Wait briefly for PID 1 / kernel exit teardown to reap a SIGKILLed grandchild.
    On macOS XNU, `os.killpg(pgid, 0)` can return ESRCH ~1 ms before PID 1 finishes
    reaping the exiting grandchild from `allproc`."""
    deadline = time.monotonic() + timeout
    while _pid_alive(pid) and time.monotonic() < deadline:
        time.sleep(0.02)
    return not _pid_alive(pid)


class ProcBoundedTests(unittest.TestCase):
    def test_fast_command_returns_stdout_and_exit_code(self) -> None:
        res = proc.run_bounded(
            [sys.executable, "-c", "print('hello')"],
            timeout=5,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        self.assertEqual(res.returncode, 0)
        self.assertEqual(res.stdout.strip(), "hello")

        # timeout=None runs unbounded and preserves stdout + exit code.
        unbounded = proc.run_bounded(
            [sys.executable, "-c", "print('unbounded')"],
            timeout=None,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        self.assertEqual(unbounded.returncode, 0)
        self.assertEqual(unbounded.stdout.strip(), "unbounded")

        fail = proc.run_bounded([sys.executable, "-c", "raise SystemExit(7)"], timeout=5)
        self.assertEqual(fail.returncode, 7)

    def test_timeout_sends_sigterm_before_sigkill_and_reports_timeout(self) -> None:
        # A child catching SIGTERM and exiting 0 cleanly within kill_after must observe
        # SIGTERM (proving we do not skip straight to SIGKILL) while run_bounded still
        # reports 124 and check_output_bounded raises TimeoutExpired.
        with tempfile.TemporaryDirectory() as td:
            marker1 = Path(td) / "term1.txt"
            marker2 = Path(td) / "term2.txt"
            cmd1 = [
                "/bin/sh",
                "-c",
                'trap \'printf "caught\\n" > "$1"; kill $pid 2>/dev/null || true; exit 0\' TERM; sleep 10 & pid=$!; wait $pid',
                "_",
                str(marker1),
            ]
            res = proc.run_bounded(
                cmd1,
                timeout=0.3,
                kill_after=1.0,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
            )
            self.assertEqual(res.returncode, 124)
            self.assertTrue(marker1.is_file(), "child did not receive SIGTERM before SIGKILL")
            self.assertEqual(marker1.read_text().strip(), "caught")

            cmd2 = [
                "/bin/sh",
                "-c",
                'trap \'printf "caught2\\n" > "$1"; kill $pid 2>/dev/null || true; exit 0\' TERM; sleep 10 & pid=$!; wait $pid',
                "_",
                str(marker2),
            ]
            with self.assertRaises(subprocess.TimeoutExpired):
                proc.check_output_bounded(cmd2, timeout=0.3, kill_after=1.0, text=True)
            self.assertTrue(marker2.is_file(), "check_output_bounded child did not receive SIGTERM")
            self.assertEqual(marker2.read_text().strip(), "caught2")

    def test_timeout_kills_sigterm_ignoring_grandchild_and_returns_124(self) -> None:
        # Spawn a child that spawns a grandchild ignoring SIGTERM and atomically writing its PID.
        # Both stdout=PIPE and stdout=file paths must kill the entire process group with zero survivors.
        with tempfile.TemporaryDirectory() as td:
            for use_file in (False, True):
                pid_file = Path(td) / f"grandchild_{int(use_file)}.pid"
                outer_cmd = [
                    "/bin/sh",
                    "-c",
                    (
                        '/bin/sh -c \'trap "" TERM; '
                        'printf "%s\\n" "$$" > "$1.tmp"; mv "$1.tmp" "$1"; '
                        'while :; do sleep 1; done\' _ "$1" &\n'
                        "wait\n"
                    ),
                    "_",
                    str(pid_file),
                ]
                if use_file:
                    log_path = Path(td) / "out.log"
                    with log_path.open("wb") as fh:
                        res = proc.run_bounded(
                            outer_cmd,
                            timeout=0.5,
                            kill_after=0.2,
                            stdout=fh,
                            stderr=fh,
                        )
                else:
                    res = proc.run_bounded(
                        outer_cmd,
                        timeout=0.5,
                        kill_after=0.2,
                        stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT,
                        text=True,
                    )
                self.assertEqual(res.returncode, 124)
                self.assertTrue(pid_file.is_file(), "grandchild did not start before timeout")
                gc_pid = int(pid_file.read_text().strip())
                self.assertTrue(_wait_pid_dead(gc_pid), f"grandchild {gc_pid} survived killpg")

    def test_check_output_bounded_success_error_and_timeout(self) -> None:
        out = proc.check_output_bounded([sys.executable, "-c", "print('ok')"], timeout=5, text=True)
        self.assertEqual(out.strip(), "ok")

        with self.assertRaises(subprocess.CalledProcessError) as ctx:
            proc.check_output_bounded([sys.executable, "-c", "raise SystemExit(3)"], timeout=5, text=True)
        self.assertEqual(ctx.exception.returncode, 3)

        # Natural exit code 124 must raise CalledProcessError(124), not TimeoutExpired.
        with self.assertRaises(subprocess.CalledProcessError) as ctx124:
            proc.check_output_bounded([sys.executable, "-c", "raise SystemExit(124)"], timeout=5, text=True)
        self.assertEqual(ctx124.exception.returncode, 124)

        with self.assertRaises(subprocess.TimeoutExpired):
            proc.check_output_bounded(
                [sys.executable, "-c", "import time; time.sleep(30)"],
                timeout=0.2,
                kill_after=0.1,
                text=True,
            )

    def test_no_external_gnu_timeout_invocations_remain_in_api(self) -> None:
        for py in sorted(API.glob("*.py")):
            txt = py.read_text(encoding="utf-8")
            self.assertNotIn("'timeout', '-k'", txt, f"{py.name} still calls external GNU timeout")
            self.assertNotIn('"timeout", "-k"', txt, f"{py.name} still calls external GNU timeout")


if __name__ == "__main__":
    unittest.main()
