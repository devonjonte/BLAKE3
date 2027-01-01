"""Bounded-runtime subprocess execution using POSIX process groups.

Replaces external GNU `timeout -k` (`brew install coreutils` on macOS) across
`tools/verify/api/` using Python's standard library alone: every command runs in
its own POSIX session/process group (`start_new_session=True`), receives SIGTERM
across the whole process group on timeout, and escalates to SIGKILL after
`kill_after` seconds with zero surviving child/grandchild processes.
"""
from __future__ import annotations

import os
import signal
import subprocess
import time


def _pg_alive(pgid: int) -> bool:
    try:
        os.killpg(pgid, 0)
        return True
    except (ProcessLookupError, PermissionError):
        return False


def _signal_pg(pgid: int, sig: int) -> None:
    try:
        os.killpg(pgid, sig)
    except (ProcessLookupError, PermissionError):
        pass


def _kill_pg_hard(proc: subprocess.Popen, pgid: int) -> None:
    _signal_pg(pgid, signal.SIGKILL)
    if proc.poll() is None:
        try:
            proc.kill()
        except OSError:
            pass


def _terminate_pg(proc: subprocess.Popen, kill_after: float) -> tuple[object, object]:
    pgid = proc.pid
    grace = max(kill_after, 0.0)
    deadline = time.monotonic() + grace
    _signal_pg(pgid, signal.SIGTERM)
    try:
        out, err = proc.communicate(timeout=grace)
    except subprocess.TimeoutExpired:
        _kill_pg_hard(proc, pgid)
        out, err = proc.communicate()
    except BaseException:
        _kill_pg_hard(proc, pgid)
        raise
    # If stdout/stderr went to files (not PIPEs), a grandchild ignoring SIGTERM may
    # outlive the leader. Wait up to the remaining grace period, then SIGKILL the group.
    try:
        while _pg_alive(pgid) and time.monotonic() < deadline:
            time.sleep(0.05)
    except BaseException:
        _kill_pg_hard(proc, pgid)
        raise
    if _pg_alive(pgid):
        _kill_pg_hard(proc, pgid)
        # Brief bounded reap pause so callers observe the group gone immediately.
        reap_end = time.monotonic() + 0.5
        while _pg_alive(pgid) and time.monotonic() < reap_end:
            time.sleep(0.02)
    return out, err


def _run_bounded(
    cmd,
    *,
    timeout: float | None = None,
    kill_after: float = 2.0,
    cwd=None,
    env=None,
    stdin=None,
    stdout=None,
    stderr=None,
    text: bool = False,
) -> tuple[subprocess.CompletedProcess, bool]:
    with subprocess.Popen(
        cmd,
        cwd=cwd,
        env=env,
        stdin=stdin,
        stdout=stdout,
        stderr=stderr,
        text=text,
        start_new_session=True,
    ) as proc:
        try:
            out, err = proc.communicate(timeout=timeout)
            return subprocess.CompletedProcess(cmd, proc.returncode, out, err), False
        except subprocess.TimeoutExpired:
            out, err = _terminate_pg(proc, kill_after)
            return subprocess.CompletedProcess(cmd, 124, out, err), True
        except BaseException:
            _terminate_pg(proc, 0.2)
            raise


def run_bounded(
    cmd,
    *,
    timeout: float | None = None,
    kill_after: float = 2.0,
    cwd=None,
    env=None,
    stdin=None,
    stdout=None,
    stderr=None,
    text: bool = False,
) -> subprocess.CompletedProcess:
    """Run `cmd` in its own POSIX process group.

    Returns a `subprocess.CompletedProcess`. If `timeout` expires, terminates the
    entire process group (SIGTERM, then SIGKILL after `kill_after` seconds) and
    returns exit code `124` (matching GNU `timeout -k`).
    """
    res, _ = _run_bounded(
        cmd,
        timeout=timeout,
        kill_after=kill_after,
        cwd=cwd,
        env=env,
        stdin=stdin,
        stdout=stdout,
        stderr=stderr,
        text=text,
    )
    return res


def check_output_bounded(
    cmd,
    *,
    timeout: float,
    kill_after: float = 2.0,
    cwd=None,
    env=None,
    stderr=None,
    text: bool = False,
):
    """Like `subprocess.check_output`, but enforces a POSIX process-group timeout
    (raising `subprocess.TimeoutExpired` on timeout and `CalledProcessError` on
    non-zero exit)."""
    res, timed_out = _run_bounded(
        cmd,
        timeout=timeout,
        kill_after=kill_after,
        cwd=cwd,
        env=env,
        stdout=subprocess.PIPE,
        stderr=stderr,
        text=text,
    )
    if timed_out:
        raise subprocess.TimeoutExpired(cmd, timeout, output=res.stdout, stderr=res.stderr)
    if res.returncode != 0:
        raise subprocess.CalledProcessError(res.returncode, cmd, output=res.stdout, stderr=res.stderr)
    return res.stdout
