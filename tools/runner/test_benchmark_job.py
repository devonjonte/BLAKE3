"""Tests for runner.benchmark single-layout and multi-layout (`layouts`) routing."""
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import runner


class FakeRun:
    def __init__(
        self,
        work: Path,
        *,
        machine_dir: str = "AppleM6.darwin27",
        preexist: bool = False,
        fail_code: int | None = None,
        dirty_before_fail: bool = False,
    ):
        self.work = work
        self.machine_dir = machine_dir
        self.preexist = preexist
        self.fail_code = fail_code
        self.dirty_before_fail = dirty_before_fail
        self.commands = []
        self.record_calls = 0

    def _seed_tracked(self, bench: Path):
        existing = bench / "benchmark-results" / self.machine_dir
        existing.mkdir(parents=True, exist_ok=True)
        (existing / "bench-hashes.samples.tsv").write_text("# old samples\n", encoding="utf-8")
        (existing / "bench-hashes.chart.svg").write_text("<svg>stale</svg>\n", encoding="utf-8")

    def checkouts(self, fork_commit, bench_commit):
        fork = self.work / "fork"
        bench = self.work / "bench"
        fork.mkdir(parents=True, exist_ok=True)
        bench.mkdir(parents=True, exist_ok=True)
        if self.preexist:
            self._seed_tracked(bench)
        return fork, bench

    def run(self, cmd, cwd=None, capture=False):
        cwd_path = Path(cwd) if cwd else None
        self.commands.append((list(cmd), cwd_path))
        if "build-against" in cmd:
            return "/tmp/bench-exe\n"
        if "record" in cmd:
            out_dir = cwd_path / "benchmark-results" / self.machine_dir
            if self.fail_code is not None:
                if self.dirty_before_fail:
                    out_dir.mkdir(parents=True, exist_ok=True)
                    (out_dir / "bench-hashes.samples.tsv").write_text("# partial\n", encoding="utf-8")
                    (out_dir / "untracked.tmp").write_text("junk\n", encoding="utf-8")
                raise subprocess.CalledProcessError(self.fail_code, cmd)
            self.record_calls += 1
            out_dir.mkdir(parents=True, exist_ok=True)
            (out_dir / "bench-hashes.samples.tsv").write_text(f"# pooled call {self.record_calls}\n", encoding="utf-8")
            (out_dir / "bench-hashes.map.html").write_text(f"<html>map {self.record_calls}</html>\n", encoding="utf-8")
        elif cmd == ["git", "checkout", "--force", "--quiet", "HEAD"]:
            if self.preexist:
                self._seed_tracked(cwd_path)
        elif cmd[:2] == ["git", "clean"] and cmd[-1] == "benchmark-results":
            res = cwd_path / "benchmark-results" / self.machine_dir
            if res.is_dir():
                keep = {"bench-hashes.samples.tsv", "bench-hashes.chart.svg"} if self.preexist else set()
                for child in list(res.iterdir()):
                    if child.name not in keep:
                        child.unlink()
        return "" if capture else None


class BenchmarkJobTests(unittest.TestCase):
    def test_single_layout_legacy_path_unchanged(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            run = FakeRun(root / "work")
            out = root / "out"
            out.mkdir()
            job = {"type": "benchmark", "fork_commit": "a" * 40, "bench_commit": "b" * 40, "flags": ["--all"]}
            self.assertEqual(runner.benchmark(job, run, root / "work", out), "ok")
            self.assertTrue(any("build-against" in cmd for cmd, _ in run.commands))
            self.assertTrue(any(cmd == ["/tmp/bench-exe", "--all"] and cwd == out for cmd, cwd in run.commands))

    def test_multi_layout_copies_only_written_files_not_stale_tracked_files(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            run = FakeRun(root / "work", machine_dir="AppleM6.darwin27", preexist=True)
            out = root / "out"
            out.mkdir()
            job = {
                "type": "benchmark",
                "fork_commit": "a" * 40,
                "bench_commit": "b" * 40,
                "flags": ["--all"],
                "layouts": 4,
                "keep_layouts": True,
            }
            self.assertEqual(runner.benchmark(job, run, root / "work", out), "ok")
            record_cmd, record_cwd = next((c, d) for c, d in run.commands if "record" in c)
            self.assertEqual(record_cwd, root / "work" / "bench")
            self.assertEqual(
                record_cmd,
                [
                    "cargo", "run", "--release", "--quiet", "--",
                    "record", "--fork", str((root / "work" / "fork").resolve()),
                    "--layouts", "4", "--when-quiet",
                    "--keep", str((out / "layout-runs").resolve()), "--all",
                ],
            )
            dest = out / "benchmark-results" / "AppleM6.darwin27"
            self.assertEqual((dest / "bench-hashes.samples.tsv").read_text(encoding="utf-8"), "# pooled call 1\n")
            self.assertEqual((dest / "bench-hashes.map.html").read_text(encoding="utf-8"), "<html>map 1</html>\n")
            # Untouched tracked stale chart from bench_commit must NOT be copied.
            self.assertFalse((dest / "bench-hashes.chart.svg").exists())
            self.assertTrue(any(c == ["git", "checkout", "--force", "--quiet", "HEAD"] for c, _ in run.commands))
            self.assertTrue(any(c[:2] == ["git", "clean"] and c[-1] == "benchmark-results" for c, _ in run.commands))

    def test_multi_layout_repeat_and_relative_paths_resolve_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            prev_cwd = os.getcwd()
            os.chdir(root)
            try:
                rel_work = Path("rel-work")
                rel_out = Path("rel-out")
                rel_out.mkdir()
                run = FakeRun(rel_work, machine_dir="AppleM4.darwin26", preexist=True)
                job = {
                    "type": "benchmark",
                    "fork_commit": "a" * 40,
                    "bench_commit": "b" * 40,
                    "layouts": 4,
                    "keep_layouts": True,
                    "repeat": 2,
                }
                self.assertEqual(runner.benchmark(job, run, rel_work, rel_out), "ok")
            finally:
                os.chdir(prev_cwd)
            record_cmds = [c for c, _ in run.commands if "record" in c]
            self.assertEqual(len(record_cmds), 2)
            for idx, cmd in enumerate(record_cmds, start=1):
                fork_arg = cmd[cmd.index("--fork") + 1]
                keep_arg = cmd[cmd.index("--keep") + 1]
                self.assertEqual(fork_arg, str((root / "rel-work" / "fork").resolve()))
                self.assertEqual(keep_arg, str((root / "rel-out" / f"run-{idx}" / "layout-runs").resolve()))
                dest = root / "rel-out" / f"run-{idx}" / "benchmark-results" / "AppleM4.darwin26"
                self.assertEqual((dest / "bench-hashes.samples.tsv").read_text(encoding="utf-8"), f"# pooled call {idx}\n")
                self.assertFalse((dest / "bench-hashes.chart.svg").exists())
            checkout_count = sum(1 for c, _ in run.commands if c == ["git", "checkout", "--force", "--quiet", "HEAD"])
            clean_count = sum(1 for c, _ in run.commands if c[:2] == ["git", "clean"] and c[-1] == "benchmark-results")
            self.assertEqual(checkout_count, 2)
            self.assertEqual(clean_count, 2)

    def test_multi_layout_busy_exit_2_returns_no_verdict_and_cleans(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            run = FakeRun(root / "work", fail_code=2)
            out = root / "out"
            out.mkdir()
            job = {"type": "benchmark", "fork_commit": "a" * 40, "bench_commit": "b" * 40, "layouts": 4}
            self.assertEqual(runner.benchmark(job, run, root / "work", out), "no verdict")
            self.assertTrue(any(c == ["git", "checkout", "--force", "--quiet", "HEAD"] for c, _ in run.commands))
            self.assertTrue(any(c[:2] == ["git", "clean"] and c[-1] == "benchmark-results" for c, _ in run.commands))

    def test_multi_layout_non_2_error_reraises_and_still_cleans_bench(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            run = FakeRun(root / "work", preexist=True, fail_code=1, dirty_before_fail=True)
            out = root / "out"
            out.mkdir()
            job = {"type": "benchmark", "fork_commit": "a" * 40, "bench_commit": "b" * 40, "layouts": 4}
            with self.assertRaises(subprocess.CalledProcessError) as ctx:
                runner.benchmark(job, run, root / "work", out)
            self.assertEqual(ctx.exception.returncode, 1)
            bench_dir = root / "work" / "bench" / "benchmark-results" / "AppleM6.darwin27"
            self.assertEqual((bench_dir / "bench-hashes.samples.tsv").read_text(encoding="utf-8"), "# old samples\n")
            self.assertFalse((bench_dir / "untracked.tmp").exists())
            self.assertTrue(any(c == ["git", "checkout", "--force", "--quiet", "HEAD"] for c, _ in run.commands))
            self.assertTrue(any(c[:2] == ["git", "clean"] and c[-1] == "benchmark-results" for c, _ in run.commands))

    def test_multi_layout_validation_rejects_bad_layouts_and_conflicts(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            out.mkdir()
            base = {"type": "benchmark", "fork_commit": "a" * 40, "bench_commit": "b" * 40}
            for bad in (1, 5, 0, True, "4"):
                with self.assertRaises(AssertionError):
                    runner.benchmark({**base, "layouts": bad}, FakeRun(root / "w"), root / "w", out)
            for conflict in ({"rounds": 4}, {"train": [100, 3]}, {"nonstop_visits": 2}):
                with self.assertRaises(AssertionError):
                    runner.benchmark({**base, "layouts": 4, **conflict}, FakeRun(root / "w"), root / "w", out)
            with self.assertRaises(AssertionError):
                runner.benchmark({**base, "keep_layouts": True}, FakeRun(root / "w"), root / "w", out)


if __name__ == "__main__":
    unittest.main()
