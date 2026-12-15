import subprocess
import tempfile
import unittest
from pathlib import Path

from scope import changes, select


class PackageScope(unittest.TestCase):
    def test_selection(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            a, b = root/"erdos/a", root/"conjectures/b"
            for p in (a, b):
                p.mkdir(parents=True)
            self.assertEqual(select(["README.md", "erdos/README.md"], root), set())
            self.assertEqual(select(["erdos/a/lean/A/Main.lean", "README.md"], root), {a})
            self.assertEqual(select(["erdos/a/meta.json", "conjectures/b/verify.py"], root), {a, b})
            for paths in (None, ["erdos/deleted/meta.json"], ["scripts/common.py"],
                          [".github/workflows/verify.yml"], ["lean-toolchain"]):
                self.assertIsNone(select(paths, root))

    def test_event_ranges(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            def git(*args):
                return subprocess.check_output(["git", "-c", "user.name=CI",
                                                "-c", "user.email=ci@example.invalid", *args],
                                               cwd=root).decode().strip()
            git("init", "-q", "-b", "main")
            def commit(file):
                path = root/file
                path.parent.mkdir(exist_ok=True, parents=True)
                path.write_text("test")
                git("add", ".")
                git("commit", "-qm", "test")
                return git("rev-parse", "HEAD")
            base = commit("README.md")
            first = commit("erdos/a/Proof.lean")
            head = commit("conjectures/b/verify.py")
            payload = {"before": base, "pull_request": {"base": {"sha": first}}}
            self.assertEqual(changes("pull_request", payload, head, root), ["conjectures/b/verify.py"])
            self.assertEqual(set(changes("push", payload, head, root)),
                             {"erdos/a/Proof.lean", "conjectures/b/verify.py"})
            self.assertIsNone(changes("workflow_dispatch", {}, head, root))
            for bad in ("0"*40, "f"*40, "bad"):
                self.assertIsNone(changes("push", {"before": bad}, head, root))

    def test_full_run_inventory(self):
        from unittest.mock import patch
        from scope import scope
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            event = root/"payload.json"
            event.write_text("{}")
            env = dict(GITHUB_EVENT_PATH=str(event), GITHUB_EVENT_NAME="workflow_dispatch",
                       GITHUB_SHA="a"*40)
            legacy = root/"erdos/erdos-18"
            legacy.mkdir(parents=True)
            (legacy/"README.md").touch()
            with patch.dict("os.environ", env), patch("scope.Path.cwd", return_value=root):
                self.assertEqual(scope(), {legacy})
                (legacy/"Proof.lean").touch()
                self.assertRaises(SystemExit, scope)
                (legacy/"meta.json").touch()
                new = root/"conjectures/new"
                new.mkdir(parents=True)
                self.assertRaises(SystemExit, scope)
                (new/"verify.py").touch()
                self.assertEqual(scope(), {legacy, new})
