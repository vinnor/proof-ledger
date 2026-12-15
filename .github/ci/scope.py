"""Select whole, independent proof packages from the checked-out revision."""
import json
import os
import re
import subprocess
from pathlib import Path

CATEGORIES = ("conjectures", "erdos")
CATALOGUES = {"README.md", "erdos/README.md", "conjectures/README.md"}


def changes(event, payload, head, root):
    if event == "pull_request":
        base = payload["pull_request"]["base"]["sha"]
    elif event == "push":
        base = payload["before"]
    else:
        return None
    if not re.fullmatch("[0-9a-f]{40}", base) or base == "0" * 40:
        return None
    try:
        def git(*args):
            return subprocess.check_output(["git", *args], cwd=root, stderr=subprocess.PIPE)
        # On a PR the tested tree is the synthetic merge, including base updates.
        if git("rev-parse", "HEAD").decode().strip() != head:
            return None
        git("merge-base", "--is-ancestor", base, head)
        raw = git("diff", "--no-renames", "--name-only", "-z", base, head, "--")
        return [p.decode() for p in raw.split(b"\0") if p]
    except (subprocess.CalledProcessError, UnicodeError):
        return None


def select(paths, root):
    if paths is None:
        return None
    changed = set()
    for name in paths:
        if name in CATALOGUES:
            continue
        parts = name.split("/")
        if len(parts) < 3 or parts[0] not in CATEGORIES or parts[1].startswith("."):
            return None  # Shared inputs and workflow changes require a full run.
        package = root / parts[0] / parts[1]
        if not package.is_dir():
            return None  # Removed or renamed package.
        changed.add(package)
    return changed


def scope():
    root = Path.cwd()
    payload = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    paths = changes(os.environ["GITHUB_EVENT_NAME"], payload, os.environ["GITHUB_SHA"], root)
    chosen = select(paths, root)
    if chosen is None:
        chosen = {p for base in CATEGORIES for p in (root/base).glob("*")
                  if p.is_dir() and not p.name.startswith(".")}
        print("Full verification")
    for package in sorted(chosen):
        # Historical catalogue-only entry. Never exempt any additional files.
        if package == root/"erdos/erdos-18" and set(package.iterdir()) == {package/"README.md"}:
            continue
        if not (package / "meta.json").is_file():
            if any(package.rglob("*.lean")) or not (package / "verify.py").is_file():
                raise SystemExit(f"Missing verification entry point: {package.name!r}")
    print("Selected packages:", sorted(p.relative_to(root).as_posix() for p in chosen))
    return chosen
