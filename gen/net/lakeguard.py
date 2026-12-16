"""The one gate in front of every `lake` invocation from Python (standard library only).

`lake` fetches the packages of `lake-manifest.json` from the network when `<root>/.lake/packages`
lacks them: a test or tool started with a fresh git worktree as its root clones Mathlib (about
6 GB) without asking. Every caller goes through `run`, or calls `require_packages` first; when
a package directory is missing it raises `LakeRefused` and never starts `lake`. Tests that need
lake skip with `skip_reason(root)`.
"""
import json
import pathlib
import subprocess

MESSAGE = ("refusing to run lake here: packages are not present (this would fetch from the "
           "network); run from the main tree")


class LakeRefused(RuntimeError):
    pass


def packages_missing(root) -> list:
    """Names of the manifest's packages without a directory under `<root>/.lake/packages`
    (Mathlib always counted); ["lake-manifest.json"] if the manifest is unreadable."""
    root = pathlib.Path(root)
    try:
        names = [p["name"] for p in
                 json.loads((root / "lake-manifest.json").read_text())["packages"]]
    except (OSError, ValueError, KeyError, TypeError):
        return ["lake-manifest.json"]
    pkgs = root / ".lake" / "packages"
    return [n for n in dict.fromkeys(["mathlib"] + names) if not (pkgs / n).is_dir()]


def skip_reason(root):
    """None when lake may run at `root`, else the refusal text (for `pytest.mark.skipif`)."""
    missing = packages_missing(root)
    return f"{MESSAGE} (missing under {root}/.lake/packages: {', '.join(missing)})" \
        if missing else None


def require_packages(root):
    why = skip_reason(root)
    if why:
        raise LakeRefused(why)


def run(args, root, **kw):
    """`subprocess.run(["lake", *args], cwd=root, **kw)`, after `require_packages(root)`."""
    require_packages(root)
    return subprocess.run(["lake", *args], cwd=root, **kw)
