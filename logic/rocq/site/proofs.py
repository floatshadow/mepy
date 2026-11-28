"""Build Rocq theories via _RocqProject and render proof pages with Alectryon."""

import shlex
import subprocess
import sys
import sysconfig
from pathlib import Path

PROOF_ASSETS = ("alectryon.css", "alectryon.js", "pygments.css")
ROCQ_PROJECT = Path("_RocqProject")


def apply_alectryon_patch() -> None:
    if sys.prefix == sys.base_prefix:
        raise RuntimeError("The Alectryon patch needs a virtual environment. Run `make site`.")
    patch = Path(__file__).with_name("alectryon-vsrocq-utf16.diff").resolve()
    git_apply = ["git", "-C", sysconfig.get_path("purelib"), "apply"]
    reverse_check = subprocess.run([*git_apply, "--reverse", "--check", patch], stderr=subprocess.DEVNULL)
    if reverse_check.returncode != 0:
        subprocess.run([*git_apply, patch], check=True)


def parse_rocq_project() -> tuple[list[str], list[Path]]:
    """Parse load paths, -arg flags, and .v sources from _RocqProject."""
    tokens = shlex.split(ROCQ_PROJECT.read_text(), comments=True)
    args: list[str] = []
    sources: list[Path] = []
    i = 0
    while i < len(tokens):
        tok = tokens[i]
        if tok in {"-Q", "-R"}:
            args.extend([tok, tokens[i + 1], tokens[i + 2]])
            i += 3
        elif tok == "-I":
            args.extend([tok, tokens[i + 1]])
            i += 2
        elif tok == "-arg":
            args.append(f"--rocq-arg={tokens[i + 1]}")
            i += 2
        elif tok.endswith(".v"):
            sources.append(Path(tok))
            i += 1
        else:
            i += 1
    return args, sources


def render_proofs(work_dir: Path) -> tuple[dict[Path, Path], Path]:
    rocq_args, sources = parse_rocq_project()
    if not sources:
        raise ValueError(f"No .v files listed in {ROCQ_PROJECT}")

    apply_alectryon_patch()
    work_dir.mkdir(parents=True, exist_ok=True)
    pages: dict[Path, Path] = {}
    base_cmd = [
        sys.executable,
        "-m",
        "alectryon",
        "--frontend",
        "coqdoc",
        "--coq-driver",
        "vsrocq",
        "--backend",
        "webpage",
    ]

    for index, source in enumerate(sources):
        compiled = source.with_suffix(".vo")
        if not compiled.is_file():
            raise ValueError(f"{source}: missing compiled {compiled}; run `make build` first")
        print(f"Rendering {source}", flush=True)
        output = work_dir / source.with_suffix(".html")
        output.parent.mkdir(parents=True, exist_ok=True)
        copy_assets = "copy" if index == 0 else "none"
        cmd = [
            *base_cmd,
            "--copy-assets",
            copy_assets,
            *rocq_args,
            "-o",
            str(output.resolve()),
            str(source),
        ]
        subprocess.run(cmd, check=True)
        if index == 0:
            for asset in PROOF_ASSETS:
                (output.parent / asset).replace(work_dir / asset)
        pages[source] = output

    print(f"Rendered {len(pages)} proof pages.", flush=True)
    return pages, work_dir
