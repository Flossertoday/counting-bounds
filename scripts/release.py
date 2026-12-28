"""Pack the analytic note and refresh the public site's local downloads."""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
NOTE = ROOT / "common-zero"
SITE = ROOT / "docs"
BUNDLE = "common-zero-lean.zip"
COPIES = {
    "common-zero.pdf": "paper/common-zero.pdf",
    "common-zero-zh.pdf": "paper/common-zero-zh.pdf",
    "common-zero.bib": "CITATION.bib",
    "CommonZero.lean": "Check.lean",
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sources():
    fixed = {".gitattributes", ".gitignore", "CITATION.bib", "Check.lean", "CountingBounds.lean",
             "LICENSE", "PROOF_MAP.md", "README.md", "VERIFICATION.md", "lean-toolchain",
             "lake-manifest.json", "lakefile.toml",
             "paper/common-zero.pdf", "paper/common-zero-zh.pdf"}
    # Typesetting leaves main.pdf and proof.pdf alongside the two release files.
    for name in ("CountingBounds", "paper", "scripts"):
        for path in (NOTE / name).rglob("*"):
            if path.is_file() and path.suffix in {".lean", ".tex", ".py"}:
                fixed.add(path.relative_to(NOTE).as_posix())
    return sorted(fixed)


def write_manifest(base, names):
    lines = []
    for name in sorted(names):
        path = base / name
        if not path.is_file() or path.is_symlink() or path.resolve() != path:
            raise ValueError(name)
        lines.append(f"{digest(path)}  {name}\n")
    (base / "SHA256SUMS").write_text("".join(lines), encoding="utf8", newline="\n")


def verify_downloads():
    for page, source in COPIES.items():
        if digest(SITE / page) != digest(NOTE / source):
            raise ValueError(f"Refresh {page}")
    names = sorted(sources() + ["SHA256SUMS"])
    with ZipFile(SITE / BUNDLE) as archive:
        if archive.namelist() != ["common-zero/" + name for name in names]:
            raise ValueError("Archive file list has changed")
        for name in names:
            if archive.read("common-zero/" + name) != (NOTE / name).read_bytes():
                raise ValueError(f"Outdated archive copy of {name}")


def package_note():
    write_manifest(NOTE, sources())
    subprocess.run([sys.executable, "-B", "scripts/verify.py", "--sources-only"], cwd=NOTE, check=True)
    for page, source in COPIES.items():
        shutil.copyfile(NOTE / source, SITE / page)
    with ZipFile(SITE / BUNDLE, "w") as archive:
        for name in sorted(sources() + ["SHA256SUMS"]):
            info = ZipInfo("common-zero/" + name, (2026, 12, 28, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, (NOTE / name).read_bytes(), compress_type=ZIP_DEFLATED,
                             compresslevel=9)
    verify_downloads()
    print(f"{digest(SITE / BUNDLE)}  docs/{BUNDLE}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--note-only", action="store_true",
                        help="Write only the note manifest, its archive and website copies.")
    args = parser.parse_args()
    package_note()
    if not args.note_only:
        # The older archive is a fixed, self-contained first edition.
        original = set("""
.gitattributes .gitignore CITATION.bib Check.lean CountingBounds.lean LICENSE PRIOR_ART.md
PROOF_MAP.md README.md VERIFICATION.md lake-manifest.json lakefile.toml lean-toolchain
paper/main.tex paper/proof.tex paper/comparison.tex paper/counting-bounds.pdf
scripts/Inventory.lean scripts/Replay.lean scripts/certificate.py scripts/kernel.py
scripts/replay.py scripts/verify.py
""".split())
        original.update(p.relative_to(ROOT).as_posix()
                        for p in (ROOT / "CountingBounds").rglob("*.lean"))
        extra = {"FOUR_THIRDS.md", "scripts/release.py"}
        extra.update("common-zero/" + s for s in sources() + ["SHA256SUMS"])
        extra.update("docs/" + p.name for p in SITE.iterdir() if p.is_file())
        write_manifest(ROOT, original | extra)
        subprocess.run([sys.executable, "-B", "scripts/verify.py", "--sources-only"],
                       cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
