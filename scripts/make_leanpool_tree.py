"""Generate the Lean Pool content tree from this project.

Lean Pool (github.com/Vilin97/lean-pool) expects a content PR to add
`LeanPool/<Project>/**.lean`, an entry module `LeanPool/<Project>.lean`, the generated
`LeanPool/<Project>/Imports.lean`, and a card in `LeanPool/projects.yml`.

Usage (from the project root):  python scripts/make_leanpool_tree.py [OUTDIR]
Default OUTDIR: release/leanpool. The tree is regenerated from scratch; the sources are not changed.

Module renaming:
  NanofluidFormal.X                  -> LeanPool.NanofluidFormal.X
  Upstream.Mathlib.Analysis.ODE.X    -> LeanPool.NanofluidFormal.Upstream.X
Declaration names and namespaces are unchanged.
"""
import pathlib
import re
import shutil
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "release" / "leanpool"
PROJECT = "NanofluidFormal"


def rename_module(mod: str) -> str:
    if mod.startswith("NanofluidFormal."):
        return "LeanPool." + mod
    if mod.startswith("Upstream.Mathlib.Analysis.ODE."):
        return "LeanPool.NanofluidFormal.Upstream." + mod.split(".")[-1]
    return mod


IMPORT = re.compile(r"^(\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?)(\S+)(.*)$")


def convert(text: str) -> str:
    out = []
    for line in text.split("\n"):
        m = IMPORT.match(line)
        if m:
            line = m.group(1) + rename_module(m.group(2)) + m.group(3)
        out.append(line)
    return "\n".join(out)


def main() -> None:
    if OUT.exists():
        shutil.rmtree(OUT)
    base = OUT / "LeanPool" / PROJECT
    (base / "Upstream").mkdir(parents=True)
    modules = []
    for src in sorted((ROOT / "NanofluidFormal").glob("*.lean")):
        (base / src.name).write_text(convert(src.read_text(encoding="utf-8")), encoding="utf-8")
        modules.append(f"LeanPool.{PROJECT}.{src.stem}")
    for src in sorted((ROOT / "Upstream" / "Mathlib" / "Analysis" / "ODE").glob("*.lean")):
        (base / "Upstream" / src.name).write_text(convert(src.read_text(encoding="utf-8")),
                                                   encoding="utf-8")
        modules.append(f"LeanPool.{PROJECT}.Upstream.{src.stem}")
    # entry module: the project's root import file, renamed
    entry = convert((ROOT / f"{PROJECT}.lean").read_text(encoding="utf-8"))
    (OUT / "LeanPool" / f"{PROJECT}.lean").write_text(entry, encoding="utf-8")
    # generated Imports.lean: imports only, sorted
    imports = sorted([f"LeanPool.{PROJECT}"] + modules)
    (base / "Imports.lean").write_text(
        "module\n\n" + "".join(f"public import {m}\n" for m in imports), encoding="utf-8")
    print(f"wrote {len(modules)} modules to {OUT}")


if __name__ == "__main__":
    main()
