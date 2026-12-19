#!/usr/bin/env python3
"""Emit a single Lean file to stdout, using only the original project's import."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
MODULES = ("Words", "Circle", "Grid", "Matching", "Lower", "Upper")


def combine():
    source = (ROOT / "HatGuessing.lean").read_text()
    source = source.replace("public import HatGuessing.Lower\n", "")
    source = source.replace("public import HatGuessing.Upper\n", "")
    marker = "@[expose] public section\n"
    introduction, question = source.split(marker)
    chunks = [introduction + marker]
    for name in MODULES:
        module = (ROOT / "HatGuessing" / f"{name}.lean").read_text()
        header, body = module.split(marker)
        comment = header[header.index("/-!"):].strip()
        chunks.extend((comment + "\n", body.strip() + "\n"))
    chunks.append(question.lstrip())
    return "\n".join(chunks)


if __name__ == "__main__":
    sys.stdout.write(combine())
