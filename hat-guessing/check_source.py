#!/usr/bin/env python3
"""Compare the local target to the exact public question after fetching dependencies."""
from hashlib import sha256
from pathlib import Path
import json
import re
import subprocess

from standalone import combine

ROOT = Path(__file__).resolve().parent
REPO = ROOT / ".lake/packages/formal_conjectures"
SHA = "a951c5bc9fcfe19d16594949ef1fd3ee9ab6de6e"
TARGET = "FormalConjectures/Arxiv/2603.04909/ProperHatGuessing.lean"
DIGEST = "0a4a200d708d208c5c04e71cf8f526c12a0dd5165ff92390b9d08aca2004faee"


def check(ok, reason):
    if not ok:
        raise SystemExit(reason)


def main():
    packages = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    dep, = [p for p in packages if p["name"] == "formal_conjectures"]
    check(dep["rev"] == SHA, "manifest revision mismatch")
    head = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True)
    check(head.strip() == SHA, "checkout revision mismatch")
    original = (REPO / TARGET).read_bytes()
    check(sha256(original).hexdigest() == DIGEST, "upstream question file mismatch")
    header, after = original.decode().split(" := sorry\n")
    statement, end = after.split("  sorry\n")
    header = header.replace("public import FormalConjecturesUtil\n",
                            "public import FormalConjecturesUtil\n"
                            "public import HatGuessing.Lower\n"
                            "public import HatGuessing.Upper\n")
    expected = header + " := fun n => 2 * n - 2\n" + statement
    target = ROOT / "HatGuessing.lean"
    source = target.read_text()
    check(source.startswith(expected) and source.endswith(end), "question text mismatch")
    single = (ROOT / "standalone" / TARGET).read_text()
    check(single == combine(), "standalone file differs from the module sources")
    modules = [target, *sorted((ROOT / "HatGuessing").glob("*.lean"))]
    for path in modules:
        check(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", path.read_text()),
              f"unexpected placeholder, axiom or unsafe mechanism in {path.name}")
    print(f"formal-conjectures at {SHA}")
    print("Original definitions, attributes and theorem statement match the pinned source.")
    print(f"Scanned {len(modules)} proof modules. The single-file copy matches.")


if __name__ == "__main__":
    main()
