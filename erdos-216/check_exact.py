"""Recheck the original name and the pinned statement without the upstream stub."""
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parent
upstream = root / ".lake/packages/formal_conjectures/FormalConjectures/ErdosProblems/216.lean"
source = upstream.read_text(encoding="utf-8")
solution = (root / "Erdos216.lean").read_text(encoding="utf-8")
name = "erdos_216.variants.g4"

# Read the definitions verbatim. Exclude all the other problems and tests.
start = source.index("open EuclideanGeometry")
end = source.index("/--", source.index("noncomputable def g "))
definitions = source[start:end]
header = "theorem " + name
declaration = source[source.index(header):source.index(":= by", source.index(header)) + 5]
candidate = solution[solution.index(header):solution.index("end Erdos216")]
candidate = candidate.replace(name + ".proof", name, 1)
if not candidate.startswith(declaration):
    raise SystemExit("The theorem header differs from the pinned declaration")

# Use Lean on stdin. The regular Lake target checks the imported predicates too.
program = ("module\npublic import Erdos216.Upper\npublic import Erdos216.Lower\n\n"
           + "@[expose] public section\n\n" + definitions + candidate
           + "end Erdos216\n\n#print axioms Erdos216." + name + "\n")
subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "--stdin"],
               cwd=root, input=program, text=True, check=True)
