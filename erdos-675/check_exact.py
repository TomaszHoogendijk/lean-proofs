"""Recheck the original name and the pinned statement without the upstream stub."""
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parent
upstream = root / ".lake/packages/formal_conjectures/FormalConjectures/ErdosProblems/675.lean"
source = upstream.read_text(encoding="utf-8")
solution = (root / "Erdos675.lean").read_text(encoding="utf-8")
name = "erdos_675.variants.squarefree"

# Read the definitions verbatim. Exclude all the other problems and tests.
start = source.index("namespace Erdos675")
end = source.index("/--", source.index("def HasTranslationProperty"))
definitions = source[start:end]
header = "theorem " + name
declaration = source[source.index(header):source.index(":= by", source.index(header)) + 5]
candidate = solution[solution.index(header):solution.index("end Erdos675")]
candidate = candidate.replace(name + ".proof", name, 1)
if not candidate.startswith(declaration):
    raise SystemExit("The theorem header differs from the pinned declaration")

# Use Lean on stdin. The regular Lake target checks the imported predicates too.
program = ("import Erdos675.Sieve\n\n" + definitions + candidate
           + "end Erdos675\n\n#print axioms Erdos675." + name + "\n")
subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "--stdin"],
               cwd=root, input=program, text=True, check=True)
