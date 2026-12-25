"""Write ArithmeticKakeya/CertData.lean from certificate-568.json.

Usage, from the project folder: python3 scripts/gen_certdata.py ArithmeticKakeya/CertData.lean

Each instruction [name, inputs, output] becomes one line: the name in Lean, four earlier results, two
sample counts, the level in the family of heights Q, and the output coefficients. The script only
copies and pads the numbers and adds up the levels. Lean checks every instruction (CertCheck.lean).
"""
import json
import pathlib
import sys
from fractions import Fraction

# name in the certificate: (name in Lean, number of earlier results it uses, levels it costs)
RULES = {
    'obs': ('obs', 2, 4), 'beta': ('beta', 2, 4),
    'renew0': ('r0', 3, 1), 'renew1': ('r1', 3, 1), 'renew2': ('r2', 4, 1),
    'cross': ('cross', 2, 4), 'shift': ('shift', 3, 4), 'retain': ('retain', 4, 8),
    'double': ('double', 3, 2 * 1400 + 9),
}
SEEDS = {'oldZ': 'oZ', 'oldJ': 'oJ', 'oldD': 'oD', 'oldA': 'oA', 'oldV': 'oV', 'oldL': 'oL'}
SEED_LEVEL = 96


def rational(s):
    f = Fraction(s)
    return f'({f.numerator}/{f.denominator} : ℚ)' if f.denominator != 1 else f'({f.numerator} : ℚ)'


def pad(xs, n, filler):
    return xs + [filler] * (n - len(xs))


def main(out):
    steps = json.loads((pathlib.Path(__file__).parent / 'certificate-568.json').read_text())['steps']
    levels, lines = [], []
    for name, inputs, output in steps:
        if name in SEEDS:
            lean, used, counts, level = SEEDS[name], [], [], SEED_LEVEL
        else:
            lean, n, cost = RULES[name]
            used, counts = inputs[:n], inputs[n:]
            level = max(levels[j] for j in used) + cost
        levels.append(level)
        fields = [f'.{lean}', *pad(used, 4, 0), *pad(counts, 2, 0), level,
                  *map(rational, pad(output if isinstance(output, list) else [output], 3, '0'))]
        lines.append(f'  ⟨{", ".join(map(str, fields))}⟩')
    text = ('import ArithmeticKakeya.CertDefs\n\nnamespace AK\n\nset_option maxRecDepth 100000 in\n'
            '/-- The 568 steps of `scripts/certificate-568.json`, with levels computed from the input '
            'levels. -/\ndef certSteps : List Stp := [\n' + ',\n'.join(lines) + ']\n\nend AK\n')
    pathlib.Path(out).write_text(text)


main(sys.argv[1])
