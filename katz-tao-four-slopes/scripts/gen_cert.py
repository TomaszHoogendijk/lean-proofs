#!/usr/bin/env python3
"""Generate a Lean proof of a four-slope entropy certificate.

Usage: python3 scripts/gen_cert.py scripts/certificate-391.json KatzTaoFourSlopes/Cert391.lean

Every certificate row becomes one `have` in Lean:
  CMI rows      -> `cmi` / `cmi0` (submodularity), checked set unions by `decide`;
  law rows      -> the laws proved in Laws.lean, through an integer matrix found here;
  recover rows  -> chains of linear identities and difference decoders (`DetV`).
The rows are then summed with the certificate weights by `linear_combination`.
Before writing anything, the script re-checks in exact arithmetic that the weighted sum of
the rows equals the target, so a wrong law definition here would be caught.
"""
import json
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from names import VEC, lean_name as ln  # noqa: E402

MU = '(stZ7 μ0)'


# ---------------------------------------------------------------- set expressions
def canon(xs):
    return tuple(sorted(set(xs)))


def lit(xs):
    s = canon(xs)
    assert s, 'empty set literal'
    return '{' + ', '.join(ln(n) for n in s) + '}'


def Hs(xs):
    return f'Hs vec {MU} {lit(xs)}'


def h(xs):
    s = canon(xs)
    return {s: 1} if s else {}


def add(*terms):
    out = {}
    for t in terms:
        m = 1
        if isinstance(t, tuple):
            m, t = t
        for k, v in t.items():
            out[k] = out.get(k, 0) + m * v
    return {k: v for k, v in out.items() if v}


def mi(a, b, c=()):
    a, b, c = list(a), list(b), list(c)
    return add(h(a + c), h(b + c), (-1, h(c)), (-1, h(a + b + c)))


def eq(a, b):
    return add(h(a), (-1, h(b)))


def state(i):
    return 'V' if i == 0 else ('W' if i == 1 else 'Z%d' % i)


def path(j):
    return [state(i) for i in range(j + 1)]


# ---------------------------------------------------------------- law definitions
def law_defs(model, n=7):
    L = {
        'Y': ('eq', ['U'], ['V']),
        'pair': ('eq', ['A', 'U'], ['A', 'V']),
        'swap': ('eq', ['L', 'W'], ['L', 'V']),
        'second_sum': ('eq', ['K'], ['J']),
        'replica': ('eq', ['B', 'W', 'U'], ['A', 'U', 'V']),
        'first_ci': ('mi', ['U'], ['V'], ['A']),
        'second_ci': ('mi', ['A', 'V'], ['B', 'W'], ['U', 'Z']),
    }
    for j in range(2, n + 1):
        u, w = state(j - 1), state(j)
        L['edge%d' % j] = ('eq', [u, w, 'L'], ['V', 'W', 'L'])
        L['state%d' % j] = ('eq', [w, 'L'], ['V', 'L'])
        L['inc%d' % j] = ('eq', ['I%d' % j, 'L'], ['I1', 'L'])
        L['lag%d' % j] = ('eq', ['W', w, 'L'], ['V', u, 'L'])
        L['history%d' % j] = ('mi', [w], path(j - 2), [u, 'L'])
        L['tail%d' % j] = ('mi', [w], ['V'], ['W', 'L'])
    if model == 'pair':
        L['rev'] = ('eq', ['L', 'R'], ['L', 'I1'])
        L['next'] = ('eq', ['L', 'P'], ['L', 'R'])
        for j in range(2, n + 1):
            z = state(j)
            L['distance%d' % j] = ('eq', ['L', 'D%dtail' % j], ['L', 'D%d' % (j - 1)])
            if j > 2:
                L['after2%d' % j] = ('eq', ['L', 'D%dafter2' % j], ['L', 'D%d' % (j - 2)])
                L['states2%d' % j] = ('eq', ['L', 'Z2', z], ['L', 'V', state(j - 2)])
                L['ci2%d' % j] = ('mi', [z], ['V', 'W'], ['Z2', 'L'])
                L['ci02%d' % j] = ('mi', [z], ['V'], ['Z2', 'L'])
    return L


def law_val(d):
    if d[0] == 'eq':
        return eq(d[1], d[2])
    return mi(d[1], d[2], d[3])


# ---------------------------------------------------------------- base facts of Laws.lean
BASE = [
    ('(F_pair μ0)', ['A', 'U'], ['A', 'V']),
    ('(F_swap μ0)', ['A', 'U', 'V', 'W'], ['B', 'U', 'W', 'V']),
    ('(F_KJ μ0)', ['K'], ['J']),
    ('(F_LVW μ0)', ['L', 'V', 'W'], ['L', 'W', 'V']),
]
for _j in range(2, 8):
    BASE.append(('(F_edge%d μ0)' % _j, ['L', state(_j - 1), state(_j)], ['L', 'V', 'W']))
    BASE.append(('((F_edge%d μ0).trans (F_LVW μ0))' % _j, ['L', state(_j - 1), state(_j)],
                 ['L', 'W', 'V']))
    BASE.append(('(F_lag%d μ0)' % _j, ['W', 'L', state(_j)], ['V', 'L', state(_j - 1)]))
for _j in range(3, 8):
    BASE.append(('(F_s2_%d μ0)' % _j, ['Z2', 'L', state(_j)], ['V', 'L', state(_j - 2)]))


def solve(target, rows):
    """Integer t with sum_j t_j VEC[rows_j] = VEC[target], or None."""
    p = len(rows)
    A = [[Fraction(VEC[r][i]) for r in rows] + [Fraction(VEC[target][i])] for i in range(10)]
    piv_cols = []
    r = 0
    for c in range(p):
        pr = next((i for i in range(r, 10) if A[i][c] != 0), None)
        if pr is None:
            continue
        A[r], A[pr] = A[pr], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(10):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        piv_cols.append(c)
        r += 1
    for i in range(r, 10):
        if A[i][p] != 0:
            return None
    if len(piv_cols) != p:
        raise ValueError('dependent base rows')
    t = [Fraction(0)] * p
    for i, c in enumerate(piv_cols):
        t[c] = A[i][p]
    if any(x.denominator != 1 for x in t):
        return None
    return [int(x) for x in t]


def comb_vec(t, rows):
    out = [0] * 10
    for c, r in zip(t, rows):
        for i in range(10):
            out[i] += c * VEC[r][i]
    return tuple(out)


def find_transform(xs, ys):
    xs, ys = canon(xs), canon(ys)
    for term, M, M2 in BASE:
        for orient, (P, Q) in (('', (M, M2)), ('.symm', (M2, M))):
            T, sigma2, ok = [], [], True
            for x in xs:
                t = solve(x, P)
                if t is None:
                    ok = False
                    break
                yv = comb_vec(t, Q)
                cands = [y for y in ys if VEC[y] == yv]
                if not cands:
                    ok = False
                    break
                T.append(t)
                sigma2.append(cands[0])
            if ok and sorted(sigma2) == list(ys):
                return term + orient, T, list(xs), sigma2
    return None


def mat(T):
    return '![' + ', '.join('![' + ', '.join(str(x) for x in row) + ']' for row in T) + ']'


def vecs(names):
    return '![' + ', '.join(ln(n) for n in names) + ']'


# ---------------------------------------------------------------- Lean emission
class Gen:
    def __init__(self):
        self.lines = []
        self.done = set()

    def emit(self, s):
        self.lines.append('  ' + s)

    def cmi_fact(self, name, a, b, c):
        """`name : 0 ≤ I(a; b | c)` with canonical literals."""
        a, b, c = list(a), list(b), list(c)
        if c:
            self.emit(f'have {name} : 0 ≤ {Hs(a + c)} + {Hs(b + c)} - {Hs(c)} - {Hs(a + b + c)} :=')
            self.emit(f'  cmi (vec := vec) {MU} {lit(a)} {lit(b)} {lit(c)} {lit(a + c)} {lit(b + c)} '
                      f'{lit(a + b + c)} (by decide) (by decide) (by decide)')
        else:
            self.emit(f'have {name} : 0 ≤ {Hs(a)} + {Hs(b)} - {Hs(a + b)} :=')
            self.emit(f'  cmi0 (vec := vec) {MU} {lit(a)} {lit(b)} {lit(a + b)} (by decide)')
        return mi(a, b, c)

    def mi_stmt(self, a, b, c):
        a, b, c = list(a), list(b), list(c)
        return f'{Hs(a + c)} + {Hs(b + c)} - {Hs(c)} - {Hs(a + b + c)} = 0'

    def history(self, j):
        name = 'hist%d' % j
        if name in self.done:
            return name
        self.done.add(name)
        P = path(j - 2)
        u, z = state(j - 1), state(j)
        C = [u, 'L']
        stmt = f'{Hs(P + C)} + {Hs([z] + C)} - {Hs(C)} - {Hs(P + [z] + C)} = 0'
        lows = '' if j == 7 else ' (by decide) (by decide) (by decide) (by decide)'
        self.emit(f'have {name} : {stmt} :=')
        self.emit(f'  ci_Z{j} μ0 {lit(P)} {lit(P + C)} {lit([z] + C)} {lit(P + [z] + C)} '
                  f'(by decide) (by decide) (by decide) (by decide){lows}')
        return name

    def eq_law(self, name, xs, ys):
        tr = find_transform(xs, ys)
        if tr is None:
            raise ValueError('no transform for %s: %s ~ %s' % (name, xs, ys))
        term, T, s1, s2 = tr
        self.emit(f'have {name} : {Hs(xs)} = {Hs(ys)} :=')
        self.emit(f'  Hs_eq_of_sameLaw {vecs(s1)} {vecs(s2)} {lit(xs)} {lit(ys)}')
        self.emit(f'    (sameLaw_lin {term} {mat(T)} (by decide) (by decide)) (by decide) (by decide)')

    def tail(self, name, j):
        hs = [self.history(i) for i in range(2, j + 1)]
        T = mi([state(j)], ['V'], ['W', 'L'])
        facts = [self.cmi_fact(f'{name}_T', [state(j)], ['V'], ['W', 'L'])]
        S = [state(i) for i in range(2, j)]
        aA = self.cmi_fact(f'{name}_A', S, ['V'], ['W', 'L', state(j)])
        bs = []
        names = [f'{name}_T', f'{name}_A']
        for i in range(3, j + 1):
            bs.append(self.cmi_fact(f'{name}_B{i}', [state(i)],
                                    ['W'] + [state(k) for k in range(2, i - 1)],
                                    [state(i - 1), 'L']))
            names.append(f'{name}_B{i}')
        hist_vals = [law_val(('mi', [state(i)], path(i - 2), [state(i - 1), 'L']))
                     for i in range(2, j + 1)]
        rhs = add(*hist_vals, *[(-1, b) for b in bs], (-1, aA))
        assert add(T, (-1, rhs)) == {}, 'tail identity fails'
        self.emit(f'have {name} : {self.mi_stmt([state(j)], ["V"], ["W", "L"])} := by')
        self.emit(f'  linarith [{", ".join(names + hs)}]')

    def ci2(self, name, j):
        hs = [self.history(i) for i in range(3, j + 1)]
        X = mi([state(j)], ['V', 'W'], ['Z2', 'L'])
        names = []
        self.cmi_fact(f'{name}_T', [state(j)], ['V', 'W'], ['Z2', 'L'])
        names.append(f'{name}_T')
        parts = []
        if j >= 4:
            S = [state(i) for i in range(3, j)]
            parts.append(self.cmi_fact(f'{name}_A', S, ['V', 'W'], ['Z2', 'L', state(j)]))
            names.append(f'{name}_A')
        for i in range(4, j + 1):
            parts.append(self.cmi_fact(f'{name}_B{i}', [state(i)],
                                       [state(k) for k in range(2, i - 1)],
                                       [state(i - 1), 'L']))
            names.append(f'{name}_B{i}')
        hist_vals = [law_val(('mi', [state(i)], path(i - 2), [state(i - 1), 'L']))
                     for i in range(3, j + 1)]
        rhs = add(*hist_vals, *[(-1, b) for b in parts])
        assert add(X, (-1, rhs)) == {}, 'ci2 identity fails'
        self.emit(f'have {name} : {self.mi_stmt([state(j)], ["V", "W"], ["Z2", "L"])} := by')
        self.emit(f'  linarith [{", ".join(names + hs)}]')

    def ci02(self, name, j):
        aux = f'{name}_X'
        self.ci2(aux, j)
        Y = mi([state(j)], ['V'], ['Z2', 'L'])
        D = self.cmi_fact(f'{name}_D', [state(j)], ['W'], ['V', 'Z2', 'L'])
        self.cmi_fact(f'{name}_T', [state(j)], ['V'], ['Z2', 'L'])
        X = mi([state(j)], ['V', 'W'], ['Z2', 'L'])
        assert add(Y, (-1, X), D) == {}, 'ci02 identity fails'
        self.emit(f'have {name} : {self.mi_stmt([state(j)], ["V"], ["Z2", "L"])} := by')
        self.emit(f'  linarith [{aux}, {name}_D, {name}_T]')

    def recover_path(self, tag, src, ops):
        S = lit(src)
        known = {}
        for x in canon(src):
            nm = f'{tag}_{x}'
            self.emit(f'have {nm} : DetV vec {MU} {S} (vec {ln(x)}) := detV_mem (n := {ln(x)}) (by decide)')
            known[x] = nm
        for k, op in enumerate(ops):
            items = list(op['combination'].items())
            lst = '[' + ', '.join(f'({c}, {ln(nm)})' for nm, c in items) + ']'
            allp = '⟨' + ', '.join(known[nm] for nm, c in items) + ', trivial⟩'
            if 'decoder' in op:
                p, q = op['decoder']
                edge = {('A', 'U'): 'eAU', ('A', 'V'): 'eAV', ('B', 'U'): 'eBU',
                        ('B', 'W'): 'eBW', ('O', 'W'): 'eOW'}[(p, q)]
                dn = f'{tag}_d{k}'
                self.emit(f'have {dn} := detV_decode hdi {edge} (detV_of_combo (μ := {MU}) (a := {S}) '
                          f'{lst} {allp} _ (by decide))')
                self.emit(f'have {tag}_{p} := {dn}.1')
                self.emit(f'have {tag}_{q} := {dn}.2')
                known[p] = f'{tag}_{p}'
                known[q] = f'{tag}_{q}'
            else:
                out = op['output']
                nm = f'{tag}_{out}'
                self.emit(f'have {nm} : DetV vec {MU} {S} (vec {ln(out)}) := '
                          f'detV_of_combo {lst} {allp} _ (by decide)')
                known[out] = nm
        return known

    def recover(self, name, a, b, fwd, rev):
        kf = self.recover_path(f'{name}f', a, fwd)
        kr = self.recover_path(f'{name}g', b, rev)
        lb, la = canon(b), canon(a)
        self.emit(f'have {name} : {Hs(a)} = {Hs(b)} := Hs_eq_of_detV')
        self.emit(f'  (forall_mem_of_list {lit(b)} {vecs(lb).replace("![", "[")} (by decide) '
                  f'⟨{", ".join(kf[x] for x in lb)}, trivial⟩)')
        self.emit(f'  (forall_mem_of_list {lit(a)} {vecs(la).replace("![", "[")} (by decide) '
                  f'⟨{", ".join(kr[x] for x in la)}, trivial⟩)')

    def second_ci(self, name):
        self.emit(f'have {name}_1 : {Hs(["A", "U", "V", "Z"])} + {Hs(["U", "W", "Z"])} - {Hs(["U", "Z"])}'
                  f' - {Hs(["A", "U", "V", "W", "Z"])} = 0 :=')
        self.emit(f'  ci_W μ0 {lit(["A", "V"])} {lit(["A", "U", "V", "Z"])} {lit(["U", "W", "Z"])} '
                  f'{lit(["A", "U", "V", "W", "Z"])} (by decide) (by decide) (by decide) (by decide) '
                  f'(by decide) (by decide) (by decide) (by decide)')
        BZW = [{'output': 'B', 'combination': {'Z': 1, 'W': -2}}]
        self.recover(f'{name}_2', ['B', 'U', 'W', 'Z'], ['U', 'W', 'Z'], [], BZW)
        self.recover(f'{name}_3', ['A', 'B', 'U', 'V', 'W', 'Z'], ['A', 'U', 'V', 'W', 'Z'], [], BZW)
        self.emit(f'have {name} : {self.mi_stmt(["A", "V"], ["B", "W"], ["U", "Z"])} := by')
        self.emit(f'  linarith [{name}_1, {name}_2, {name}_3]')


def generate(cert_path, thm):
    doc = json.load(open(cert_path))
    model = doc['model']
    n = doc['n']
    assert n == 7
    L = law_defs(model, n)
    x, y, s, t, d = doc['weights']
    g = Gen()
    for e in ('AU', 'AV', 'BU', 'BW', 'OW'):
        g.emit(f'have e{e} := edge_{e} μ0')
    total = {}
    combo_terms = []
    for i, r in enumerate(doc['rows'], 1):
        w = r['weight']
        nm = 'r%d' % i
        if r['rule'] == 'CMI':
            assert w > 0
            val = g.cmi_fact(nm, r['a'], r['b'], r['given'])
            combo_terms.append((w, nm))
        elif r['rule'] == 'law':
            law = r['name']
            dfn = L[law]
            val = law_val(dfn)
            if dfn[0] == 'eq':
                g.eq_law(nm, dfn[1], dfn[2])
            elif law == 'first_ci':
                g.emit(f'have {nm} : {g.mi_stmt(["U"], ["V"], ["A"])} :=')
                g.emit(f'  ci_V μ0 {lit(["U"])} {lit(["A", "U"])} {lit(["A", "V"])} {lit(["A", "U", "V"])} '
                       f'(by decide) (by decide) (by decide) (by decide) (by decide) (by decide) '
                       f'(by decide) (by decide)')
            elif law == 'second_ci':
                g.second_ci(nm)
            elif law.startswith('history'):
                hn = g.history(int(law[len('history'):]))
                g.emit(f'have {nm} := {hn}')
            elif law.startswith('tail'):
                g.tail(nm, int(law[len('tail'):]))
            elif law.startswith('ci02'):
                g.ci02(nm, int(law[len('ci02'):]))
            elif law.startswith('ci2'):
                g.ci2(nm, int(law[len('ci2'):]))
            else:
                raise ValueError(law)
            combo_terms.append((-w, nm))
        elif r['rule'] == 'recover':
            val = eq(r['a'], r['b'])
            g.recover(nm, r['a'], r['b'], r['forward'], r['reverse'])
            combo_terms.append((-w, nm))
        else:
            raise ValueError(r['rule'])
        total = add(total, (w, val))
    target = add((x, h(['A'])), (y, h(['V'])), (s, h(['J'])), (t, h(['Z'])), (-d, h(['A', 'V'])))
    assert add(total, (-1, target)) == {}, 'certificate sum does not match the target'
    lc = ' + '.join(f'({c} : ℝ) * {nm}' for c, nm in combo_terms)
    g.emit(f'linear_combination {lc}')
    head = f'''import KatzTaoFourSlopes.Laws

/-!
# The {d}·H(X - Y) certificate, generated from `scripts/{Path(cert_path).name}`

This file is generated by `scripts/gen_cert.py`. Each certificate row is one `have`; the rows are
summed with the certificate weights by `linear_combination`.
-/

open Finset

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace KT

open FinDist

variable {{G : Type*}} [AddCommGroup G] [DecidableEq G]

set_option maxHeartbeats 0 in
/-- The certificate inequality on the final joint law, for a difference-injective pair. -/
theorem {thm} (μ0 : FinDist (G × G)) (hdi : DiffInj μ0) :
    ({d} : ℝ) * {Hs(['A', 'V'])} ≤ ({x} : ℝ) * {Hs(['A'])} + ({y} : ℝ) * {Hs(['V'])}
      + ({s} : ℝ) * {Hs(['J'])} + ({t} : ℝ) * {Hs(['Z'])} := by
'''
    tailtxt = '\n\nend KT\n'
    return head + '\n'.join(g.lines) + tailtxt


if __name__ == '__main__':
    cert, out = sys.argv[1], Path(sys.argv[2])
    txt = generate(cert, out.stem.lower())
    out.write_text(txt)
    print('wrote', out, len(txt.splitlines()), 'lines')
