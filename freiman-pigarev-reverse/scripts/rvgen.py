"""Generator of entropy rows for the reverse Freiman–Pigarev Lean proof.

Same idea as `fpgen.py` in `../freiman-pigarev/scripts/`, with these additions:

* decoders may be *sum* decoders (a graph in which the sum of an edge determines the edge,
  Lean lemma `detV_decodeS`) as well as difference decoders (`detV_decode`);
* every row records its linear form.  Rows go into a pool; `prove` solves a linear program
  for the goal, keeps only the rows with a nonzero weight, and closes the goal in Lean with
  `linear_combination` and the exact rational weights (or `linarith only` as a fallback).

A linear form is a dict from atoms to Fractions.  An atom is either a frozenset of form
names (the entropy `Hs vec mu S`) or a string naming a constant.  Every Lean row has the
shape `a ≤ b` or `a = b`; its linear form is `b - a`.

Every claim the generator makes is re-checked by Lean.  The generator is untrusted.
"""

from fractions import Fraction
import itertools


def lf_add(*terms):
    out = {}
    for coef, lf in terms:
        for k, v in lf.items():
            out[k] = out.get(k, 0) + Fraction(coef) * Fraction(v)
    return {k: v for k, v in out.items() if v != 0}


def frac_lean(c):
    c = Fraction(c)
    if c.denominator == 1:
        return f"({c.numerator} : ℝ)"
    return f"({c.numerator} / {c.denominator} : ℝ)"


class Row:
    def __init__(self, name, lines, lf, kind):
        self.name, self.lines, self.lf, self.kind = name, lines, lf, kind


class Space:
    def __init__(self, vecname, names, vectors, mu, decoders):
        self.vecname = vecname
        self.names = list(names)        # list of Lean names, index = position in vec
        self.vectors = [tuple(v) for v in vectors]
        self.mu = mu                    # Lean term for the law
        self.decoders = decoders        # list of (p, q, proofname, kind, hdec); kind 'sum'/'diff'
        self.counter = 0
        self.pool = {}                  # name -> Row, in insertion order
        self.prelude = []

    @property
    def vec(self):
        return {n: v for n, v in zip(self.names, self.vectors)}

    @property
    def idx(self):
        return {n: i for i, n in enumerate(self.names)}

    # ---------- formatting ----------
    def sset(self, S):
        S = sorted(set(S), key=lambda n: self.idx[n])
        return "{" + ", ".join(S) + "}" if S else "∅"

    def H(self, S):
        return f"Hs {self.vecname} {self.mu} {self.sset(S)}"

    @staticmethod
    def A(S):
        return frozenset(S)

    def fresh(self, base="r"):
        self.counter += 1
        return f"{base}{self.counter}"

    def addrow(self, name, lines, lf, kind):
        if name in self.pool:
            raise ValueError(f"row name {name} used twice")
        self.pool[name] = Row(name, lines, {k: Fraction(v) for k, v in lf.items() if v != 0},
                              kind)
        return name

    # ---------- Shannon rows ----------
    def Ilf(self, a, b, c=()):
        """Linear form of I(a; b | c)."""
        a, b, c = set(a), set(b), set(c)
        return lf_add((1, {self.A(a | c): 1}), (1, {self.A(b | c): 1}),
                      (-1, {self.A(c): 1}) if c else (0, {}), (-1, {self.A(a | b | c): 1}))

    def cmi(self, a, b, c=(), name=None):
        a, b, c = set(a), set(b), set(c)
        name = name or self.fresh("s")
        if not c:
            ab = a | b
            lines = [
                f"  have {name} : 0 ≤ {self.H(a)} + {self.H(b)} - {self.H(ab)} :=\n"
                f"    cmi0 (vec := {self.vecname}) {self.mu} {self.sset(a)} {self.sset(b)} "
                f"{self.sset(ab)} (by decide)"]
        else:
            ac, bc, abc = a | c, b | c, a | b | c
            lines = [
                f"  have {name} : 0 ≤ {self.H(ac)} + {self.H(bc)} - {self.H(c)} - {self.H(abc)} :=\n"
                f"    cmi (vec := {self.vecname}) {self.mu} {self.sset(a)} {self.sset(b)} "
                f"{self.sset(c)} {self.sset(ac)} {self.sset(bc)} {self.sset(abc)} "
                f"(by decide) (by decide) (by decide)"]
        return self.addrow(name, lines, self.Ilf(a, b, c), 'ge')

    def mono(self, a, b, name=None):
        """H(a) ≤ H(b) for a ⊆ b."""
        a, b = set(a), set(b)
        assert a <= b
        name = name or self.fresh("m")
        lines = [f"  have {name} : {self.H(a)} ≤ {self.H(b)} :=\n"
                 f"    Hs_mono (vec := {self.vecname}) {self.mu} {self.sset(a)} {self.sset(b)} "
                 f"(by decide)"]
        return self.addrow(name, lines, lf_add((1, {self.A(b): 1}), (-1, {self.A(a): 1})), 'ge')

    def fact(self, name, lines, lf, kind):
        """A row given as Lean text (`have name : a ≤ b := ...`) with linear form b - a."""
        if isinstance(lines, str):
            lines = [lines]
        return self.addrow(name, lines, lf, kind)

    # ---------- determination ----------
    def _solve(self, known, target):
        names = list(known)
        if all(t == 0 for t in target):
            return {}
        if not names:
            return None
        cols = [list(map(Fraction, known[n])) for n in names]
        for perm in itertools.islice(itertools.permutations(range(len(names))), 200):
            basis, rows = [], []
            for j in perm:
                v = cols[j]
                if self._independent(rows, v):
                    rows.append(v)
                    basis.append(j)
            sol = self._lsolve([cols[j] for j in basis], list(map(Fraction, target)))
            if sol is None:
                return None
            if all(x.denominator == 1 for x in sol):
                return {names[j]: int(x) for j, x in zip(basis, sol) if x != 0}
        return None

    @staticmethod
    def _independent(rows, v):
        M = [r[:] for r in rows] + [v[:]]
        return Space._rank(M) == len(M)

    @staticmethod
    def _rank(M):
        M = [r[:] for r in M]
        rank, ncol = 0, (len(M[0]) if M else 0)
        for col in range(ncol):
            piv = None
            for r in range(rank, len(M)):
                if M[r][col] != 0:
                    piv = r
                    break
            if piv is None:
                continue
            M[rank], M[piv] = M[piv], M[rank]
            for r in range(len(M)):
                if r != rank and M[r][col] != 0:
                    f = M[r][col] / M[rank][col]
                    M[r] = [x - f * y for x, y in zip(M[r], M[rank])]
            rank += 1
        return rank

    @staticmethod
    def _lsolve(cols, target):
        k, dim = len(cols), len(target)
        A = [[cols[j][i] for j in range(k)] + [target[i]] for i in range(dim)]
        r = 0
        pivcols = []
        for c in range(k):
            piv = None
            for i in range(r, dim):
                if A[i][c] != 0:
                    piv = i
                    break
            if piv is None:
                continue
            A[r], A[piv] = A[piv], A[r]
            pv = A[r][c]
            A[r] = [x / pv for x in A[r]]
            for i in range(dim):
                if i != r and A[i][c] != 0:
                    f = A[i][c]
                    A[i] = [x - f * y for x, y in zip(A[i], A[r])]
            pivcols.append(c)
            r += 1
        for i in range(r, dim):
            if A[i][k] != 0:
                return None
        x = [Fraction(0)] * k
        for i, c in enumerate(pivcols):
            x[c] = A[i][k]
        return x

    def _combo_term(self, coeffs, proofs):
        items = ", ".join(f"({c}, {n})" for n, c in coeffs.items())
        if not coeffs:
            return "detV_of_combo [] trivial _ (by decide)"
        prfs = ", ".join(proofs[n] for n in coeffs) + ", trivial"
        return f"detV_of_combo [{items}] ⟨{prfs}⟩ _ (by decide)"

    def detv_all(self, X, targets, tag, lines):
        X = set(X)
        sX = self.sset(X)
        proofs = {}
        for n in sorted(X, key=lambda n: self.idx[n]):
            h = f"{tag}_{n}"
            lines.append(
                f"  have {h} : DetV {self.vecname} {self.mu} {sX} ({self.vecname} {n}) := "
                f"detV_mem (n := {n}) (by decide)")
            proofs[n] = h
        known = {n: self.vec[n] for n in sorted(X, key=lambda n: self.idx[n])}

        def need(t):
            return t not in proofs and self._solve(known, self.vec[t]) is None

        changed = True
        while changed and any(need(t) for t in targets):
            changed = False
            for (p, q, eproof, kind, hdec) in self.decoders:
                if p in proofs and q in proofs:
                    continue
                if kind == 'sum':
                    comb = tuple(x + y for x, y in zip(self.vec[p], self.vec[q]))
                    op, lem = "+", "detV_decodeS"
                else:
                    comb = tuple(x - y for x, y in zip(self.vec[p], self.vec[q]))
                    op, lem = "-", "detV_decode"
                co = self._solve(known, comb)
                if co is None:
                    continue
                hd = f"{tag}_d{p}{q}"
                lines.append(
                    f"  have {hd} : DetV {self.vecname} {self.mu} {sX} "
                    f"({self.vecname} {p} {op} {self.vecname} {q}) := "
                    + self._combo_term(co, proofs))
                hp = f"{tag}_{p}'" if p in proofs else f"{tag}_{p}"
                hq = f"{tag}_{q}'" if q in proofs else f"{tag}_{q}"
                lines.append(f"  obtain ⟨{hp}, {hq}⟩ := {lem} {hdec} {eproof} {hd}")
                proofs.setdefault(p, hp)
                proofs.setdefault(q, hq)
                known[p] = self.vec[p]
                known[q] = self.vec[q]
                changed = True
        out = {}
        for t in targets:
            if t in proofs:
                out[t] = proofs[t]
                continue
            co = self._solve(known, self.vec[t])
            if co is None:
                raise ValueError(f"{t} not determined by {sorted(X)}")
            h = f"{tag}_{t}"
            lines.append(
                f"  have {h} : DetV {self.vecname} {self.mu} {sX} ({self.vecname} {t}) := "
                + self._combo_term(co, proofs))
            out[t] = h
        return out

    def determines(self, X, t):
        """Does the set X determine the form t (using linear algebra and decoders)?"""
        try:
            self.detv_all(X, [t], "tmp", [])
            return True
        except ValueError:
            return False

    def det(self, X, Y, name=None):
        """Row H(X) = H(Y); returns None when X == Y."""
        X, Y = set(X), set(Y)
        if X == Y:
            return None
        name = name or self.fresh("d")
        lines = []
        tY = sorted(Y, key=lambda n: self.idx[n])
        tX = sorted(X, key=lambda n: self.idx[n])
        py = self.detv_all(X, tY, name + "f", lines)
        px = self.detv_all(Y, tX, name + "g", lines)
        lY = "[" + ", ".join(tY) + "]"
        lX = "[" + ", ".join(tX) + "]"
        lines.append(
            f"  have {name} : {self.H(X)} = {self.H(Y)} := Hs_eq_of_detV\n"
            f"    (forall_mem_of_list {self.sset(Y)} {lY} (by decide) "
            f"⟨{', '.join(py[t] for t in tY)}, trivial⟩)\n"
            f"    (forall_mem_of_list {self.sset(X)} {lX} (by decide) "
            f"⟨{', '.join(px[t] for t in tX)}, trivial⟩)")
        return self.addrow(name, lines, lf_add((1, {self.A(Y): 1}), (-1, {self.A(X): 1})), 'eq')

    # ---------- proving ----------
    def solve(self, goal, rows=None):
        """Weights w with goal = sum w_r lf_r, w_r >= 0 on 'ge' rows; None if infeasible."""
        import numpy as np
        from scipy.optimize import linprog
        rows = list(self.pool.values()) if rows is None else rows
        atoms = set(goal)
        for r in rows:
            atoms |= set(r.lf)
        atoms = sorted(atoms, key=lambda a: (isinstance(a, str), a if isinstance(a, str)
                                             else str(sorted(a))))
        ai = {a: i for i, a in enumerate(atoms)}
        cols = []
        for r in rows:
            cols.append((r, 1))
            if r.kind == 'eq':
                cols.append((r, -1))
        Aeq = np.zeros((len(atoms), len(cols)))
        for j, (r, sgn) in enumerate(cols):
            for a, v in r.lf.items():
                Aeq[ai[a], j] = sgn * float(v)
        b = np.zeros(len(atoms))
        for a, v in goal.items():
            b[ai[a]] = float(v)
        res = linprog(np.ones(len(cols)), A_eq=Aeq, b_eq=b, bounds=[(0, None)] * len(cols),
                      method="highs-ds")
        if res.status != 0:
            return None
        w = {}
        for (r, sgn), x in zip(cols, res.x):
            if abs(x) > 1e-9:
                w[r.name] = w.get(r.name, 0.0) + sgn * x
        # exact weights on the support
        supp = [self.pool[n] for n in w]
        exact = self._exact(goal, supp, w)
        return exact if exact is not None else {n: None for n in w}

    def _exact(self, goal, supp, wfloat):
        atoms = set(goal)
        for r in supp:
            atoms |= set(r.lf)
        atoms = sorted(atoms, key=lambda a: (isinstance(a, str), a if isinstance(a, str)
                                             else str(sorted(a))))
        cols = [[r.lf.get(a, Fraction(0)) for a in atoms] for r in supp]
        target = [goal.get(a, Fraction(0)) for a in atoms]
        sol = self._lsolve(cols, target)
        cands = []
        if sol is not None:
            cands.append({r.name: x for r, x in zip(supp, sol)})
        cands.append({n: Fraction(x).limit_denominator(10 ** 6) for n, x in wfloat.items()})
        for c in cands:
            if any(self.pool[n].kind == 'ge' and x < 0 for n, x in c.items()):
                continue
            tot = lf_add(*[(x, self.pool[n].lf) for n, x in c.items()])
            diff = lf_add((1, tot), (-1, goal))
            if not diff:
                return {n: x for n, x in c.items() if x != 0}
        return None

    def prove(self, goal, used=None, rows=None):
        """Lean lines that prove a goal whose linear form (rhs - lhs) is `goal`."""
        w = self.solve(goal, rows)
        if w is None:
            raise ValueError("goal does not follow from the rows")
        lines = list(self.prelude)
        for r in self.pool.values():
            if r.name in w:
                lines.extend(r.lines)
        if used is not None:
            used.update(w)
        if all(x is not None for x in w.values()):
            terms = " + ".join(f"{frac_lean(x)} * {n}" for n, x in w.items())
            lines.append(f"  linear_combination {terms}")
        else:
            lines.append(f"  linarith only [{', '.join(w)}]")
        return lines

    def check(self, goal, rows=None):
        return self.solve(goal, rows) is not None
