"""Generator of entropy rows for the Freiman-Pigarev Lean proof.

A *space* is a list of named integer linear forms (the Lean `vec`), a Lean term for the law,
and a list of decoders (edges (p, q) of a graph with distinct differences, each with the
name of its Lean `EdgeIn` proof).  The generator writes Lean `have` lines:

* `cmi`  : 0 <= H(a u c) + H(b u c) - H(c) - H(a u b u c)
* `cmi0` : 0 <= H(a) + H(b) - H(a u b)
* `det`  : H(X) = H(Y) when X and Y determine each other on the support; each form of one
           side is an integer combination of forms of the other side, possibly after decoding
           edges whose difference is such a combination.

Every claim the generator makes is re-checked by Lean (`decide` on integer vectors and
Finset identities, `detV_decode` with an `EdgeIn` hypothesis).  The generator itself is
untrusted.
"""

from fractions import Fraction
import itertools


class Space:
    def __init__(self, vecname, names, vectors, mu, decoders, hdec="hdec"):
        self.vecname = vecname
        self.names = names              # list of Lean names, index = position in vec (shared)
        self.vectors = vectors          # shared list, may grow after construction
        self.mu = mu                    # Lean term for the law
        self.decoders = decoders        # list of (p, q, proofname)
        self.hdec = hdec
        self.counter = 0
        self.lines = []

    @property
    def vec(self):
        return {n: tuple(v) for n, v in zip(self.names, self.vectors)}

    @property
    def idx(self):
        return {n: i for i, n in enumerate(self.names)}

    # ---------- formatting ----------
    def sset(self, S):
        S = sorted(set(S), key=lambda n: self.idx[n])
        return "{" + ", ".join(S) + "}" if S else "∅"

    def H(self, S):
        return f"Hs {self.vecname} {self.mu} {self.sset(S)}"

    def fresh(self, base="r"):
        self.counter += 1
        return f"{base}{self.counter}"

    # ---------- rows ----------
    def cmi(self, a, b, c, name=None):
        a, b, c = set(a), set(b), set(c)
        name = name or self.fresh()
        if not c:
            ab = a | b
            self.lines.append(
                f"  have {name} : 0 ≤ {self.H(a)} + {self.H(b)} - {self.H(ab)} :=\n"
                f"    cmi0 (vec := {self.vecname}) {self.mu} {self.sset(a)} {self.sset(b)} "
                f"{self.sset(ab)} (by decide)")
            return name
        ac, bc, abc = a | c, b | c, a | b | c
        self.lines.append(
            f"  have {name} : 0 ≤ {self.H(ac)} + {self.H(bc)} - {self.H(c)} - {self.H(abc)} :=\n"
            f"    cmi (vec := {self.vecname}) {self.mu} {self.sset(a)} {self.sset(b)} "
            f"{self.sset(c)} {self.sset(ac)} {self.sset(bc)} {self.sset(abc)} "
            f"(by decide) (by decide) (by decide)")
        return name

    def cmi0(self, a, b, name=None):
        return self.cmi(a, b, [], name)

    # ---------- determination ----------
    def _solve(self, known, target):
        """Integer coefficients (dict name -> int) with sum c_n vec[n] = target, or None."""
        names = list(known)
        if not names:
            return {} if all(t == 0 for t in target) else None
        dim = len(target)
        # Gaussian elimination over Q on the matrix with columns = known vectors
        cols = [list(map(Fraction, self.vec[n] if n in self.vec else known[n])) for n in names]
        # choose a maximal independent subset greedily, then solve; try a few orders
        for perm in itertools.islice(itertools.permutations(range(len(names))), 2000):
            basis = []
            rows = []  # echelon rows for independence test
            for j in perm:
                v = cols[j]
                if self._independent(rows, v):
                    rows.append(v)
                    basis.append(j)
            sol = self._lsolve([cols[j] for j in basis], list(map(Fraction, target)))
            if sol is None:
                return None
            if all(x.denominator == 1 for x in sol):
                res = {}
                for j, x in zip(basis, sol):
                    if x != 0:
                        res[names[j]] = int(x)
                return res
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
        """Solve sum x_j cols[j] = target for independent cols; None if inconsistent."""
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
        prfs = ", ".join(proofs[n] for n in coeffs) + (", trivial" if coeffs else "trivial")
        return f"detV_of_combo [{items}] ⟨{prfs}⟩ _ (by decide)"

    def detv_all(self, X, targets, tag):
        """Emit DetV proofs of every form in `targets` from the set X; return dict name->proof."""
        X = set(X)
        sX = self.sset(X)
        proofs = {}
        for n in sorted(X, key=lambda n: self.idx[n]):
            h = f"{tag}_{n}"
            self.lines.append(
                f"  have {h} : DetV {self.vecname} {self.mu} {sX} ({self.vecname} {n}) := "
                f"detV_mem (n := {n}) (by decide)")
            proofs[n] = h
        known = {n: self.vec[n] for n in sorted(X, key=lambda n: self.idx[n])}

        def need(t):
            return t not in proofs and self._solve(known, self.vec[t]) is None

        # decode until every target is in the integer span, or nothing changes
        changed = True
        while changed and any(need(t) for t in targets):
            changed = False
            for (p, q, eproof) in self.decoders:
                if p in proofs and q in proofs:
                    continue
                diff = tuple(x - y for x, y in zip(self.vec[p], self.vec[q]))
                co = self._solve(known, diff)
                if co is None:
                    continue
                hd = f"{tag}_d{p}{q}"
                self.lines.append(
                    f"  have {hd} : DetV {self.vecname} {self.mu} {sX} "
                    f"({self.vecname} {p} - {self.vecname} {q}) := "
                    + self._combo_term(co, proofs))
                hp, hq = f"{tag}_{p}", f"{tag}_{q}"
                if p in proofs:
                    hp = f"{tag}_{p}'"
                if q in proofs:
                    hq = f"{tag}_{q}'"
                self.lines.append(
                    f"  obtain ⟨{hp}, {hq}⟩ := detV_decode {self.hdec} {eproof} {hd}")
                proofs.setdefault(p, hp)
                proofs.setdefault(q, hq)
                known[p] = self.vec[p]
                known[q] = self.vec[q]
                changed = True
        out = {}
        for t in targets:
            if t in X:
                out[t] = proofs[t]
                continue
            co = self._solve(known, self.vec[t])
            if co is None:
                raise ValueError(f"{t} not determined by {sorted(X)}")
            h = f"{tag}_{t}"
            if t in proofs:
                out[t] = proofs[t]
                continue
            self.lines.append(
                f"  have {h} : DetV {self.vecname} {self.mu} {sX} ({self.vecname} {t}) := "
                + self._combo_term(co, proofs))
            out[t] = h
        return out

    def det(self, X, Y, name=None):
        """Emit H(X) = H(Y)."""
        name = name or self.fresh("d")
        X, Y = set(X), set(Y)
        tY = sorted(Y, key=lambda n: self.idx[n])
        tX = sorted(X, key=lambda n: self.idx[n])
        py = self.detv_all(X, tY, name + "f")
        px = self.detv_all(Y, tX, name + "g")
        lY = "[" + ", ".join(tY) + "]"
        lX = "[" + ", ".join(tX) + "]"
        self.lines.append(
            f"  have {name} : {self.H(X)} = {self.H(Y)} := Hs_eq_of_detV\n"
            f"    (forall_mem_of_list {self.sset(Y)} {lY} (by decide) "
            f"⟨{', '.join(py[t] for t in tY)}, trivial⟩)\n"
            f"    (forall_mem_of_list {self.sset(X)} {lX} (by decide) "
            f"⟨{', '.join(px[t] for t in tX)}, trivial⟩)")
        return name

    def raw(self, line):
        self.lines.append(line)

    def text(self):
        return "\n".join(self.lines)
