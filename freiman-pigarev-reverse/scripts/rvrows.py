"""Rows of the reverse proof on the two-move law `L6 μ0`, in both orientations.

`Rows(o)` methods take names in the displayed orientation (o = 0) and emit the row for
orientation o (o = 1 applies the transposition to every form, swaps the lemma names and
swaps the constants μ0.H Prod.fst ↔ μ0.H Prod.snd).
"""
import sys
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from fractions import Fraction as Fr
from rvgen import Space, lf_add
from rvforms import Registry, A_KIND, EDGES, img, tvec

CONST = {"N": "Real.log A.card", "Sl": "Real.log (A + A).card", "Dl": "Real.log (A - A).card",
         "μH": "μ0.H id", "μX": "μ0.H Prod.fst", "μY": "μ0.H Prod.snd"}


class RevSpace:
    def __init__(self):
        self.reg = Registry()
        dec = []
        self.edge_lines = {}
        for a, b in EDGES:
            na, nb = self.reg.byvec[a], self.reg.byvec[b]
            e = f"e{na[1:]}{nb[1:]}"
            dec.append((na, nb, e, "sum", "hdec"))
            self.edge_lines[e] = (f"  have {e} : EdgeIn vR E (L6 μ0) {na} {nb} := "
                                  f"edgeL6 hE {na} {nb} (by decide)")
        self.S = Space("vR", self.reg.names, self.reg.vecs, "(L6 μ0)", dec)
        self.n = 0

    # keep the Space's name list in sync with the registry
    def sync(self):
        self.S.names = self.reg.names
        self.S.vectors = self.reg.vecs

    def fresh(self, base):
        self.n += 1
        return f"{base}{self.n}"

    def nm(self, o, n):
        if o == 0:
            return n
        r = self.reg.t(n)
        self.sync()
        return r

    def nms(self, o, ns):
        return [self.nm(o, n) for n in ns]

    def cst(self, o, c):
        if o == 1 and c in ("μX", "μY"):
            return "μY" if c == "μX" else "μX"
        return c

    # ---------- linear forms ----------
    def H(self, o, *ns):
        return {frozenset(self.nms(o, ns)): Fr(1)}

    def I(self, o, a, b, c=()):
        return self.S.Ilf(self.nms(o, a), self.nms(o, b), self.nms(o, c))

    def K(self, o, c):
        return {self.cst(o, c): Fr(1)}

    # ---------- rows ----------
    def vec(self, n):
        return self.reg.vec(n)

    def cmi(self, o, a, b, c=()):
        self.sync()
        return self.S.cmi(self.nms(o, a), self.nms(o, b), self.nms(o, c))

    def det(self, o, X, Y):
        self.sync()
        return self.S.det(self.nms(o, X), self.nms(o, Y))

    def mono(self, o, a, b):
        self.sync()
        return self.S.mono(self.nms(o, a), self.nms(o, b))

    def ci(self, o, kind, P, Z, key):
        P, Z, key = self.nms(o, P), self.nms(o, Z), self.nms(o, key)
        lem = {("X1", 0): "ciX1", ("X1", 1): "ciY1", ("X2", 0): "ciX2", ("X2", 1): "ciY2",
               ("XY", 0): "ciXY", ("XY", 1): "ciXY"}[(kind, o)]
        if lem == "ciXY":
            if o == 1:
                P, Z = Z, P
            key = ["rX", "rY"]
        v = self.vec
        # side conditions, checked here so that Lean's `decide` cannot fail
        new = {"ciX1": [2], "ciX2": [3], "ciY1": [4], "ciY2": [5], "ciXY": [4, 5]}[lem]
        zero = {"ciX1": [3, 4, 5], "ciX2": [4, 5], "ciY1": [2, 3, 5], "ciY2": [2, 3],
                "ciXY": []}[lem]
        Pset, Zset, C = set(P), set(Z), set(key)
        for n in Pset:
            assert all(v(n)[i] == 0 for i in new), (lem, n)
        for n in Zset:
            assert all(v(n)[i] == 0 for i in range(6) if i not in new), (lem, n)
        PC, ZC, PZC = Pset | C, Zset | C, Pset | Zset | C
        for n in PZC:
            assert all(v(n)[i] == 0 for i in zero), (lem, n)
        S = self.S
        name = self.fresh("c")
        nd = 7 if lem == "ciXY" else 8
        lines = [f"  have {name} : {S.H(PC)} + {S.H(ZC)} - {S.H(C)} - {S.H(PZC)} = 0 :=\n"
                 f"    {lem} (vec := vR) (μ0 := μ0) {S.sset(Pset)} {S.sset(Zset)} {S.sset(C)} "
                 f"{S.sset(PC)} {S.sset(ZC)} {S.sset(PZC)} ![{', '.join(key)}]\n     "
                 + " (by decide)" * nd]
        A = frozenset
        lf = lf_add((-1, {A(PC): 1}), (-1, {A(ZC): 1}), (1, {A(C): 1}), (1, {A(PZC): 1}))
        return S.fact(name, lines, lf, "eq")

    def sym(self, o, kind, Sset):
        Sn = self.nms(o, Sset)
        k = kind if o == 0 else {"Xa": "Ya", "Xb": "Yb", "Ya": "Xa", "Yb": "Xb"}[kind]
        sig = sorted(set(Sn), key=lambda n: self.S.idx[n])
        sig2 = [self.reg.name_of(img(self.vec(n), k)) for n in sig]
        self.sync()
        zero = [4, 5] if k in ("Xa", "Xb") else [2, 3]
        for n in sig + sig2:
            assert all(self.vec(n)[i] == 0 for i in zero), (k, n)
        if set(sig) == set(sig2):
            return None
        S = self.S
        name = self.fresh("y")
        lines = [f"  have {name} : {S.H(sig)} = {S.H(sig2)} :=\n"
                 f"    sym{k} (vec := vR) (μ0 := μ0) ![{', '.join(sig)}] ![{', '.join(sig2)}] "
                 f"{S.sset(sig)} {S.sset(sig2)}\n      (by decide) (by decide) (by decide) "
                 f"(by decide) (by decide)"]
        A = frozenset
        return S.fact(name, lines, lf_add((1, {A(sig2): 1}), (-1, {A(sig): 1})), "eq")

    # ---------- base facts ----------
    def base(self):
        S = self.S
        A = frozenset
        S.fact("hXY", f"  have hXY : {S.H(['rX', 'rY'])} = μ0.H id :=\n"
               f"    L6_XY (vec := vR) {S.sset(['rX', 'rY'])} ![rX, rY] (by decide) (by decide)",
               {"μH": 1, A(["rX", "rY"]): -1}, "eq")
        S.fact("hH", "", {"Sl": 1, "μH": -1}, "eq")
        S.fact("hθ", "", {"Dl": 2, "N": -1, "Sl": -1}, "ge")
        for n, lem, c in [("rX", "L6_lawX", "μX"), ("rY", "L6_lawY", "μY"),
                          ("rXp", "L6_lawXp", "μX"), ("rYp", "L6_lawYp", "μY")]:
            S.fact(f"law{n[1:]}",
                   f"  have law{n[1:]} : {S.H([n])} = {CONST[c]} :=\n"
                   f"    (Hs_single (vec := vR) (L6 μ0) {n}).trans ({lem} (μ0 := μ0)).H_eq",
                   {c: 1, A([n]): -1}, "eq")

    def boundA(self, n):
        k = A_KIND[self.vec(n)]
        name = f"bA_{n}"
        if name in self.S.pool:
            return name
        return self.S.fact(name, f"  have {name} : {self.S.H([n])} ≤ Real.log A.card :=\n"
                           f"    Hs_le_logA (inA_{k} hE hEA {n} (by decide))",
                           {"N": 1, frozenset([n]): -1}, "ge")

    def boundD(self, n):
        name = f"bD_{n}"
        if name in self.S.pool:
            return name
        v = self.vec(n)
        for a in A_KIND:
            for b in A_KIND:
                if tuple(x - y for x, y in zip(a, b)) == v:
                    na, nb = self.reg.byvec[a], self.reg.byvec[b]
                    return self.S.fact(
                        name, f"  have {name} : {self.S.H([n])} ≤ Real.log (A - A).card :=\n"
                        f"    Hs_le_logD (inA_{A_KIND[a]} hE hEA {na} (by decide)) "
                        f"(inA_{A_KIND[b]} hE hEA {nb} (by decide)) (by decide)",
                        {"Dl": 1, frozenset([n]): -1}, "ge")
        raise ValueError(f"{n} is not a difference of two A-valued forms")
