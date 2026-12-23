"""Rows, estimates and Lean output for Part I (|A+A| ≤ |A-A|^(4/3 - 2/1377)).

Usage: gen_reverse.py check            (linear-program check only)

The Lean files are written by `gen_cross.py write OUTDIR`, which adds the forms and rows of
Parts II and III and calls the writers below (the Part I estimates keep their own row set).
"""
import sys
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from fractions import Fraction as Fr
from rvgen import lf_add, frac_lean
from rvrows import RevSpace, CONST

R = RevSpace()
S = R.S
fs = frozenset

# ---------------------------------------------------------------- instances
INST = {}   # name -> (lean statement lhs, rhs, proof text) ; filled by the instance writers


def inst_fact(name, call, lf):
    S.fact(name, f"  have {name} := {call}", lf, "ge")


def partner(o):
    V, W, Kn = R.nms(o, ["rXp", "rC", "rK1"])
    mx = R.cst(o, "μX")
    name = "ptX" if o == 0 else "ptY"
    lf = lf_add((1, {"Dl": 1}), (-1, {fs([V, W]): 1, fs([Kn]): -1, "μH": 1, mx: -1}))
    inst_fact(name, f"inst_partner{'X' if o == 0 else 'Y'} hE hdec hEA", lf)
    INST[name] = ("partner", o, V, W, Kn)


def pcopy(o):
    X, p = R.nms(o, ["rX", "rp"])
    mx = R.cst(o, "μX")
    name = "pcX" if o == 0 else "pcY"
    lf = lf_add((1, {mx: 3, "Dl": 1, "μH": -1}), (-1, {fs([X, p]): 2, fs([p]): -1}))
    inst_fact(name, f"inst_pcopy{'X' if o == 0 else 'Y'} hE hdec hEA", lf)
    INST[name] = ("pcopy", o, X, p)


def copy_lf(k, B, V, W, U, q):
    I = lambda a, b, c: S.Ilf(a, b, c)
    nb, nc = k - 1, k + k * (k - 1) // 2
    lhs = lf_add((k, I([B, V], [q], [W])))
    rhs = lf_add((1, I([B], [V], [W])), (nb, I([B], [U], [W])), (nb, I([V], [q], [U, W])),
                 (nc, I([B], [q], [V, W])), (nc, I([V], [q], [B, W])))
    return lhs, rhs


def copyinst(tag, k, o, B, V, W, U, q):
    B, V, W, U, q = R.nms(o, [B, V, W, U, q])
    R.sync()
    lhs, rhs = copy_lf(k, B, V, W, U, q)
    name = f"{tag}{'X' if o == 0 else 'Y'}"
    inst_fact(name, f"inst_{name} (μ0 := μ0)", lf_add((1, rhs), (-1, lhs)))
    INST[name] = ("copy", k, B, V, W, U, q, lhs, rhs)


# ---------------------------------------------------------------- rows
R.base()
for n in ["rX", "rY", "rC", "rCp", "rXp", "rE", "rEp", "rYp"]:
    R.boundA(n)


def rows(o):
    c, d, ci, sym, mono = R.cmi, R.det, R.ci, R.sym, R.mono
    # ---- §2: the move at one endpoint
    ci(o, "X1", ["rX"], ["rC"], ["rY"])
    sym(o, "Xb", ["rX", "rY"])
    sym(o, "Xb", ["rX"])
    sym(o, "Xa", ["rX"])
    sym(o, "Xa", ["rC"])
    d(o, ["rL", "rX"], ["rX", "rY", "rC"])
    c(o, ["rL"], ["rX"])
    d(o, ["rC", "rY", "rL"], ["rX", "rY", "rC"])
    d(o, ["rC", "rL"], ["rC", "rD0"])
    d(o, ["rY", "rL"], ["rY", "rF"])
    c(o, ["rC"], ["rD0"])
    c(o, ["rY"], ["rF"])
    for n in ["rD0", "rF"]:
        R.boundD(R.nm(o, n))
    ci(o, "X2", ["rX", "rC"], ["rCp"], ["rY", "rL"])
    ci(o, "X2", ["rC"], ["rCp"], ["rY", "rL"])
    d(o, ["rX", "rC", "rY", "rL"], ["rX", "rY", "rC"])
    d(o, ["rX", "rC", "rCp", "rY", "rL"], ["rX", "rY", "rC", "rp"])
    d(o, ["rCp", "rY", "rL"], ["rXp", "rCp", "rY"])
    sym(o, "Xa", ["rC", "rY", "rL"])
    sym(o, "Xa", ["rC", "rL"])
    sym(o, "Xa", ["rX", "rC"])
    sym(o, "Xa", ["rX", "rC", "rY"])
    sym(o, "Xa", ["rC", "rY"])
    # (R2), first bound
    d(o, ["rX", "rC", "rp"], ["rX", "rC", "rXp", "rCp"])
    d(o, ["rX", "rC", "rF"], ["rX", "rC"])
    d(o, ["rXp", "rCp", "rF"], ["rXp", "rCp"])
    d(o, ["rX", "rC", "rXp", "rCp", "rF"], ["rX", "rC", "rp"])
    c(o, ["rX", "rC"], ["rXp", "rCp"], ["rF"])
    c(o, ["rF"], ["rY"])
    c(o, ["rX"], ["rC"])
    c(o, ["rY"], ["rX", "rC"], ["rp"])
    # (R2), second bound
    c(o, ["rX"], ["rC"], ["rp", "rY"])
    sym(o, "Xb", ["rX", "rp", "rY"])
    # (R2), third bound
    d(o, ["rY", "rC", "rCp", "rL"], ["rX", "rC", "rCp", "rL"])
    d(o, ["rC", "rCp", "rL", "rD0", "rp"], ["rC", "rCp", "rL"])
    d(o, ["rX", "rC", "rCp", "rL", "rD0", "rp"], ["rX", "rC", "rCp", "rL"])
    c(o, ["rX"], ["rC", "rCp", "rL"], ["rD0", "rp"])
    c(o, ["rCp"], ["rC"], ["rL"])
    d(o, ["rX", "rD0"], ["rX", "rY"])
    d(o, ["rX", "rD0", "rp"], ["rX", "rY", "rp"])
    # ---- §3: the fresh partner
    partner(o)
    pcopy(o)
    d(o, ["rX", "rCp", "rXp", "rC", "rY"], ["rX", "rY", "rC", "rp"])
    d(o, ["rX", "rCp", "rY"], ["rX", "rCp", "rY", "rK1"])
    d(o, ["rX", "rCp", "rXp", "rC", "rY", "rK1"], ["rX", "rY", "rC", "rp"])
    c(o, ["rXp", "rC"], ["rX", "rCp", "rY"], ["rK1"])
    d(o, ["rXp", "rC", "rK1"], ["rXp", "rC"])
    c(o, ["rXp", "rC"], ["rX", "rCp"], ["rK1"])
    d(o, ["rX", "rCp", "rK1"], ["rX", "rCp"])
    d(o, ["rX", "rCp", "rXp", "rC", "rK1"], ["rX", "rC", "rp"])
    d(o, ["rX", "rCp", "rXp"], ["rX", "rC", "rp"])
    d(o, ["rX", "rXp"], ["rX", "rp"])
    # ---- §4 and §7: the moves must reveal information
    d(o, ["rU", "rYp"], ["rX", "rY", "rq"])
    d(o, ["rXp", "rW"], ["rX", "rYp", "rp"])
    ci(o, "XY", ["rp"], ["rq"], ["rX", "rY"])
    ci(o, "XY", ["rC", "rp"], ["rq"], ["rX", "rY"])
    ci(o, "XY", ["rCp"], ["rq"], ["rX", "rY"])
    ci(o, "XY", ["rC", "rCp"], ["rq"], ["rX", "rY"])
    sym(o, "Ya", ["rX", "rY"])
    sym(o, "Ya", ["rY"])
    d(o, ["rX", "rY", "rYp"], ["rX", "rY", "rq"])
    d(o, ["rX", "rY", "rYp", "rp"], ["rX", "rY", "rp", "rq"])
    d(o, ["rX", "rY", "rYp", "rp", "rC"], ["rX", "rY", "rp", "rq", "rC"])
    d(o, ["rp", "rY", "rX", "rYp"], ["rX", "rY", "rp", "rq"])
    c(o, ["rW"], ["rXp"])
    # t1
    c(o, ["rX"], ["rYp", "rp"], ["rW"])
    d(o, ["rW", "rYp", "rp"], ["rYp", "rp"])
    d(o, ["rX", "rW", "rYp", "rp"], ["rX", "rYp", "rp"])
    c(o, ["rC"], ["rYp", "rp"], ["rW", "rX"])
    d(o, ["rC", "rW", "rX", "rYp", "rp"], ["rC", "rX", "rYp", "rp"])
    d(o, ["rW", "rX", "rYp", "rp"], ["rX", "rYp", "rp"])
    c(o, ["rC"], ["rY"], ["rX", "rYp", "rp"])
    # t2
    d(o, ["rU", "rq"], ["rX", "rq"])
    d(o, ["rY", "rU", "rq"], ["rX", "rY", "rq"])
    c(o, ["rCp"], ["rX", "rq"], ["rU", "rY"])
    d(o, ["rU", "rY", "rX", "rq"], ["rX", "rY", "rq"])
    d(o, ["rCp", "rU", "rY", "rX", "rq"], ["rCp", "rX", "rY", "rq"])
    c(o, ["rY"], ["rU", "rCp"], ["rR"])
    d(o, ["rR", "rU", "rCp"], ["rU", "rCp"])
    d(o, ["rY", "rR", "rU", "rCp"], ["rY", "rU", "rCp"])
    c(o, ["rU"], ["rCp"])
    # upper side of §4
    d(o, ["rWX", "rC"], ["rWX", "rC", "rNn"])
    d(o, ["rWC", "rX"], ["rWC", "rX", "rNn"])
    c(o, ["rWX", "rC"], ["rWC", "rX"], ["rNn"])
    d(o, ["rWX", "rC", "rWC", "rX", "rNn"], ["rW", "rX", "rC"])
    c(o, ["rWX"], ["rC"])
    c(o, ["rWC"], ["rX"])
    for n in ["rWX", "rWC", "rV"]:
        R.boundD(R.nm(o, n))
    d(o, ["rR", "rY"], ["rNn", "rY"])
    c(o, ["rNn"], ["rY"])
    d(o, ["rR", "rV"], ["rR", "rV", "rU", "rCp", "rY"])
    mono(o, ["rU", "rCp", "rY"], ["rR", "rV", "rU", "rCp", "rY"])
    c(o, ["rR"], ["rV"])
    # ---- §7: (R11)
    d(o, ["rp", "rYp", "rq"], ["rp", "rY", "rq"])
    d(o, ["rYp", "rq"], ["rY", "rq"])
    c(o, ["rp"], ["rq"], ["rY"])
    c(o, ["rX"], ["rq"], ["rp", "rYp"])
    sym(o, "Ya", ["rX", "rYp"])
    sym(o, "Ya", ["rq", "rYp"])
    sym(o, "Ya", ["rYp"])
    sym(o, "Ya", ["rX", "rq", "rYp"])
    d(o, ["rmq", "rY"], ["rq", "rY"])
    d(o, ["rX", "rmq", "rY"], ["rX", "rq", "rY"])
    d(o, ["rp", "rq", "rX", "rYp"], ["rp", "rY", "rX", "rYp"])
    d(o, ["rq", "rX", "rYp"], ["rY", "rX", "rYp"])
    # ---- §5: five copies
    copyinst("c5q", 5, o, "rYp", "rV", "rZ0", "rU", "rq")
    for X, Y in [(["rYp", "rV"], ["rX", "rYp"]), (["rYp", "rV", "rq"], ["rX", "rYp", "rq"]),
                 (["rV", "rq", "rYp"], ["rX", "rYp", "rq"]), (["rV", "rU"], ["rY", "rU"]),
                 (["rV", "rq", "rU"], ["rY", "rq", "rU"]), (["rq", "rD0"], ["rq", "rmD0"]),
                 (["rD0"], ["rmD0"]), (["rmq"], ["rq"]), (["rX", "rY", "rmq"], ["rX", "rY", "rq"]),
                 (["rU", "rY"], ["rV", "rY"]), (["rq", "rU"], ["rq", "rX"])]:
        d(o, X, Y)
    sym(o, "Ya", ["rX", "rYp", "rq"])
    sym(o, "Ya", ["rq", "rV"])
    sym(o, "Ya", ["rV"])
    d(o, ["rmq", "rD0"], ["rq", "rD0"])
    c(o, ["rV"], ["rY"])
    # zero form
    for T in [["rYp", "rV"], ["rYp"], ["rV"], ["rU"], ["rYp", "rU"], ["rV", "rU"], ["rq", "rU"],
              ["rV", "rq", "rU"], ["rq"], ["rYp", "rV", "rq"], ["rq", "rV"], ["rYp", "rq"],
              ["rYp", "rV", "rq"]]:
        d(o, T + ["rZ0"], T)
    S.fact(f"z0_{o}", f"  have z0_{o} : {S.H(['rZ0'])} = 0 := Hs_zero_form (vec := vR) "
           f"(L6 μ0) rZ0 (by decide)", {fs(["rZ0"]): -1}, "eq")
    # ---- §8: five copies given X
    copyinst("c5x", 5, o, "rCp", "rJ", "rX", "rP", "rXp")
    for X, Y in [(["rCp", "rJ", "rX"], ["rCp", "rY", "rX"]),
                 (["rCp", "rJ", "rXp", "rX"], ["rX", "rY", "rC", "rp"]),
                 (["rXp", "rX"], ["rX", "rp"]), (["rJ", "rCp", "rY"], ["rCp", "rY"]),
                 (["rX", "rJ", "rCp", "rY"], ["rX", "rCp", "rY"]),
                 (["rX", "rCp", "rJ"], ["rX", "rCp", "rY"]),
                 (["rX", "rCp", "rXp"], ["rX", "rC", "rp"]),
                 (["rX", "rCp", "rJ", "rXp"], ["rX", "rY", "rC", "rp"]),
                 (["rLb", "rC"], ["rX", "rY", "rC"]),
                 (["rX", "rDC", "rLb"], ["rX", "rDC"]), (["rXp", "rJ", "rLb"], ["rXp", "rJ"]),
                 (["rX", "rDC", "rXp", "rJ", "rLb"], ["rX", "rXp", "rJ"]),
                 (["rX", "rCp", "rP"], ["rX", "rY", "rC", "rp"]),
                 (["rX", "rP", "rJ"], ["rX", "rC", "rH0"]), (["rX", "rP", "rXp"], ["rX", "rY", "rp"]),
                 (["rX", "rP", "rJ", "rXp"], ["rX", "rY", "rC", "rp"]),
                 (["rXp", "rH0"], ["rX", "rY", "rp"]), (["rX", "rH0"], ["rX", "rP"]),
                 (["rX", "rP"], ["rX", "rtV"]), (["rX", "rXp", "rJ", "rCp"], ["rX", "rY", "rC", "rp"]),
                 (["rX", "rXp", "rJ"], ["rX", "rXp", "rJ"])]:
        d(o, X, Y)
    c(o, ["rX"], ["rCp", "rY"], ["rJ"])
    c(o, ["rCp"], ["rX"])
    c(o, ["rLb"], ["rC"])
    sym(o, "Xa", ["rX", "rDC"])
    c(o, ["rX", "rDC"], ["rXp", "rJ"], ["rLb"])
    c(o, ["rXp"], ["rJ"])
    sym(o, "Xb", ["rX", "rH0"])
    c(o, ["rX"], ["rC"], ["rH0"])
    c(o, ["rX"], ["rCp"])
    R.boundD(R.nm(o, "rJ"))
    sym(o, "Xa", ["rCp", "rY"])
    c(o, ["rX"], ["rCp"], ["rY"])
    c(o, ["rp"], ["rY"], ["rX", "rYp"])


rows(0)
rows(1)
R.sync()

# ---------------------------------------------------------------- quantities
Hq, Iq, Kc = R.H, R.I, R.K
G = {"Sl": Fr(1)}
Nn = {"N": Fr(1)}
Ds = {"Dl": Fr(1)}
sig = lf_add((2, Nn), (-1, G))
th = lf_add((2, Ds), (-1, Nn), (-1, G))
lam = lf_add((2, G), (-2, Nn), (-1, Ds))
A0 = lf_add((1, Nn), (1, Ds), (-1, G))
i_ = lf_add((1, Hq(0, "rX")), (1, Hq(0, "rY")), (-1, Hq(0, "rX", "rY")))


def mu(o):
    return lf_add((1, Hq(o, "rX", "rY", "rp")), (-1, Hq(o, "rX", "rY")))


def M(o):
    return lf_add((1, Hq(o, "rp")), (-1, mu(o)))


def j(o):
    return Iq(o, ["rY"], ["rp"])


def l(o):
    return Iq(o, ["rY"], ["rp"], ["rX"])


def dd(o):
    return lf_add((1, Hq(o, "rX", "rY", "rC", "rp")), (-1, Hq(o, "rX", "rY", "rC")))


def delta(o):
    return Iq(o, ["rX"], ["rC"], ["rY", "rp"])


def w(o):
    return Iq(o, ["rX"], ["rCp"], ["rY"])


def kk(o):
    return Iq(o, ["rp"], ["rYp"])


def eps(o):
    return Iq(o, ["rp"], ["rY"], ["rX", "rYp"])


def KK(o):
    return lf_add((1, kk(o)), (2, eps(o)))


def z1(o):
    return Iq(o, ["rYp"], ["rU"])


def z2(o):
    return Iq(o, ["rY"], ["rq"], ["rU"])


def z(o):
    return lf_add((1, z1(o)), (1, z2(o)))


def le(lhs, rhs):
    return lf_add((1, rhs), (-1, lhs))


BOX = []   # (name, o, doc, lhs, rhs)


def box(name, o, doc, lhs, rhs):
    BOX.append((f"{name}{'X' if o == 0 else 'Y'}", o, doc, lhs, rhs))


for o in (0, 1):
    q = 1 - o
    box("rv_R1", o, "(R1): `H(p | X, Y, C) ≥ λ`", lam, dd(o))
    box("rv_R2a", o, "(R2), first bound: `I(X, C, p; Y) ≤ 4 i`",
        Iq(o, ["rX", "rC", "rp"], ["rY"]), lf_add((4, i_)))
    box("rv_R2b", o, "(R2), second bound: `M_p ≤ μ - λ + j_p`", M(o),
        lf_add((1, mu(o)), (-1, lam), (1, j(o))))
    box("rv_R2c", o, "(R2), third bound: `H(p | D₀) ≤ μ + 4σ + θ`",
        lf_add((1, Hq(o, "rD0", "rp")), (-1, Hq(o, "rD0"))), lf_add((1, mu(o)), (4, sig), (1, th)))
    box("rv_R5a", o, "(R5), first bound: `2 l_p ≤ 2σ + θ + j_p`", lf_add((2, l(o))),
        lf_add((2, sig), (1, th), (1, j(o))))
    box("rv_R5b", o, "(R5), second bound: `j_p ≤ 4σ`", j(o), lf_add((4, sig)))
    box("rv_w", o, "§7: `w_p ≤ 2σ + θ`", w(o), lf_add((2, sig), (1, th)))
    box("rv_R11", o, "§7: `j_p ≤ k_p + l_q + ε_p`", j(o),
        lf_add((1, kk(o)), (1, l(q)), (1, eps(o))))
    box("rv_R12", o, "§7: `2g + d + ν + z_q + z_{2q} + K_p ≤ 3s + 6i + 2w_p + M_p + 2M_q - 2j_q`",
        lf_add((2, G), (1, dd(o)), (1, mu(q)), (1, z(o)), (1, z2(o)), (1, KK(o))),
        lf_add((3, Ds), (6, i_), (2, w(o)), (1, M(o)), (2, M(q)), (-2, j(q))))
    box("rv_R10", o, "(R10) before averaging: `5 M_q ≤ A₀ + 4 z_q + 15 (4σ + θ + l_q)`",
        lf_add((5, M(q))), lf_add((1, A0), (4, z(o)), (60, sig), (15, th), (15, l(q))))
    box("rv_zb", o, "§5: `z_q ≤ 3σ + θ`", z(o), lf_add((3, sig), (1, th)))
    box("rv_R15", o, "(R15) before averaging: "
        "`5 M_p ≤ A₀ + 90σ + 30θ - 10 w_p + 4 (z_p + z_{2p}) + 3 δ_p - 5 l_p + 5 j_p`",
        lf_add((5, M(o))), lf_add((1, A0), (90, sig), (30, th), (-10, w(o)), (4, z(q)),
                                  (4, z2(q)), (3, delta(o)), (-5, l(o)), (5, j(o))))
    box("rv_d0", o, "`δ_p ≥ 0`", {}, delta(o))
    box("rv_w0", o, "`w_p ≥ 0`", {}, w(o))
    box("rv_e0", o, "`ε_p ≥ 0`", {}, eps(o))
    box("rv_did", o, "§7: `δ_p = μ - d - M_p + j_p` (one direction)", delta(o),
        lf_add((1, mu(o)), (-1, dd(o)), (-1, M(o)), (1, j(o))))
    box("rv_did'", o, "§7: `δ_p = μ - d - M_p + j_p` (other direction)",
        lf_add((1, mu(o)), (-1, dd(o)), (-1, M(o)), (1, j(o))), delta(o))
BOX.append(("rv_iσ", 0, "`i ≤ σ`", i_, sig))

if __name__ == "__main__":
    mode = sys.argv[1]
    bad = 0
    for name, o, doc, lhs, rhs in BOX:
        ok = S.check(le(lhs, rhs))
        if not ok:
            bad += 1
        print(f"{name:12s} {'ok' if ok else 'FAILS'}")
    print("forms:", len(R.reg.names), "rows:", len(S.pool), "failing:", bad)


# ================================================================ Lean output
import re

HYP_TEXT = {
    "hE": "(hE : ∀ e ∈ μ0.s, e ∈ E)",
    "hdec": "(hdec : DecodesS E)",
    "hEA": "(hEA : E ⊆ A ×ˢ A)",
    "hH": "(hH : μ0.H id = Real.log (A + A).card)",
    "hθ": "(hθ : 0 ≤ 2 * Real.log (A - A).card - Real.log A.card - Real.log (A + A).card)",
}
HYP_ORDER = ["hE", "hdec", "hEA", "hH", "hθ"]


def atom_text(a):
    if isinstance(a, str):
        return CONST[a]
    return S.H(sorted(a, key=lambda n: S.idx[n]))


def atom_key(a):
    if isinstance(a, str):
        return (0, a)
    return (1, len(a), sorted(S.idx[n] for n in a))


def render(lf):
    items = sorted(((a, c) for a, c in lf.items() if c != 0), key=lambda t: atom_key(t[0]))
    if not items:
        return "0"
    out = []
    for k, (a, c) in enumerate(items):
        t = atom_text(a)
        mag = abs(c)
        if mag == 1:
            term = t
        elif mag.denominator == 1:
            term = f"{mag.numerator} * {t}"
        else:
            term = f"({mag.numerator} / {mag.denominator} : ℝ) * {t}"
        if k == 0:
            out.append(term if c > 0 else f"-{term}")
        else:
            out.append(("+ " if c > 0 else "- ") + term)
    return "\n      ".join(out) if len(out) > 4 else " ".join(out)


def tokens(lines):
    return set(re.findall(r"[A-Za-zθ_][A-Za-z0-9θ_']*", "\n".join(lines)))


def finish(lines):
    """Add the edge facts the lines use; return (lines, hypotheses used)."""
    tok = tokens(lines)
    pre = [R.edge_lines[e] for e in R.edge_lines if e in tok]
    lines = pre + [l for l in lines if l != ""]
    tok = tokens(lines)
    return lines, [h for h in HYP_ORDER if h in tok]


HEADER = '''open Finset Function
open scoped Pointwise

noncomputable section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace FP

open FinDist

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
'''


def write_forms(path):
    reg = R.reg
    n = len(reg.names)
    vecs = ",\n  ".join("![" + ", ".join(str(x) for x in v) + "]" for v in reg.vecs)
    abbrevs = "\n".join(f"/-- `{d}` -/ abbrev {nm} : Fin NR := {i}"
                        for i, (nm, d) in enumerate(zip(reg.names, reg.docs)))
    txt = f'''import FreimanPigarevReverse.MoveRows

/-!
# Named forms of the reverse proof

Generated by `scripts/gen_reverse.py`.

Coordinates of the two-move law `L6 μ0`: `X, Y, C, C', E, E'` are `0, … , 5`.  `C, C'` are the
witnesses of the move at `X`, `E, E'` those of the move at `Y`; `p = C - C'`, `X' = X - p`,
`q = E - E'`, `Y' = Y - q`.  The list is closed under the transposition
`X ↔ Y, C ↔ E, C' ↔ E'`.
-/

{HEADER}
/-- Number of named forms. -/
abbrev NR : ℕ := {n}

/-- The named forms. -/
def vR : Fin NR → Fin 6 → ℤ := ![
  {vecs}]

{abbrevs}

/-- A named form equal to zero has entropy zero. -/
lemma Hs_zero_form {{K N : ℕ}} {{vec : Fin N → Fin K → ℤ}} (μ : FinDist (Fin K → G)) (n : Fin N)
    (h : vec n = 0) : Hs vec μ {{n}} = 0 := by
  rw [← Hs_empty (vec := vec) μ]
  apply Hs_eq_of_detV
  · intro m hm
    simp at hm
  · intro m hm
    rw [Finset.mem_singleton.1 hm, h]
    exact detV_zero

end FP
'''
    open(path, "w").write(txt)


def lean_vec(v):
    return "![" + ", ".join(str(x) for x in v) + "]"


def write_inst(path, copy_names=None):
    vec = R.reg.vec
    out = [f'''import FreimanPigarevReverse.RForms
import FreimanPigarevReverse.PCopy
import FreimanPigarevReverse.Copy5

/-!
# The fresh partner, the copies given the displacement and the copy inequality on `L6 μ0`

Generated by `scripts/gen_reverse.py`.  Each lemma applies one general lemma (`partner`,
`pcopy`, `copy5`) to a linear image of the two-move law.  The transposed versions use the
edge law `μ0.map Prod.swap` on the graph `E.image Prod.swap`.
-/

{HEADER}
variable {{μ0 : FinDist (G × G)}} {{E : Finset (G × G)}} {{A : Finset G}}

lemma swap_supp (hE : ∀ e ∈ μ0.s, e ∈ E) : ∀ e ∈ (μ0.map Prod.swap).s, e ∈ E.image Prod.swap := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
  exact Finset.mem_image_of_mem _ (hE x hx)

lemma swap_dec (hdec : DecodesS E) : DecodesS (E.image Prod.swap) := by
  intro e he e' he' h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 he'
  have : x = y := hdec x hx y hy (by simpa [add_comm] using h)
  rw [this]

lemma swap_sub (hEA : E ⊆ A ×ˢ A) : E.image Prod.swap ⊆ A ×ˢ A := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
  have := Finset.mem_product.1 (hEA hx)
  exact Finset.mem_product.2 ⟨this.2, this.1⟩

lemma swap_H : (μ0.map Prod.swap).H id = μ0.H id := by
  rw [map_H]
  exact μ0.H_eq_of_det Prod.swap Prod.swap (fun x _ => (Prod.swap_swap x).symm) (fun x _ => rfl)

lemma swap_Hfst : (μ0.map Prod.swap).H Prod.fst = μ0.H Prod.snd := by
  rw [map_H]
  rfl

lemma swap_law : SameLaw (μ0.map Prod.swap) Prod.fst μ0 Prod.snd := fun b => by
  rw [map_mass]
  rfl
''']
    # ---- partner
    for o in (0, 1):
        V, W, Kn = R.nms(o, ["rXp", "rC", "rK1"])
        tag = "X" if o == 0 else "Y"
        mu = "μ0" if o == 0 else "(μ0.map Prod.swap)"
        lawV = "L6_lawXp" if o == 0 else "L6_lawYp"
        lawchain = (f"exact ({lawV} (μ0 := μ0)) b" if o == 0 else
                    f"exact (({lawV} (μ0 := μ0)).trans swap_law.symm) b")
        args = "hE hdec hEA" if o == 0 else "(swap_supp hE) (swap_dec hdec) (swap_sub hEA)"
        kw = A_KIND_OF(vec(W))
        mx = "μ0.H Prod.fst" if o == 0 else "μ0.H Prod.snd"
        fixH = "" if o == 0 else "  rw [swap_H, swap_Hfst] at h\n"
        sV, sVW = S.sset([V]), S.sset([V, W])
        out.append(f'''/-- The fresh partner applied to `({V}, {W})`. -/
lemma inst_partner{tag} (hE : ∀ e ∈ μ0.s, e ∈ E) (hdec : DecodesS E) (hEA : E ⊆ A ×ˢ A) :
    Hs vR (L6 μ0) {sVW} - Hs vR (L6 μ0) {{{Kn}}} + (μ0.H id - {mx})
      ≤ Real.log (A - A).card := by
  set M : Fin 2 → Fin 6 → ℤ := ![{lean_vec(vec(V))}, {lean_vec(vec(W))}] with hM
  set κ := (L6 μ0).map (lin M) with hκ
  have hV : SameLaw κ (fun ω => ω 0) {mu} Prod.fst := by
    intro b
    rw [hκ, map_mass]
    {lawchain}
  have hW : ∀ ω ∈ κ.s, ω 1 ∈ A := by
    intro ω hω
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hω
    exact (inA_{kw} (vec := vR) hE hEA {W} (by decide)) x hx
  have h := partner hV {args} hW
  have e1 : κ.H id = Hs vR (L6 μ0) {sVW} := by
    rw [hκ, map_H, Hs_eq_H_lin ![{V}, {W}] {sVW} (by decide)]
    have hm : (fun i => vR (![{V}, {W}] i)) = M := by
      rw [hM]; decide
    rw [hm]
    rfl
  have e2 : κ.H (fun ω => ω 0 + ω 1) = Hs vR (L6 μ0) {{{Kn}}} := by
    rw [hκ, map_H, Hs_single]
    congr 1
    funext x
    simp only [val, lin, hM]
    rw [← evalv_add]
    congr 1
    decide
{fixH}  rw [e1, e2] at h
  exact h
''')
    # ---- pcopy
    for o in (0, 1):
        X, p, Xp = R.nms(o, ["rX", "rp", "rXp"])
        tag = "X" if o == 0 else "Y"
        mu = "μ0" if o == 0 else "(μ0.map Prod.swap)"
        lawX = "L6_lawX" if o == 0 else "L6_lawY"
        lawXp = "L6_lawXp" if o == 0 else "L6_lawYp"
        sw = "" if o == 0 else ".trans swap_law.symm"
        args = "hE hdec hEA" if o == 0 else "(swap_supp hE) (swap_dec hdec) (swap_sub hEA)"
        mx = "μ0.H Prod.fst" if o == 0 else "μ0.H Prod.snd"
        fixH = "" if o == 0 else "  rw [swap_H, swap_Hfst] at h\n"
        kxp = A_KIND_OF(vec(Xp))
        sXp = S.sset([X, p])
        ordered = sorted([X, p], key=lambda n: S.idx[n])
        out.append(f'''/-- Two copies of `{X}` given `{p}`. -/
lemma inst_pcopy{tag} (hE : ∀ e ∈ μ0.s, e ∈ E) (hdec : DecodesS E) (hEA : E ⊆ A ×ˢ A) :
    2 * Hs vR (L6 μ0) {sXp} - Hs vR (L6 μ0) {{{p}}}
      ≤ 2 * {mx} + Real.log (A - A).card - (μ0.H id - {mx}) := by
  set M : Fin 2 → Fin 6 → ℤ := ![{lean_vec(vec(X))}, {lean_vec(vec(p))}] with hM
  set κ := (L6 μ0).map (lin M) with hκ
  have hX : SameLaw κ (fun ω => ω 0) {mu} Prod.fst := by
    intro b
    rw [hκ, map_mass]
    exact (({lawX} (μ0 := μ0)){sw}) b
  have hXp : SameLaw κ (fun ω => ω 0 - ω 1) {mu} Prod.fst := by
    intro b
    rw [hκ, map_mass]
    refine (FinDist.mass_congr _ (fun x _ => ?_) b).trans ((({lawXp} (μ0 := μ0)){sw}) b)
    simp only [lin, hM]
    rw [← evalv_sub]
    congr 1
    decide
  have hA : ∀ ω ∈ κ.s, ω 0 - ω 1 ∈ A := by
    intro ω hω
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hω
    have h := (inA_{kxp} (vec := vR) hE hEA {Xp} (by decide)) x hx
    simp only [val] at h
    simp only [lin, hM]
    rw [← evalv_sub]
    convert h using 2
    decide
  have h := pcopy hX hXp hA {args}
  have e1 : κ.H id = Hs vR (L6 μ0) {sXp} := by
    rw [hκ, map_H, Hs_eq_H_lin ![{X}, {p}] {sXp} (by decide)]
    have hm : (fun i => vR (![{X}, {p}] i)) = M := by
      rw [hM]; decide
    rw [hm]
    rfl
  have e2 : κ.H (fun ω => ω 1) = Hs vR (L6 μ0) {{{p}}} := by
    rw [hκ, map_H, Hs_single]
    rfl
{fixH}  rw [e1, e2] at h
  exact h
''')
    # ---- copy instances
    for name, spec in INST.items():
        if spec[0] != "copy" or (copy_names is not None and name not in copy_names):
            continue
        out.append(copy_inst_text(name))
    out.append("end FP\n")
    open(path, "w").write("\n".join(out))


def copy_inst_text(name):
    vec = R.reg.vec
    if True:
        spec = INST[name]
        _, k, B, V, W, U, q, lhs, rhs = spec
        ent = [B, V, W, U, q]
        v5n = ["w5B", "w5V", "w5W", "w5U", "w5q"]
        Phi = "![" + ", ".join(lean_vec(vec(n)) for n in ent) + "]"
        # the 12 sets of the copy statement
        sets5 = set()
        for a in list(copy_lf(k, *v5n)[0]) + list(copy_lf(k, *v5n)[1]):
            sets5.add(a)
        rws = []
        for T5 in sorted(sets5, key=lambda t: sorted(v5n.index(x) for x in t)):
            sig5 = sorted(T5, key=lambda x: v5n.index(x))
            sigR = [ent[v5n.index(x)] for x in sig5]
            rws.append(f"Hs_map_lin (vec := v5) (vec' := vR) (L6 μ0) {name}Φ "
                       f"![{', '.join(sig5)}] ![{', '.join(sigR)}] "
                       f"{{{', '.join(sig5)}}} {S.sset(sigR)} (by decide) (by decide) (by decide)")
        rw = ",\n    ".join(rws)
        return (f'''/-- Entries `(B, V, W, U, q)` of the copy inequality. -/
def {name}Φ : Fin 5 → Fin 6 → ℤ := {Phi}

/-- The copy inequality ({k} copies) for `(B, V, W, U, q) = ({", ".join(ent)})`. -/
lemma inst_{name} :
    {render(lhs)}
    ≤ {render(rhs)} := by
  have h := copy{k} ((L6 μ0).map (lin {name}Φ))
  rw [{rw}] at h
  linear_combination h
''')


def A_KIND_OF(v):
    from rvforms import A_KIND
    return A_KIND[tuple(v)]


BOX_HYPS = {}
SNAP = None   # row set of the Part I estimates (None: the whole pool)


def write_boxes(paths):
    per = (len(BOX) + len(paths) - 1) // len(paths)
    chunks = [BOX[i:i + per] for i in range(0, len(BOX), per)]
    used_total = 0
    for idx, (path, chunk) in enumerate(zip(paths, chunks)):
        imp = "import FreimanPigarevReverse.RInst" if idx == 0 else \
            f"import FreimanPigarevReverse.RIneq{idx}"
        out = [f'''{imp}

/-!
# Estimates of Part I, file {idx + 1}

Generated by `scripts/gen_reverse.py`.  Every estimate is proved from rows on the two-move
law (submodularity, mutual determination, independence of the witnesses, the symmetries of
each move, the bounds by `log |A|` and `log |A - A|`, and the three general lemmas), with
weights found by a linear program and checked by `linear_combination`.  `X` in a name means
the displayed orientation, `Y` the transposed one.
-/

{HEADER}
variable {{μ0 : FinDist (G × G)}} {{E : Finset (G × G)}} {{A : Finset G}}
''']
        for name, o, doc, lhs, rhs in chunk:
            used = set()
            lines = S.prove(le(lhs, rhs), used=used, rows=SNAP)
            used_total += len(used)
            lines, hyps = finish(lines)
            BOX_HYPS[name] = hyps
            hb = " ".join(HYP_TEXT[h] for h in hyps)
            out.append(f'''/-- {doc}{" (transposed)" if o == 1 else ""}. -/
theorem {name} {hb} :
    {render(lhs)}
    ≤ {render(rhs)} := by
''' + "\n".join(lines) + "\n")
        out.append("end FP\n")
        open(path, "w").write("\n".join(out))
    return used_total


def write_final(path, nparts):
    from rvgen import Space, Row
    F = Space("vR", R.reg.names, R.reg.vecs, "(L6 μ0)", [])
    for name, o, doc, lhs, rhs in BOX:
        hyps = BOX_HYPS[name]
        F.fact(f"b_{name}", f"  have b_{name} := {name} (μ0 := μ0) {' '.join(hyps)}".rstrip(),
               le(lhs, rhs), "ge")
    F.fact("hθ", "", {"Dl": 2, "N": -1, "Sl": -1}, "ge")
    sig_ = lf_add((2, {"N": 1}), (-1, {"Sl": 1}))
    core = lf_add((920, sig_), (281, th), (-6, {"N": 1}))
    lines1 = [l for l in F.prove(core) if l != ""]
    hyps1 = [h for h in HYP_ORDER if h in tokens(lines1)]
    F2 = Space("vR", R.reg.names, R.reg.vecs, "(L6 μ0)", [])
    F2.fact("hc", "  have hc := rev2_core " + " ".join(hyps1), core, "ge")
    F2.fact("hθ", "", {"Dl": 2, "N": -1, "Sl": -1}, "ge")
    lines2 = [l for l in F2.prove({"Dl": 1834, "Sl": -1377}) if l != ""]
    hyps2 = sorted(set(hyps1) | {"hθ"}, key=HYP_ORDER.index)
    out = f'''import FreimanPigarevReverse.RIneq{nparts}

/-!
# The final step of Part I

Generated by `scripts/gen_reverse.py`.  §9 of Part I: the estimates (R10), (R15) and (R12)
with weights 3, 5, 10, then (R11), (R5), `z ≤ 3σ + θ`, `δ, w ≥ 0` and `2A₀ = 1 + σ + θ`, give
`6 ≤ 920σ + 281θ` (`rev2_core`, logarithms in nats, so `1` is `log |A|`).  With `θ ≥ 0` this
is `1377 log |A + A| ≤ 1834 log |A - A|` (`rev2_log`).
-/

{HEADER}
variable {{μ0 : FinDist (G × G)}} {{E : Finset (G × G)}} {{A : Finset G}}

/-- `6 log |A| ≤ 920 σ + 281 θ` with `σ = 2 log |A| - log |A + A|` and
`θ = 2 log |A - A| - log |A| - log |A + A|`. -/
theorem rev2_core {" ".join(HYP_TEXT[h] for h in hyps1)} :
    6 * Real.log A.card ≤ 920 * (2 * Real.log A.card - Real.log (A + A).card)
      + 281 * (2 * Real.log (A - A).card - Real.log A.card - Real.log (A + A).card) := by
''' + "\n".join(lines1) + f'''

/-- Part I in logarithms: `1377 log |A + A| ≤ 1834 log |A - A|`. -/
theorem rev2_log {" ".join(HYP_TEXT[h] for h in hyps2)} :
    1377 * Real.log (A + A).card ≤ 1834 * Real.log (A - A).card := by
''' + "\n".join(lines2) + "\n\nend FP\n"
    open(path, "w").write(out)


if __name__ == "__main__" and sys.argv[1] == "write":
    raise SystemExit("use: gen_cross.py write OUTDIR (it writes the Part I files too)")
    outdir = sys.argv[2]
    nparts = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    write_forms(f"{outdir}/RForms.lean")
    write_inst(f"{outdir}/RInst.lean")
    used = write_boxes([f"{outdir}/RIneq{i + 1}.lean" for i in range(nparts)])
    write_final(f"{outdir}/RFinal.lean", nparts)
    print("rows used in the estimates:", used)
