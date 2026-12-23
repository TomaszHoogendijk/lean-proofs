"""Parts II and III on top of Part I: |A+A| ≤ |A-A|^(4/3 - 106/66495).

Usage: gen_cross.py check            (linear-program check only)
       gen_cross.py write OUTDIR     (write the Lean files)

Imports the Part I rows from gen_reverse.py and adds the rows of Part II (§§1-4) and
Part III (§§1-3).  The Part I estimates keep their own row set (`SNAP`), so their Lean
files do not change.
"""
import sys
sys.path.insert(0, __file__.rsplit("/", 1)[0])
import gen_reverse as G2
from gen_reverse import R, S, lf_add, le, mu, M, j, l, dd, delta, w, kk, eps, KK, z1, z2, z
from gen_reverse import sig, th, lam, A0, i_, G, Nn, Ds, copyinst, INST
from rvforms import tvec

SNAP = list(S.pool.values())
G2.SNAP = SNAP

# ---------------------------------------------------------------- new forms
for n, v, d, tn, td in [("rT", (0, 0, 0, 1, 1, -1), "T = C' + q", "rtT", "E' + p")]:
    R.reg.add(n, v, d)
    R.reg.add(tn, tvec(v), td)
    R.reg.tname[n] = tn
    R.reg.tname[tn] = n
R.sync()

Hq, Iq = R.H, R.I


def x(o):
    return R.K(o, "μX")


def y(o):
    return R.K(o, "μY")


def L1(o):
    return Iq(o, ["rCp"], ["rV"], ["rY"])


def Dq(o):
    return lf_add((1, mu(1 - o)), (-1, lam), (-1, M(1 - o)), (1, j(1 - o)))


def alpha(o):
    return Iq(o, ["rY"], ["rCp"], ["rR"])


def beta(o):
    return Iq(o, ["rY"], ["rNn"])


def rho(o):
    return lf_add((1, Ds), (-1, Hq(o, "rV", "rR")), (1, Hq(o, "rR")))


def U0(o):
    return Iq(o, ["rU"], ["rCp"])


def t2(o):
    return lf_add((1, Hq(o, "rU")), (1, Hq(o, "rCp")), (1, Hq(o, "rY")),
                  (-1, Hq(o, "rU", "rCp", "rY")))


def a8(o):
    return Iq(o, ["rR"], ["rNn"])


def b8(o):
    return lf_add((1, Iq(o, ["rR"], ["rWC"])), (1, Iq(o, ["rNn"], ["rCp"], ["rWC"])))


def c18(o):
    return Iq(o, ["rNn"], ["rCp"], ["rR"])


def c28(o):
    return Iq(o, ["rR"], ["rCp"], ["rNn"])


def m08(o):
    return Iq(o, ["rR", "rNn"], ["rCp"])


def C0(o):
    return Iq(o, ["rq"], ["rCp"])


def Cy(o):
    return Iq(o, ["rq"], ["rCp"], ["rY"])


def ee(o):
    return Iq(o, ["rCp"], ["rY"], ["rX", "rYp"])


def k0(o):
    return Iq(o, ["rCp"], ["rYp"])


def v_(o):
    return Iq(o, ["rX"], ["rJ"])


def h_(o):
    return lf_add((1, sig), (1, w(o)), (-1, v_(o)))


def r_(o):
    return Iq(o, ["rCp"], ["rV"])


def u_(o):
    return lf_add((1, w(o)), (-1, L1(o)))


def gam(o):
    return lf_add((1, C0(o)), (1, Iq(o, ["rX"], ["rY"], ["rYp", "rCp"])))


def Ks(o):
    return lf_add((1, kk(o)), (1, eps(o)))


E_ = lf_add((4, sig), (1, th))


# entries of the five copies given C'
def m05(o):
    return Iq(o, ["rYp", "rV"], ["rq"], ["rCp"])


def a5(o):
    return Iq(o, ["rYp"], ["rV"], ["rCp"])


def b5(o):
    return lf_add((1, Iq(o, ["rYp"], ["rU"], ["rCp"])), (1, Iq(o, ["rV"], ["rq"], ["rU", "rCp"])))


def c15(o):
    return Iq(o, ["rV"], ["rq"], ["rYp", "rCp"])


def c25(o):
    return Iq(o, ["rYp"], ["rq"], ["rV", "rCp"])


# ---------------------------------------------------------------- rows
def rows2(o):
    c, d, ci, sym, mono = R.cmi, R.det, R.ci, R.sym, R.mono
    # ---- Part II §1
    d(o, ["rCp", "rU", "rY"], ["rCp", "rV", "rY"])
    d(o, ["rR", "rCp"], ["rU", "rCp"])
    d(o, ["rY", "rR", "rCp"], ["rY", "rU", "rCp"])
    d(o, ["rR", "rV"], ["rCp", "rY", "rV"])
    c(o, ["rCp"], ["rV"], ["rY"])
    # ---- Part II §2
    copyinst("c8", 8, o, "rR", "rNn", "rZ0", "rWC", "rCp")
    d(o, ["rR", "rNn"], ["rNn", "rY"])
    d(o, ["rR", "rNn", "rCp"], ["rR", "rY", "rCp"])
    d(o, ["rNn", "rCp"], ["rV", "rCp"])
    d(o, ["rY", "rNn", "rCp"], ["rY", "rV", "rCp"])
    d(o, ["rU", "rCp", "rY"], ["rCp", "rY", "rV"])
    for T in [["rR", "rNn"], ["rR"], ["rNn"], ["rWC"], ["rR", "rWC"], ["rNn", "rWC"],
              ["rCp", "rWC"], ["rNn", "rCp", "rWC"], ["rCp"], ["rR", "rNn", "rCp"],
              ["rCp", "rNn"], ["rR", "rCp"], ["rR", "rNn", "rCp"]]:
        d(o, T + ["rZ0"], T)
    # ---- Part II §3
    d(o, ["rT", "rYp"], ["rCp", "rY", "rq"])
    d(o, ["rCp", "rq"], ["rT", "rCp", "rq"])
    d(o, ["rCp", "rq", "rX", "rY"], ["rT", "rCp", "rq", "rX", "rY"])
    c(o, ["rCp", "rq"], ["rX", "rY"], ["rT"])
    d(o, ["rT", "rX", "rY"], ["rWC", "rX", "rY"])
    d(o, ["rR", "rWC"], ["rX", "rY", "rWC"])
    d(o, ["rNn", "rWC"], ["rX", "rWC"])
    d(o, ["rNn", "rCp", "rWC"], ["rX", "rCp", "rWC"])
    d(o, ["rCp", "rYp"], ["rCp", "rYp", "rWC"])
    d(o, ["rX", "rCp", "rYp"], ["rX", "rCp", "rYp", "rWC"])
    c(o, ["rX"], ["rWC"])
    c(o, ["rX"], ["rYp"], ["rCp", "rWC"])
    d(o, ["rX", "rY", "rYp", "rCp"], ["rX", "rY", "rq", "rCp"])
    d(o, ["rY", "rYp"], ["rY", "rq"])
    d(o, ["rCp", "rY", "rYp"], ["rCp", "rY", "rq"])
    d(o, ["rX", "rY", "rYp"], ["rX", "rq", "rYp"])
    d(o, ["rX", "rCp", "rY", "rYp"], ["rX", "rCp", "rq", "rYp"])
    c(o, ["rX"], ["rY"], ["rYp", "rCp"])
    c(o, ["rq"], ["rCp"])
    c(o, ["rq"], ["rCp"], ["rY"])
    c(o, ["rCp"], ["rYp"])
    c(o, ["rCp"], ["rY"], ["rX", "rYp"])
    c(o, ["rCp"], ["rX"], ["rYp"])
    c(o, ["rT"], ["rYp"])
    # ---- Part III §2: t1 and the retained terms
    d(o, ["rC", "rp", "rX", "rYp"], ["rCp", "rp", "rX", "rYp"])
    d(o, ["rC", "rp", "rX", "rYp", "rY"], ["rCp", "rp", "rX", "rYp", "rY"])
    c(o, ["rp"], ["rY"], ["rX", "rYp", "rCp"])
    # ---- Part III §3: the exchange (X, C', Y) -> (C', X, Y)
    sym(o, "Xb", ["rCp", "rD0"])
    sym(o, "Xa", ["rXp", "rDC"])
    sym(o, "Xb", ["rD0"])
    sym(o, "Xa", ["rDC"])
    sym(o, "Xb", ["rCp"])
    d(o, ["rq", "rV"], ["rq", "rV", "rD0"])
    d(o, ["rCp", "rq", "rV"], ["rCp", "rq", "rV", "rD0"])
    c(o, ["rCp"], ["rq", "rV"], ["rD0"])
    # ---- Part III §3: five copies given C'
    copyinst("c5c", 5, o, "rYp", "rV", "rCp", "rU", "rq")
    d(o, ["rYp", "rV", "rCp"], ["rX", "rYp", "rCp"])
    d(o, ["rYp", "rV", "rq", "rCp"], ["rX", "rYp", "rq", "rCp"])
    d(o, ["rCp", "rX", "rYp", "rq"], ["rCp", "rX", "rYp", "rY"])
    d(o, ["rX", "rYp", "rq"], ["rX", "rYp", "rY"])
    d(o, ["rq", "rYp", "rCp"], ["rY", "rYp", "rCp"])
    d(o, ["rV", "rq", "rYp", "rCp"], ["rX", "rY", "rYp", "rCp"])
    d(o, ["rq", "rV", "rCp"], ["rq", "rD0", "rCp"])
    d(o, ["rV", "rCp"], ["rV", "rCp"])
    d(o, ["rYp", "rU", "rCp"], ["rX", "rY", "rq", "rCp"])
    d(o, ["rYp", "rU"], ["rX", "rY", "rq"])
    d(o, ["rU", "rV", "rq", "rCp"], ["rX", "rY", "rq", "rCp"])
    d(o, ["rU", "rV", "rq"], ["rX", "rY", "rq"])
    d(o, ["rU", "rV", "rCp"], ["rY", "rV", "rCp"])
    d(o, ["rU", "rV"], ["rY", "rV"])
    d(o, ["rU", "rq", "rCp"], ["rX", "rq", "rCp"])
    d(o, ["rV", "rq", "rU"], ["rY", "rq", "rU"])
    d(o, ["rV", "rq", "rU", "rCp"], ["rY", "rq", "rU", "rCp"])
    d(o, ["rV", "rU", "rCp"], ["rY", "rU", "rCp"])
    c(o, ["rCp"], ["rX"], ["rq"])
    c(o, ["rCp"], ["rq"])
    R.boundD(R.nm(o, "rD0"))
    # nonnegative terms of the final combination
    c(o, ["rCp"], ["rV"])
    c(o, ["rYp"], ["rU"])
    c(o, ["rp"], ["rYp"])


rows2(0)
rows2(1)
R.sync()

# ---------------------------------------------------------------- estimates
CHK = []    # intermediate identities (checked only)
BOX2 = []   # estimates written to Lean


def chk(name, o, lhs, rhs):
    CHK.append((f"{name}{'X' if o == 0 else 'Y'}", o, lhs, rhs))


def eqchk(name, o, a, b):
    chk(name + "≤", o, a, b)
    chk(name + "≥", o, b, a)


def box2(name, o, doc, lhs, rhs):
    BOX2.append((f"{name}{'X' if o == 0 else 'Y'}", o, doc, lhs, rhs))


for o in (0, 1):
    q = 1 - o
    eqchk("N1a", o, t2(o), lf_add((2, i_), (1, M(q)), (-1, j(q)), (-1, z2(o)), (1, L1(o))))
    eqchk("N1b", o, Iq(o, ["rY"], ["rR"]), lf_add((1, t2(o)), (-1, U0(o)), (-1, alpha(o))))
    eqchk("N3a", o, Hq(o, "rY", "rV"), lf_add((1, G), (1, lam), (-1, i_), (1, Dq(o)), (1, z(o))))
    eqchk("N3", o, Hq(o, "rR"), lf_add((1, G), (1, lam), (-1, Ds), (1, x(o)), (-2, i_), (1, Dq(o)),
                                       (1, z(o)), (-1, L1(o)), (1, rho(o))))
    eqchk("N4a", o, a8(o), lf_add((1, Hq(o, "rR")), (-1, y(o)), (1, beta(o))))
    eqchk("N4c1", o, c18(o), alpha(o))
    eqchk("N4c2", o, c28(o), lf_add((1, i_), (1, L1(o)), (1, Iq(o, ["rV"], ["rY"])),
                                    (-1, r_(o)), (-1, beta(o))))
    eqchk("N4m", o, m08(o), lf_add((1, G), (-1, Ds), (-1, i_), (-1, M(q)), (1, j(q)), (-1, L1(o)),
                                   (1, z2(o)), (1, U0(o)), (1, alpha(o)), (1, rho(o))))
    chk("N5", o, b8(o), lf_add((1, z(o)), (1, rho(o)), (2, w(o)), (-1, L1(o)), (1, j(q)), (1, i_),
                               (-1, gam(o))))
    eqchk("I1a", o, gam(o), lf_add((1, l(q)), (-1, i_), (-1, Cy(o)), (1, k0(o)), (1, ee(o)),
                                   (1, C0(o))))
    chk("I1b", o, lf_add((1, ee(o)), (1, k0(o))), lf_add((1, i_), (1, w(o))))
    eqchk("I5a", o, Iq(o, ["rCp"], ["rD0"]), v_(o))
    chk("I5b", o, lf_add((1, v_(o)), (-1, r_(o))), Iq(o, ["rCp"], ["rq"], ["rV"]))
    eqchk("I6m", o, m05(o), lf_add((1, M(q)), (-1, C0(o)), (1, ee(o))))
    eqchk("I6c1", o, c15(o), lf_add((1, gam(o)), (-1, C0(o))))
    chk("I6c2", o, c25(o), lf_add((1, E_), (1, ee(o)), (-1, v_(o)), (1, r_(o))))
    chk("I6a", o, a5(o), lf_add((1, A0), (1, i_), (1, w(o)), (-1, ee(o)), (-1, k0(o)), (-1, r_(o))))
    chk("I6b", o, b5(o), lf_add((1, z(o)), (1, i_), (1, w(o)), (1, u_(o)), (-1, C0(o)), (-1, k0(o))))
    chk("u0", o, {}, u_(o))
    chk("h0", o, {}, h_(o))

if __name__ == "__main__" and sys.argv[1] == "check":
    bad = 0
    for name, o, lhs, rhs in CHK:
        ok = S.check(le(lhs, rhs))
        if not ok:
            bad += 1
        print(f"{name:12s} {'ok' if ok else 'FAILS'}")
    print("forms:", len(R.reg.names), "rows:", len(S.pool), "failing:", bad)


# ---------------------------------------------------------------- the four sharper estimates
for o in (0, 1):
    q = 1 - o
    box2("cr_I2", o, "(I2) before averaging: (R12) with `K*_p + e_p + α_p + 2 u_p` on the left",
         lf_add((2, G), (1, dd(o)), (1, mu(q)), (1, z(o)), (1, z2(o)), (1, Ks(o)), (1, ee(o)),
                (1, alpha(o)), (2, u_(o))),
         lf_add((3, Ds), (6, i_), (2, w(o)), (1, M(o)), (2, M(q)), (-2, j(q))))
    box2("cr_I3", o, "(I3) before averaging: (R15) with `- 14 h_p` on the right",
         lf_add((5, M(o))),
         lf_add((1, A0), (90, sig), (30, th), (-10, w(o)), (4, z(q)), (4, z2(q)), (3, delta(o)),
                (-5, l(o)), (5, j(o)), (-14, h_(o))))
    box2("cr_I4", o, "(I4) before averaging: eight copies on `(R, N, C', A₁)`",
         lf_add((8, G), (-8, Ds), (-8, M(q))),
         lf_add((1, G), (1, lam), (-1, Ds), (1, x(o)), (-1, y(o)), (49, i_), (108, sig), (36, th),
                (36, L1(o)), (14, w(o)), (28, alpha(o)), (-28, z(o)), (-1, j(q)), (-35, Dq(o)),
                (-8, z2(o)), (-36, r_(o)), (-7, gam(o))))
    box2("cr_I7", o, "(I7) before averaging: five copies of `(Y', V, q, U)` given `C'`",
         lf_add((5, M(q))),
         lf_add((1, A0), (4, z(o)), (5, i_), (5, w(o)), (4, u_(o)), (15, E_), (15, gam(o)),
                (15, h_(o)), (-15, sig), (-15, w(o)), (9, ee(o)), (14, r_(o)), (-14, C0(o)),
                (-5, k0(o))))
    box2("cr_I1a", o, "(I1): `γ_p = l_q - i - C_y + k₀ + e_p + C₀` (one direction)", gam(o),
         lf_add((1, l(q)), (-1, i_), (-1, Cy(o)), (1, k0(o)), (1, ee(o)), (1, C0(o))))
    box2("cr_I1a'", o, "(I1): `γ_p = l_q - i - C_y + k₀ + e_p + C₀` (other direction)",
         lf_add((1, l(q)), (-1, i_), (-1, Cy(o)), (1, k0(o)), (1, ee(o)), (1, C0(o))), gam(o))
    box2("cr_I1b", o, "(I1): `e_p + k₀ ≤ i + w_p`", lf_add((1, ee(o)), (1, k0(o))),
         lf_add((1, i_), (1, w(o))))
    for nm, lf in [("u", u_(o)), ("h", h_(o)), ("r", r_(o)), ("Cy", Cy(o)), ("C0", C0(o)),
                   ("k0", k0(o)), ("e", ee(o)), ("z1", z1(o)), ("kp", kk(o))]:
        box2(f"cr_{nm}0", o, f"`{nm}_p ≥ 0`", {}, lf)

if __name__ == "__main__" and sys.argv[1] == "check":
    bad = 0
    for name, o, doc, lhs, rhs in BOX2:
        ok = S.check(le(lhs, rhs))
        if not ok:
            bad += 1
        print(f"{name:12s} {'ok' if ok else 'FAILS'}")
    print("boxes:", len(BOX2), "failing:", bad)
    # final combination from the boxed estimates
    from rvgen import Space
    F = Space("vR", R.reg.names, R.reg.vecs, "(L6 μ0)", [])
    for name, o, doc, lhs, rhs in G2.BOX + BOX2:
        F.fact(f"b_{name}", "", le(lhs, rhs), "ge")
    F.fact("hθ", "", {"Dl": 2, "N": -1, "Sl": -1}, "ge")
    core = lf_add((7406, sig), (2317, th), (-53, Nn))
    print("final core 53 ≤ 7406σ + 2317θ:", F.check(core))
    core_rn = lf_add((7651, sig), (2360, th), (-53, Nn))
    print("Part II core 53 ≤ 7651σ + 2360θ:", F.check(core_rn))


# ================================================================ Lean output
BOX2_HYPS = {}


def write_xinst(path, names):
    out = [f'''import FreimanPigarevReverse.RForms
import FreimanPigarevReverse.Copy5
import FreimanPigarevReverse.Copy8

/-!
# The copy inequalities of Parts II and III on `L6 μ0`

Generated by `scripts/gen_cross.py`.  Eight copies on `(R, N, C', A₁)` (Part II §2) and five copies
of `(Y', V, q, U)` given `C'` (Part III §3), in both orientations.  Each lemma applies
`copy8` or `copy5` to a linear image of the two-move law.
-/

{G2.HEADER}
variable {{μ0 : FinDist (G × G)}}
''']
    for n in names:
        out.append(G2.copy_inst_text(n))
    out.append("end FP\n")
    open(path, "w").write("\n".join(out))


def write_xboxes(outdir, nparts):
    proofs = []
    for name, o, doc, lhs, rhs in BOX2:
        used = set()
        lines = S.prove(le(lhs, rhs), used=used)
        lines, hyps = G2.finish(lines)
        BOX2_HYPS[name] = hyps
        hb = " ".join(G2.HYP_TEXT[h] for h in hyps)
        txt = (f'''/-- {doc}{" (transposed)" if o == 1 else ""}. -/
theorem {name} {hb} :
    {G2.render(lhs)}
    ≤ {G2.render(rhs)} := by
''' + "\n".join(lines) + "\n")
        proofs.append((len(lines), txt))
    # balance the files by size, keeping the order inside each file
    bins = [[] for _ in range(nparts)]
    load = [0] * nparts
    for k in sorted(range(len(proofs)), key=lambda k: -proofs[k][0]):
        b = min(range(nparts), key=lambda b: load[b])
        bins[b].append(k)
        load[b] += proofs[k][0]
    paths = []
    for b in range(nparts):
        path = f"{outdir}/RXIneq{b + 1}.lean"
        paths.append(path)
        out = [f'''import FreimanPigarevReverse.RInst
import FreimanPigarevReverse.RXInst

/-!
# Estimates of Parts II and III, file {b + 1}

Generated by `scripts/gen_cross.py`.  Proved like the estimates of Part I: rows on the
two-move law with weights from a linear program, checked by `linear_combination`.  `X` in a
name means the displayed orientation, `Y` the transposed one.
-/

{G2.HEADER}
variable {{μ0 : FinDist (G × G)}} {{E : Finset (G × G)}} {{A : Finset G}}
''']
        for k in sorted(bins[b]):
            out.append(proofs[k][1])
        out.append("end FP\n")
        open(path, "w").write("\n".join(out))
    return load


def write_xfinal(path, nparts):
    from rvgen import Space
    F = Space("vR", R.reg.names, R.reg.vecs, "(L6 μ0)", [])
    for name, o, doc, lhs, rhs in G2.BOX + BOX2:
        hyps = G2.BOX_HYPS[name] if name in G2.BOX_HYPS else BOX2_HYPS[name]
        F.fact(f"b_{name}", f"  have b_{name} := {name} (μ0 := μ0) {' '.join(hyps)}".rstrip(),
               le(lhs, rhs), "ge")
    F.fact("hθ", "", {"Dl": 2, "N": -1, "Sl": -1}, "ge")
    core = lf_add((7406, sig), (2317, th), (-53, Nn))
    lines1 = [ln for ln in F.prove(core) if ln != ""]
    hyps1 = [h for h in G2.HYP_ORDER if h in G2.tokens(lines1)]
    F2 = Space("vR", R.reg.names, R.reg.vecs, "(L6 μ0)", [])
    F2.fact("hc", "  have hc := cross_core " + " ".join(hyps1), core, "ge")
    F2.fact("hθ", "", {"Dl": 2, "N": -1, "Sl": -1}, "ge")
    lines2 = [ln for ln in F2.prove({"Dl": 29518, "Sl": -22165}) if ln != ""]
    hyps2 = sorted(set(hyps1) | {"hθ"}, key=G2.HYP_ORDER.index)
    imports = "\n".join(f"import FreimanPigarevReverse.RXIneq{b + 1}" for b in range(nparts))
    out = f'''import FreimanPigarevReverse.RFinal
{imports}

/-!
# The final step of Part III

Generated by `scripts/gen_cross.py`.  §4 of Part III: the estimates (I2), (R10), (I3), (I4),
(I7) with weights 70, 2, 51, 5, 1, then (I1), (R11), (R5) and the nonnegative terms, give
`53 ≤ 7406σ + 2317θ` (`cross_core`, logarithms in nats, so `1` is `log |A|`).  With `θ ≥ 0`
this is `22165 log |A + A| ≤ 29518 log |A - A|` (`cross_log`), and
`29518 / 22165 = 4/3 - 106/66495`.
-/

{G2.HEADER}
variable {{μ0 : FinDist (G × G)}} {{E : Finset (G × G)}} {{A : Finset G}}

/-- `53 log |A| ≤ 7406 σ + 2317 θ` with `σ = 2 log |A| - log |A + A|` and
`θ = 2 log |A - A| - log |A| - log |A + A|`. -/
theorem cross_core {" ".join(G2.HYP_TEXT[h] for h in hyps1)} :
    53 * Real.log A.card ≤ 7406 * (2 * Real.log A.card - Real.log (A + A).card)
      + 2317 * (2 * Real.log (A - A).card - Real.log A.card - Real.log (A + A).card) := by
''' + "\n".join(lines1) + f'''

/-- Part III in logarithms: `22165 log |A + A| ≤ 29518 log |A - A|`. -/
theorem cross_log {" ".join(G2.HYP_TEXT[h] for h in hyps2)} :
    22165 * Real.log (A + A).card ≤ 29518 * Real.log (A - A).card := by
''' + "\n".join(lines2) + "\n\nend FP\n"
    open(path, "w").write(out)


if __name__ == "__main__" and sys.argv[1] == "write":
    outdir = sys.argv[2]
    nparts = int(sys.argv[3]) if len(sys.argv) > 3 else 6
    new = [n for n in INST if n.startswith("c8") or n.startswith("c5c")]
    old = [n for n in INST if n not in new]
    G2.write_forms(f"{outdir}/RForms.lean")
    G2.write_inst(f"{outdir}/RInst.lean", copy_names=old)
    G2.write_boxes([f"{outdir}/RIneq{i + 1}.lean" for i in range(3)])
    G2.write_final(f"{outdir}/RFinal.lean", 3)
    write_xinst(f"{outdir}/RXInst.lean", new)
    load = write_xboxes(outdir, nparts)
    write_xfinal(f"{outdir}/CrossFinal.lean", nparts)
    print("lines per estimate file:", load)
