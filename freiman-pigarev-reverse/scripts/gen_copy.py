"""Writes FreimanPigarevReverse/Copy<k>.lean: the copy inequality with k conditional copies.

For any law κ of (B, V, W, U, q), with c = I(B;q|V,W) + I(V;q|B,W) and
b = I(B;U|W) + I(V;q|U,W):

    k I(B,V;q|W) ≤ I(B;V|W) + (k-1) b + (k + k(k-1)/2) c.

k = 5 is (R9) of Part I, k = 8 is §2 of Part II.  Usage: gen_copy.py k out.lean
"""
import sys
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from fractions import Fraction
from rvgen import Space, lf_add

k = int(sys.argv[1])
out_path = sys.argv[2]
P = f"c{k}"
K = 3 + 2 * k
VEC = f"v{P}"
LAW = f"({P}L{k} κ)"


def U(j):
    return 1 + 2 * j


def Q(j):
    return 2 + 2 * j


def unit(i, n):
    return tuple(1 if t == i else 0 for t in range(n))


def lean_vec(v):
    return "![" + ", ".join(str(x) for x in v) + "]"


def lean_mat(rows):
    return "![" + ", ".join(lean_vec(r) for r in rows) + "]"


names = [f"{P}B", f"{P}V", f"{P}W"]
for j in range(1, k + 1):
    names += [f"{P}U{j}", f"{P}q{j}"]
vectors = [unit(i, K) for i in range(K)]
nB, nV, nW = names[0], names[1], names[2]
nU = {j: names[U(j)] for j in range(1, k + 1)}
nQ = {j: names[Q(j)] for j in range(1, k + 1)}
role = {nB: 0, nV: 1, nW: 2}
for j in range(1, k + 1):
    role[nU[j]] = 3
    role[nQ[j]] = 4
copy_of = {nB: None, nV: None, nW: None}
for j in range(1, k + 1):
    copy_of[nU[j]] = j
    copy_of[nQ[j]] = j

S = Space(VEC, names, vectors, LAW, [])
idx = S.idx

# ---- v5 atoms ----
v5names = ["w5B", "w5V", "w5W", "w5U", "w5q"]
v5idx = {n: i for i, n in enumerate(v5names)}
to5 = {nB: "w5B", nV: "w5V", nW: "w5W", nU[1]: "w5U", nQ[1]: "w5q"}


def s5(T):
    T = sorted(set(T), key=lambda n: v5idx[n])
    return "{" + ", ".join(T) + "}"


def H5(T):
    return f"Hs v5 κ {s5(T)}"


def I5(a, b, c=()):
    a, b, c = set(a), set(b), set(c)
    return lf_add((1, {frozenset(a | c): 1}), (1, {frozenset(b | c): 1}),
                  (-1, {frozenset(c): 1}) if c else (0, {}), (-1, {frozenset(a | b | c): 1}))


def I5txt(a, b, c):
    a, b, c = set(a), set(b), set(c)
    return f"({H5(a | c)} + {H5(b | c)} - {H5(c)} - {H5(a | b | c)})"


B5, V5, W5, U5, q5 = "w5B", "w5V", "w5W", "w5U", "w5q"
nb = k - 1
nc = k + k * (k - 1) // 2
lhs_lf = I5({B5, V5}, {q5}, {W5})
rhs_lf = lf_add((1, I5({B5}, {V5}, {W5})),
                (nb, I5({B5}, {U5}, {W5})), (nb, I5({V5}, {q5}, {U5, W5})),
                (nc, I5({B5}, {q5}, {V5, W5})), (nc, I5({V5}, {q5}, {B5, W5})))
goal = lf_add((1, rhs_lf), (-k, lhs_lf))
stmt_lhs = f"{k} * {I5txt({B5, V5}, {q5}, {W5})}"
stmt_rhs = (f"{I5txt({B5}, {V5}, {W5})}\n      + {nb} * ({I5txt({B5}, {U5}, {W5})}\n"
            f"        + {I5txt({V5}, {q5}, {U5, W5})})\n"
            f"      + {nc} * ({I5txt({B5}, {q5}, {V5, W5})}\n"
            f"        + {I5txt({V5}, {q5}, {B5, W5})})")


# ---- helpers for Lean text ----
def coords_after(j):
    """Coordinates of copies j+1..k."""
    out = []
    for l in range(j + 1, k + 1):
        out += [U(l), Q(l)]
    return out


def dn_chain(T, j):
    """Lean term: Hs VEC LAW T = Hs VEC (cKLj κ) T (T reads no copy after j)."""
    if j == k:
        return None
    terms = [f"({P}st{l} κ {S.sset(T)} (by decide))" for l in range(k, j, -1)]
    t = terms[-1]
    for x in reversed(terms[:-1]):
        t = f"{x}.trans {t}" if t.startswith("(") and False else f"({x}.trans {t})"
    return t


def sig(T):
    T = sorted(set(T), key=lambda n: idx[n])
    return "![" + ", ".join(T) + "]", T


# ---- rows: transfer between v5 and copy 1 ----
stmt_sets = set()
for a in [lhs_lf, rhs_lf]:
    for at in a:
        stmt_sets.add(at)
inv5 = {v: kname for kname, v in to5.items()}
for T5 in sorted(stmt_sets, key=lambda t: sorted(v5idx[n] for n in t)):
    if not T5:
        continue
    T = {inv5[n] for n in T5}
    s13, T13 = sig(T)
    sl5 = "![" + ", ".join(to5[n] for n in T13) + "]"
    name = "tr_" + "".join(sorted(n[2:] for n in T5))
    chain = dn_chain(T, 1)
    hm = (f"(Hs_map_lin κ {P}Emb {s13} {sl5} {S.sset(T)} {s5(T5)} (by decide) (by decide) "
          f"(by decide))")
    lines = [f"  have {name} : {H5(T5)} = {S.H(T)} :=\n    ({chain}.trans {hm}).symm"]
    S.fact(name, lines, lf_add((1, {frozenset(T): 1}), (-1, {frozenset(T5): 1})), 'eq')


# ---- rows: laws of the copies ----
def law_row(T):
    """T reads the key and copy j only; row H(T) = H(T with copy 1)."""
    js = {copy_of[n] for n in T if copy_of[n]}
    assert len(js) == 1
    j = js.pop()
    if j == 1:
        return None
    T1 = {(nU[1] if n == nU[j] else nQ[1] if n == nQ[j] else n) for n in T}
    sj, Tj = sig(T)
    s1, T1s = sig(T1)
    C = [unit(role[n], 5) for n in Tj]
    name = f"lw{j}_" + "".join(sorted(str(role[n]) for n in T))
    lines = [f"  have {name} : {S.H(T)} = {S.H(T1)} :=\n"
             f"    Hs_eq_of_sameLaw {sj} {s1} {S.sset(T)} {S.sset(T1)}\n"
             f"      (sameLaw_lin (({P}law{j} κ).trans ({P}law1 κ).symm) {lean_mat(C)} "
             f"(by decide) (by decide))\n"
             f"      (by decide) (by decide)"]
    return S.fact(name, lines, lf_add((1, {frozenset(T1): 1}), (-1, {frozenset(T): 1})), 'eq')


for j in range(2, k + 1):
    u, q = nU[j], nQ[j]
    for T in [{u, nW}, {nB, u, nW}, {nV, u, nW}, {q, u, nW}, {nV, q, u, nW}, {q, nW},
              {nB, nV, q, nW}, {q, nB, nW}, {q, nV, nW}]:
        law_row(T)


# ---- rows: conditional independence of each new copy given the key ----
def ci_row(j, Pset, Zset):
    key = {nB, nV, nW}
    PC, ZC, PZC = Pset | key, Zset | key, Pset | Zset | key
    name = f"ci{j}_" + str(len(S.pool))
    rws = []
    for T in [PC, ZC, key, PZC]:
        ch = dn_chain(T, j)
        if ch:
            rws.append(ch)
    rw = f"    rw [{', '.join(rws)}]\n" if rws else ""
    lines = [f"  have {name} : {S.H(PC)} + {S.H(ZC)} - {S.H(key)} - {S.H(PZC)} = 0 := by\n"
             f"{rw}"
             f"    exact extM_ci_lin2 ({P}L{j - 1} κ) κ {P}Key w5Key ({P}h{j - 1} κ) {P}out{j} "
             f"{{{U(j)}, {Q(j)}}} (by decide)\n"
             f"      {S.sset(Pset)} {S.sset(Zset)} {S.sset(key)} {S.sset(PC)} {S.sset(ZC)} "
             f"{S.sset(PZC)} ![{nB}, {nV}, {nW}]\n"
             f"      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) "
             f"(by decide)"]
    lf = lf_add((1, {frozenset(PC): 1}), (1, {frozenset(ZC): 1}), (-1, {frozenset(key): 1}),
                (-1, {frozenset(PZC): 1}))
    # row is `e = 0`, i.e. lhs e, rhs 0: linear form rhs - lhs = -e
    return S.fact(name, lines, lf_add((-1, lf)), 'eq')


for j in range(2, k + 1):
    Zh = {nQ[m] for m in range(1, j)}
    ci_row(j, Zh, {nQ[j]})
    ci_row(j, Zh, {nU[j]})
    ci_row(j, Zh, {nU[j], nQ[j]})

# ---- Shannon rows ----
W = {nW}
for F in [nB, nV]:
    for m in range(2, k + 1):
        S.cmi({nQ[l] for l in range(1, m)}, {nQ[m]}, {F, nW})
for h in range(1, k):
    j = h + 1
    Zh = {nQ[m] for m in range(1, h + 1)}
    u, q = nU[j], nQ[j]
    S.cmi({nB}, {u}, Zh | W)
    S.cmi(Zh, {nV}, {u, nB, nW})
    S.cmi({nV}, {q}, Zh | {u, nW})
    S.cmi(Zh, {u}, {nV, nW})
    S.cmi(Zh, {nB}, {u, q, nV, nW})
    S.cmi(Zh, {u}, {q, nW})
Zk = {nQ[m] for m in range(1, k + 1)}
S.cmi({nB}, {nV}, Zk | W)

proof = S.prove(goal)
print("rows in pool:", len(S.pool), " used:", sum(1 for l in proof if l.startswith("  have ")))

# ---- Lean file ----
Ssets = {j: "{" + f"{U(j)}, {Q(j)}" + "}" for j in range(2, k + 1)}
out = []
out.append(f'''import FreimanPigarevReverse.CopyDefs

/-!
# The copy inequality with {k} conditional copies

Generated by `scripts/gen_copy.py {k}`.

For any law `κ` of `(B, V, W, U, q)`, draw {k} copies of `(U, q)` that are independent given
`(B, V, W)`.  With `c = I(B;q|V,W) + I(V;q|B,W)` and `b = I(B;U|W) + I(V;q|U,W)`,

  `{k} I(B,V;q|W) ≤ I(B;V|W) + {nb} b + {nc} c`   (`copy{k}`).

The copies live on `Fin {K} → G`: `B, V, W` are coordinates `0, 1, 2` and copy `j` is
`(U_j, q_j)` at coordinates `2j + 1, 2j + 2`.  Copy `j ≥ 2` is glued to `κ` along the key.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace FP

open FinDist

variable {{G : Type*}} [AddCommGroup G] [DecidableEq G]

/-- Every coordinate as a named form. -/
def {VEC} : Fin {K} → Fin {K} → ℤ := {lean_mat(vectors)}
''')
for i, n in enumerate(names):
    out.append(f"abbrev {n} : Fin {K} := {i}")
emb = [unit(i, 5) if i < 5 else (0,) * 5 for i in range(K)]
out.append(f'''
/-- Copy 1 is `κ` itself. -/
def {P}Emb : Fin {K} → Fin 5 → ℤ := {lean_mat(emb)}

/-- The key `(B, V, W)`. -/
def {P}Key : Fin 3 → Fin {K} → ℤ := {lean_mat([unit(0, K), unit(1, K), unit(2, K)])}
''')
for j in range(2, k + 1):
    ent = ["0"] * K
    ent[U(j)] = "y 3"
    ent[Q(j)] = "y 4"
    out.append(f"/-- Writes `(U, q)` of a point of `κ` into copy {j}. -/\n"
               f"def {P}out{j} (y : Fin 5 → G) : Fin {K} → G := ![{', '.join(ent)}]\n")
for j in range(1, k + 1):
    M = [unit(0, K), unit(1, K), unit(2, K), unit(U(j), K), unit(Q(j), K)]
    out.append(f"/-- `(B, V, W, U_{j}, q_{j})`. -/\ndef {P}M{j} : Fin 5 → Fin {K} → ℤ := {lean_mat(M)}\n")
for j in range(2, k + 1):
    out.append(f"/-- `(U_{j}, q_{j})`. -/\ndef {P}Z{j} : Fin 2 → Fin {K} → ℤ := "
               f"{lean_mat([unit(U(j), K), unit(Q(j), K)])}\n")
out.append(f'''/-- Stage 1: `κ` in copy 1. -/
def {P}L1 (κ : FinDist (Fin 5 → G)) : FinDist (Fin {K} → G) := κ.map (lin {P}Emb)

lemma {P}h1 (κ : FinDist (Fin 5 → G)) :
    ∀ c, ({P}L1 κ).mass (lin {P}Key) c = κ.mass (lin w5Key) c :=
  sameLaw_map_lin κ {P}Emb {P}Key w5Key (by decide)
''')
for j in range(2, k + 1):
    out.append(f'''/-- Stage {j}: copy {j} glued to `κ` along the key. -/
def {P}L{j} (κ : FinDist (Fin 5 → G)) : FinDist (Fin {K} → G) :=
  extM ({P}L{j - 1} κ) κ (lin {P}Key) (lin w5Key) ({P}h{j - 1} κ) {P}out{j} {Ssets[j]}

lemma {P}old{j} (κ : FinDist (Fin 5 → G)) {{p : ℕ}} (M : Fin p → Fin {K} → ℤ)
    (hM : ∀ r, ∀ i ∈ ({Ssets[j]} : Finset (Fin {K})), M r i = 0) :
    SameLaw ({P}L{j} κ) (lin M) ({P}L{j - 1} κ) (lin M) :=
  extM_sameLaw_old (lin M) (lin_ovr_out M {Ssets[j]} hM)

lemma {P}h{j} (κ : FinDist (Fin 5 → G)) :
    ∀ c, ({P}L{j} κ).mass (lin {P}Key) c = κ.mass (lin w5Key) c :=
  fun c => (({P}old{j} κ {P}Key (by decide)) c).trans ({P}h{j - 1} κ c)

lemma {P}st{j} (κ : FinDist (Fin 5 → G)) (T : Finset (Fin {K}))
    (hT : ∀ n ∈ T, ∀ i ∈ ({Ssets[j]} : Finset (Fin {K})), {VEC} n i = 0) :
    Hs {VEC} ({P}L{j} κ) T = Hs {VEC} ({P}L{j - 1} κ) T :=
  Hs_old T hT
''')


def old_chain(Mname, j):
    """SameLaw (cKLk κ) (lin M) (cKLj κ) (lin M)."""
    terms = [f"({P}old{l} κ {Mname} (by decide))" for l in range(k, j, -1)]
    if not terms:
        return None
    t = terms[-1]
    for x in reversed(terms[:-1]):
        t = f"({x}.trans {t})"
    return t


ch = old_chain(f"{P}M1", 1)
out.append(f'''/-- Copy 1 has the law of `κ`. -/
lemma {P}law1 (κ : FinDist (Fin 5 → G)) : SameLaw ({P}L{k} κ) (lin {P}M1) κ (lin v5) :=
  {ch}.trans (sameLaw_map_lin κ {P}Emb {P}M1 v5 (by decide))
''')
for j in range(2, k + 1):
    stage = (f"(sameLaw_ext ({P}L{j - 1} κ) κ {P}Key w5Key ({P}h{j - 1} κ) {P}out{j} {Ssets[j]} "
             f"(by decide)\n    {P}Z{j} w5Z (by decide)\n"
             f"    (by intro r y; fin_cases r <;> simp [evalv, ovr, {P}out{j}, {P}Z{j}, w5Z, "
             f"Fin.sum_univ_succ])\n"
             f"    {P}M{j} v5 (by decide) (by decide))")
    ch = old_chain(f"{P}M{j}", j)
    body = f"{ch}.trans {stage}" if ch else stage
    out.append(f'''/-- Copy {j} has the law of `κ`. -/
lemma {P}law{j} (κ : FinDist (Fin 5 → G)) : SameLaw ({P}L{k} κ) (lin {P}M{j}) κ (lin v5) :=
  {body}
''')

out.append(f'''/-- The copy inequality with {k} copies. -/
theorem copy{k} (κ : FinDist (Fin 5 → G)) :
    {stmt_lhs}
    ≤ {stmt_rhs} := by''')
out.extend(proof)
out.append("\nend FP\n")
open(out_path, "w").write("\n".join(out))
