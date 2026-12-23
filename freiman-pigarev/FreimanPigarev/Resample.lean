import FreimanPigarev.SquareIneq
import FreimanPigarev.CollisionIneq

/-!
# Section 5: use only the information carried by the sum

Given `B = c + a`, the pair `(U, V)` is drawn from the conditional law of `(c, a)` given
`c + a = B`, independently of `p`. The sample space is `Fin 4 → G` with coordinates
`U = 0`, `V = 1`, `B = 2`, `Z = 3`:

* `rs1`: the image `(0, 0, c + a, p)` of the collision law `colT`;
* `rs2`: `(U, V)` written from a point of `colT` glued along `B = c + a`;
* `rsF`: the law of `(U, V, Z)` on `Fin 3 → G`, the input of the square (T1).

On `rs2`, `(U, V)` has the edge law of `(c, a)` and lies on the graph, `U + V = B`, `(B, Z)` has
the law of `(c + a, p)`, and `(U, V)` is conditionally independent of `Z` given `B`. So
`I(U, V; Z) = I(B; p) = η` and `H(U + V + Z) = H(a + b) ≤ log |A + A|`. With the estimates of
sections 3–4 this gives `912 H(c, d) ≤ 1215 log |A + A|` (`final912`).
-/

open Finset Function
open scoped Pointwise

noncomputable section

set_option linter.unusedSectionVars false

namespace FP

open FinDist

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-! ### Named forms and matrices -/

/-- The named forms of the resampled law, as integer vectors in `(U, V, B, Z)`. -/
def vR : Fin 6 → Fin 4 → ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, 0, 1], ![0, 0, 1, 1]]

/-- `U` -/ abbrev rU : Fin 6 := 0
/-- `V` -/ abbrev rV : Fin 6 := 1
/-- `B` -/ abbrev rB : Fin 6 := 2
/-- `Z` -/ abbrev rZ : Fin 6 := 3
/-- `U + V + Z` -/ abbrev rUVZ : Fin 6 := 4
/-- `B + Z` -/ abbrev rBZ : Fin 6 := 5

@[simp] lemma vR_rU : vR rU = ![1, 0, 0, 0] := rfl
@[simp] lemma vR_rV : vR rV = ![0, 1, 0, 0] := rfl
@[simp] lemma vR_rB : vR rB = ![0, 0, 1, 0] := rfl
@[simp] lemma vR_rUVZ : vR rUVZ = ![1, 1, 0, 1] := rfl

/-- The image `(0, 0, c + a, b - c)` of a point of the collision. -/
def ΦR : Fin 4 → Fin 5 → ℤ :=
  ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![1, 0, 0, 1, 0], ![-1, 0, 0, 0, 1]]
/-- Key of the gluing: `B`. -/
def keyR : Fin 1 → Fin 4 → ℤ := ![![0, 0, 1, 0]]
/-- The same key in the collision: `c + a`. -/
def keyR' : Fin 1 → Fin 5 → ℤ := ![![1, 0, 0, 1, 0]]
/-- New coordinates: `(U, V)`. -/
def ZR : Fin 2 → Fin 4 → ℤ := ![![1, 0, 0, 0], ![0, 1, 0, 0]]
/-- Their values in the collision: `(c, a)`. -/
def ZR' : Fin 2 → Fin 5 → ℤ := ![![1, 0, 0, 0, 0], ![0, 0, 0, 1, 0]]
/-- `(B, U, V)`. -/
def MR : Fin 3 → Fin 4 → ℤ := ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0]]
/-- `(c + a, c, a)` in the collision. -/
def MR' : Fin 3 → Fin 5 → ℤ := ![![1, 0, 0, 1, 0], ![1, 0, 0, 0, 0], ![0, 0, 0, 1, 0]]
/-- The input of the square: `(U, V, Z)`. -/
def Ψsq : Fin 3 → Fin 4 → ℤ := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

/-- Writes `(c, a)` of a point of the collision into `(U, V)`. -/
def outR (y : Fin 5 → G) : Fin 4 → G := ![y 0, y 3, 0, 0]

lemma lin_ΦR (ω : Fin 5 → G) : lin ΦR ω = ![0, 0, ω 0 + ω 3, ω 4 - ω 0] := by
  funext i
  fin_cases i <;> simp [lin, ΦR, evalv5]
  abel

lemma lin_keyR (x : Fin 4 → G) : lin keyR x = ![x 2] := by
  funext i
  fin_cases i
  simp [lin, keyR, evalv4]

lemma lin_keyR' (y : Fin 5 → G) : lin keyR' y = ![y 0 + y 3] := by
  funext i
  fin_cases i
  simp [lin, keyR', evalv5]

lemma ovr_outR (x : Fin 4 → G) (y : Fin 5 → G) :
    ovr {0, 1} x (outR y) = ![y 0, y 3, x 2, x 3] := by
  funext i
  fin_cases i <;> simp [ovr, outR]

lemma lin_Ψsq (ω : Fin 4 → G) : lin Ψsq ω = ![ω 0, ω 1, ω 3] := by
  funext i
  fin_cases i <;> simp [lin, Ψsq, evalv4]

/-! ### The construction -/

variable (μ0 : FinDist (G × G))

/-- The image `(0, 0, B, p)` of the collision. -/
def rs1 : FinDist (Fin 4 → G) := (colT μ0).map (lin ΦR)

/-- `B` has the law of `c + a`. -/
theorem hfgR : ∀ t, (rs1 μ0).mass (lin keyR) t = (colT μ0).mass (lin keyR') t :=
  (sameLaw_map (colT μ0) (lin ΦR) (lin keyR)).congr_right (fun y _ => by
    funext r
    show evalv (keyR' r) y = evalv (keyR r) (lin ΦR y)
    rw [evalv_lin]
    congr 1
    revert r
    decide)

/-- `(U, V)` drawn from the law of `(c, a)` given `c + a = B`, independently of `p`. -/
def rs2 : FinDist (Fin 4 → G) :=
  extM (rs1 μ0) (colT μ0) (lin keyR) (lin keyR') (hfgR μ0) outR {0, 1}

/-- The law of `(U, V, Z)`. -/
def rsF : FinDist (Fin 3 → G) := (rs2 μ0).map (lin Ψsq)

/-! ### The support -/

variable {μ0} {E : Finset (G × G)} {A : Finset G}

/-- On the support: `(U, V)` is an edge, `B = U + V`, and `B + Z = a + b` lies in `A + A`. -/
lemma rs2_supp (hE : ∀ e ∈ μ0.s, e ∈ E) (hEA : E ⊆ A ×ˢ A) {ω : Fin 4 → G}
    (hω : ω ∈ (rs2 μ0).s) : (ω 0, ω 1) ∈ E ∧ ω 2 = ω 0 + ω 1 ∧ ω 2 + ω 3 ∈ A + A := by
  obtain ⟨x, hx, y, hy, hk, rfl⟩ := extM_mem hω
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
  rw [lin_keyR, lin_keyR', lin_ΦR] at hk
  have k0 := congrFun hk 0
  simp at k0
  rw [ovr_outR, lin_ΦR]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hm := colT_memA hE hEA hw
  have e1 : w 0 + w 3 + (w 4 - w 0) = w 3 + w 4 := by abel
  refine ⟨(colT_supp hE hy).2.2.1, k0, ?_⟩
  rw [e1]
  exact Finset.add_mem_add hm.2.2.2.1 hm.2.2.2.2.1

lemma rsF_edge (hE : ∀ e ∈ μ0.s, e ∈ E) (hEA : E ⊆ A ×ˢ A) :
    ∀ x ∈ (rsF μ0).s, (x 0, x 1) ∈ E := by
  intro x hx
  obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hx
  rw [lin_Ψsq]
  simpa using (rs2_supp hE hEA hω).1

/-! ### Entropies of the resampled law -/

variable (μ0)

/-- `(B, U, V)` has the law of `(c + a, c, a)`. -/
theorem rs2_law : SameLaw (rs2 μ0) (lin MR) (colT μ0) (lin MR') :=
  sameLaw_ext (rs1 μ0) (colT μ0) keyR keyR' (hfgR μ0) outR {0, 1} (by decide) ZR ZR'
    (by decide) (by intro r y; fin_cases r <;> simp [ZR, ZR', evalv4, evalv5, ovr, outR])
    MR MR' (by decide) (by decide)

theorem rs2_UV : Hs vR (rs2 μ0) {rU, rV} = Hs vC (colT μ0) {kc, ka} :=
  Hs_eq_of_sameLaw ![rU, rV] ![kc, ka] {rU, rV} {kc, ka}
    (sameLaw_lin (rs2_law μ0) ![![0, 1, 0], ![0, 0, 1]] (by decide) (by decide))
    (by decide) (by decide)

theorem rs2_U : Hs vR (rs2 μ0) {rU} = Hs vC (colT μ0) {kc} :=
  Hs_eq_of_sameLaw ![rU] ![kc] {rU} {kc}
    (sameLaw_lin (rs2_law μ0) ![![0, 1, 0]] (by decide) (by decide)) (by decide) (by decide)

theorem rs2_V : Hs vR (rs2 μ0) {rV} = Hs vC (colT μ0) {ka} :=
  Hs_eq_of_sameLaw ![rV] ![ka] {rV} {ka}
    (sameLaw_lin (rs2_law μ0) ![![0, 0, 1]] (by decide) (by decide)) (by decide) (by decide)

/-- Named sets that read neither `U` nor `V` keep their law from the collision. -/
theorem rs2_old {q : ℕ} (σ : Fin q → Fin 6) (σ' : Fin q → Fin NC) (S : Finset (Fin 6))
    (S' : Finset (Fin NC)) (hS : S = Finset.univ.image σ) (hS' : S' = Finset.univ.image σ')
    (h01 : ∀ n ∈ S, ∀ i ∈ ({0, 1} : Finset (Fin 4)), vR n i = 0)
    (hσ : ∀ r, vC (σ' r) = ∑ i, vR (σ r) i • ΦR i) :
    Hs vR (rs2 μ0) S = Hs vC (colT μ0) S' := by
  rw [show Hs vR (rs2 μ0) S = Hs vR (rs1 μ0) S from Hs_old (μ := rs1 μ0) S h01]
  exact Hs_map_lin (colT μ0) ΦR σ σ' S S' hS hS' hσ

/-- `(U, V)` and `Z` are conditionally independent given `B`. -/
theorem rs2_ci : Hs vR (rs2 μ0) {rB, rZ} + Hs vR (rs2 μ0) {rU, rV, rB} - Hs vR (rs2 μ0) {rB}
    - Hs vR (rs2 μ0) {rU, rV, rB, rZ} = 0 :=
  extM_ci_lin2 (rs1 μ0) (colT μ0) keyR keyR' (hfgR μ0) outR {0, 1} (by decide) {rZ} {rU, rV}
    {rB} {rB, rZ} {rU, rV, rB} {rU, rV, rB, rZ} ![rB] (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

variable {μ0}

/-- `B` is a function of `(U, V)` on the support. -/
lemma rs2_detB (hE : ∀ e ∈ μ0.s, e ∈ E) (hEA : E ⊆ A ×ˢ A) (a : Finset (Fin 6)) (hU : rU ∈ a)
    (hV : rV ∈ a) : DetV vR (rs2 μ0) a (vR rB) :=
  ⟨fun t => t rU + t rV, fun ω hω => by
    have h2 := (rs2_supp hE hEA hω).2.1
    simp only [tup, val, hU, hV, ite_true]
    simp [evalv4, h2]⟩

theorem rs2_UVB (hE : ∀ e ∈ μ0.s, e ∈ E) (hEA : E ⊆ A ×ˢ A) :
    Hs vR (rs2 μ0) {rU, rV, rB} = Hs vR (rs2 μ0) {rU, rV} := by
  apply Hs_eq_of_detV
  · intro n hn
    exact detV_mem (by revert n; decide)
  · intro n hn
    by_cases h : n = rB
    · rw [h]
      exact rs2_detB hE hEA _ (by decide) (by decide)
    · exact detV_mem (by revert n; decide)

theorem rs2_UVBZ (hE : ∀ e ∈ μ0.s, e ∈ E) (hEA : E ⊆ A ×ˢ A) :
    Hs vR (rs2 μ0) {rU, rV, rB, rZ} = Hs vR (rs2 μ0) {rU, rV, rZ} := by
  apply Hs_eq_of_detV
  · intro n hn
    exact detV_mem (by revert n; decide)
  · intro n hn
    by_cases h : n = rB
    · rw [h]
      exact rs2_detB hE hEA _ (by decide) (by decide)
    · exact detV_mem (by revert n; decide)

/-- `H(U + V + Z) = H(B + Z) ≤ log |A + A|`. -/
theorem rs2_sum (hE : ∀ e ∈ μ0.s, e ∈ E) (hEA : E ⊆ A ×ˢ A) :
    Hs vR (rs2 μ0) {rUVZ} ≤ Real.log (A + A).card := by
  apply Hs_le_log _ rUVZ (A + A)
  intro ω hω
  have h := rs2_supp hE hEA hω
  have e1 : val vR rUVZ ω = ω 2 + ω 3 := by
    rw [h.2.1]
    simp [val, evalv4]
  rw [e1]
  exact h.2.2

/-! ### The last step -/

set_option maxHeartbeats 0 in
/-- Section 5: with `H0 = H(c, d)`, `N = log |A|` and `Sl = log |A + A|`, the square (T1) on the
resampled law and the estimates of sections 3–4 give `912 H0 ≤ 1215 Sl` once `N + H0 ≤ 2 Sl`. -/
theorem final912 (hE : ∀ e ∈ μ0.s, e ∈ E) (hdec : Decodes E) (hEA : E ⊆ A ×ˢ A)
    (hθ : Real.log A.card + μ0.H id ≤ 2 * Real.log (A + A).card) :
    912 * μ0.H id ≤ 1215 * Real.log (A + A).card := by
  have hT := square (rsF μ0) hdec (rsF_edge hE hEA)
  have m1 : Hs vT (rsF μ0) {tU, tV} = Hs vR (rs2 μ0) {rU, rV} :=
    Hs_map_lin (rs2 μ0) Ψsq ![tU, tV] ![rU, rV] _ _ (by decide) (by decide) (by decide)
  have m2 : Hs vT (rsF μ0) {tU} = Hs vR (rs2 μ0) {rU} :=
    Hs_map_lin (rs2 μ0) Ψsq ![tU] ![rU] _ _ (by decide) (by decide) (by decide)
  have m3 : Hs vT (rsF μ0) {tV} = Hs vR (rs2 μ0) {rV} :=
    Hs_map_lin (rs2 μ0) Ψsq ![tV] ![rV] _ _ (by decide) (by decide) (by decide)
  have m4 : Hs vT (rsF μ0) {tZ} = Hs vR (rs2 μ0) {rZ} :=
    Hs_map_lin (rs2 μ0) Ψsq ![tZ] ![rZ] _ _ (by decide) (by decide) (by decide)
  have m5 : Hs vT (rsF μ0) {tS} = Hs vR (rs2 μ0) {rUVZ} :=
    Hs_map_lin (rs2 μ0) Ψsq ![tS] ![rUVZ] _ _ (by decide) (by decide) (by decide)
  have m6 : Hs vT (rsF μ0) {tU, tV, tZ} = Hs vR (rs2 μ0) {rU, rV, rZ} :=
    Hs_map_lin (rs2 μ0) Ψsq ![tU, tV, tZ] ![rU, rV, rZ] _ _ (by decide) (by decide) (by decide)
  have n1 := rs2_UV μ0
  have n2 := rs2_U μ0
  have n3 := rs2_V μ0
  have n4 : Hs vR (rs2 μ0) {rZ} = Hs vC (colT μ0) {kp} :=
    rs2_old μ0 ![rZ] ![kp] _ _ (by decide) (by decide) (by decide) (by decide)
  have n5 : Hs vR (rs2 μ0) {rB} = Hs vC (colT μ0) {kB} :=
    rs2_old μ0 ![rB] ![kB] _ _ (by decide) (by decide) (by decide) (by decide)
  have n6 : Hs vR (rs2 μ0) {rB, rZ} = Hs vC (colT μ0) {kp, kB} :=
    rs2_old μ0 ![rB, rZ] ![kB, kp] _ _ (by decide) (by decide) (by decide) (by decide)
  have n7 := rs2_ci μ0
  have n8 := rs2_UVB hE hEA
  have n9 := rs2_UVBZ hE hEA
  have n10 := rs2_sum hE hEA
  obtain ⟨_, _, s6a, s6b, c3, c4⟩ := collision hE hdec hEA
  linarith

end FP
