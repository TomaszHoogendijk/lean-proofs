import FreimanPigarevReverse.RTools

/-!
# The two moves of the reverse direction

`μ0` is the law of a selected edge `(X, Y)` (one ordered representative of each sum). The
sample space is `Fin 6 → G` with coordinates `X = 0`, `Y = 1`, `C = 2`, `C' = 3`, `E = 4`,
`E' = 5`.

* The move at `X` (`mvX2`): `C` is a copy of `X` given `Y`; then `C'` is a copy of `C` given
  `(Y, L)` with `L = C + Y - X`. The moved endpoint is `X' = X - C + C'`.
* The move at `Y` (`mvY2`), the transposed construction: `E` is a copy of `Y` given `X`; then
  `E'` is a copy of `E` given `(X, E + X - Y)`. The moved endpoint is `Y' = Y - E + E'`.
* `L6`: the two moves glued along `(X, Y)`, so they are conditionally independent given the
  edge.

This file proves the edges on the support, the symmetries of each move (the exchange of the
two draws and the swap inside both draws), the conditional independence rows, and the
transport of named sets between the stages, all for an arbitrary list of named forms.
-/

open Finset Function
open scoped Pointwise

noncomputable section

set_option linter.unusedSectionVars false

namespace FP

open FinDist

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-! ### The construction -/

/-- The edge law placed in the coordinates `X, Y`. -/
def emb6 (e : G × G) : Fin 6 → G := ![e.1, e.2, 0, 0, 0, 0]

/-- Key `Y`. -/
def kmY : Fin 1 → Fin 6 → ℤ := ![![0, 1, 0, 0, 0, 0]]
/-- Key `(Y, C + Y - X)`. -/
def kmL : Fin 2 → Fin 6 → ℤ := ![![0, 1, 0, 0, 0, 0], ![-1, 1, 1, 0, 0, 0]]
/-- Key `X`. -/
def kmX : Fin 1 → Fin 6 → ℤ := ![![1, 0, 0, 0, 0, 0]]
/-- Key `(X, E + X - Y)`. -/
def kmLY : Fin 2 → Fin 6 → ℤ := ![![1, 0, 0, 0, 0, 0], ![1, -1, 0, 0, 1, 0]]
/-- Key `(X, Y)`. -/
def kmXY : Fin 2 → Fin 6 → ℤ := ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0]]

variable (μ0 : FinDist (G × G))

/-- `(X, Y)` has the edge law. -/
def mv0 : FinDist (Fin 6 → G) := μ0.map emb6

/-- `C` is a copy of `X` given `Y`. -/
def mvX1 : FinDist (Fin 6 → G) :=
  extM (mv0 μ0) (mv0 μ0) (lin kmY) (lin kmY) (fun _ => rfl) (fun ω _ => ω 0) {2}

/-- `C'` is a copy of `C` given `(Y, C + Y - X)`. -/
def mvX2 : FinDist (Fin 6 → G) :=
  extM (mvX1 μ0) (mvX1 μ0) (lin kmL) (lin kmL) (fun _ => rfl) (fun ω _ => ω 2) {3}

/-- `E` is a copy of `Y` given `X`. -/
def mvY1 : FinDist (Fin 6 → G) :=
  extM (mv0 μ0) (mv0 μ0) (lin kmX) (lin kmX) (fun _ => rfl) (fun ω _ => ω 1) {4}

/-- `E'` is a copy of `E` given `(X, E + X - Y)`. -/
def mvY2 : FinDist (Fin 6 → G) :=
  extM (mvY1 μ0) (mvY1 μ0) (lin kmLY) (lin kmLY) (fun _ => rfl) (fun ω _ => ω 4) {5}

lemma mvX2_XY : SameLaw (mvX2 μ0) (lin kmXY) (mv0 μ0) (lin kmXY) :=
  (extM_sameLaw_old (lin kmXY) (lin_ovr_out kmXY {3} (by decide))).trans
    (extM_sameLaw_old (lin kmXY) (lin_ovr_out kmXY {2} (by decide)))

lemma mvY2_XY : SameLaw (mvY2 μ0) (lin kmXY) (mv0 μ0) (lin kmXY) :=
  (extM_sameLaw_old (lin kmXY) (lin_ovr_out kmXY {5} (by decide))).trans
    (extM_sameLaw_old (lin kmXY) (lin_ovr_out kmXY {4} (by decide)))

lemma hfg6 : ∀ c, (mvX2 μ0).mass (lin kmXY) c = (mvY2 μ0).mass (lin kmXY) c :=
  fun c => ((mvX2_XY μ0).trans (mvY2_XY μ0).symm) c

/-- The two moves, conditionally independent given the edge `(X, Y)`. -/
def L6 : FinDist (Fin 6 → G) :=
  extM (mvX2 μ0) (mvY2 μ0) (lin kmXY) (lin kmXY) (hfg6 μ0) (fun y => y) {4, 5}

/-! ### Supports -/

variable {μ0} {E : Finset (G × G)}

lemma mv0_supp (hE : ∀ e ∈ μ0.s, e ∈ E) {ω : Fin 6 → G} (hω : ω ∈ (mv0 μ0).s) :
    (ω 0, ω 1) ∈ E ∧ ω 2 = 0 ∧ ω 3 = 0 ∧ ω 4 = 0 ∧ ω 5 = 0 := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hω
  refine ⟨by simpa [emb6] using hE e he, ?_, ?_, ?_, ?_⟩ <;> simp [emb6]

lemma mv0_zero {ω : Fin 6 → G} (hω : ω ∈ (mv0 μ0).s) :
    ω 2 = 0 ∧ ω 3 = 0 ∧ ω 4 = 0 ∧ ω 5 = 0 := by
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hω
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [emb6]

lemma mvX1_zero {ω : Fin 6 → G} (hω : ω ∈ (mvX1 μ0).s) :
    ω 3 = 0 ∧ ω 4 = 0 ∧ ω 5 = 0 := by
  obtain ⟨x, hx, y, _, _, rfl⟩ := extM_mem hω
  have h := mv0_zero hx
  simp [ovr, h.2.1, h.2.2.1, h.2.2.2]

lemma mvX2_zero {ω : Fin 6 → G} (hω : ω ∈ (mvX2 μ0).s) : ω 4 = 0 ∧ ω 5 = 0 := by
  obtain ⟨x, hx, y, _, _, rfl⟩ := extM_mem hω
  have h := mvX1_zero hx
  simp [ovr, h.2.1, h.2.2]

lemma mvY1_zero {ω : Fin 6 → G} (hω : ω ∈ (mvY1 μ0).s) :
    ω 2 = 0 ∧ ω 3 = 0 ∧ ω 5 = 0 := by
  obtain ⟨x, hx, y, _, _, rfl⟩ := extM_mem hω
  have h := mv0_zero hx
  simp [ovr, h.1, h.2.1, h.2.2.2]

lemma mvY2_zero {ω : Fin 6 → G} (hω : ω ∈ (mvY2 μ0).s) : ω 2 = 0 ∧ ω 3 = 0 := by
  obtain ⟨x, hx, y, _, _, rfl⟩ := extM_mem hω
  have h := mvY1_zero hx
  simp [ovr, h.1, h.2.1]

lemma mvX1_supp (hE : ∀ e ∈ μ0.s, e ∈ E) {ω : Fin 6 → G} (hω : ω ∈ (mvX1 μ0).s) :
    (ω 0, ω 1) ∈ E ∧ (ω 2, ω 1) ∈ E := by
  obtain ⟨x, hx, y, hy, hk, rfl⟩ := extM_mem hω
  have k0 := congrFun hk 0
  simp [lin, evalv6, kmY] at k0
  have h1 := mv0_supp hE hx
  have h2 := mv0_supp hE hy
  simp only [ovr, Finset.mem_singleton]
  simp only [ite_true, show ¬ (0 : Fin 6) = 2 by decide, show ¬ (1 : Fin 6) = 2 by decide,
    ite_false]
  refine ⟨h1.1, ?_⟩
  rw [k0]
  exact h2.1

lemma mvX2_supp (hE : ∀ e ∈ μ0.s, e ∈ E) {ω : Fin 6 → G} (hω : ω ∈ (mvX2 μ0).s) :
    (ω 0, ω 1) ∈ E ∧ (ω 2, ω 1) ∈ E ∧ (ω 3, ω 1) ∈ E ∧ (ω 0 - ω 2 + ω 3, ω 1) ∈ E := by
  obtain ⟨x, hx, y, hy, hk, rfl⟩ := extM_mem hω
  have k0 : x 1 = y 1 := by simpa [lin, evalv6, kmL] using congrFun hk 0
  have k1 : -x 0 + x 1 + x 2 = -y 0 + y 1 + y 2 := by
    simpa [lin, evalv6, kmL] using congrFun hk 1
  have h1 := mvX1_supp hE hx
  have h2 := mvX1_supp hE hy
  have hX : x 0 - x 2 + y 2 = y 0 := by
    have e : x 0 - x 2 + y 2 - y 0 = (-y 0 + y 1 + y 2 - (-x 0 + x 1 + x 2)) + (x 1 - y 1) := by
      abel
    rw [k1, k0, sub_self, sub_self, add_zero] at e
    exact sub_eq_zero.mp e
  simp only [ovr, Finset.mem_singleton]
  simp only [ite_true, show ¬ (0 : Fin 6) = 3 by decide, show ¬ (1 : Fin 6) = 3 by decide,
    show ¬ (2 : Fin 6) = 3 by decide, ite_false]
  refine ⟨h1.1, h1.2, ?_, ?_⟩
  · rw [k0]
    exact h2.2
  · rw [hX, k0]
    exact h2.1

lemma mvY1_supp (hE : ∀ e ∈ μ0.s, e ∈ E) {ω : Fin 6 → G} (hω : ω ∈ (mvY1 μ0).s) :
    (ω 0, ω 1) ∈ E ∧ (ω 0, ω 4) ∈ E := by
  obtain ⟨x, hx, y, hy, hk, rfl⟩ := extM_mem hω
  have k0 := congrFun hk 0
  simp [lin, evalv6, kmX] at k0
  have h1 := mv0_supp hE hx
  have h2 := mv0_supp hE hy
  simp only [ovr, Finset.mem_singleton]
  simp only [ite_true, show ¬ (0 : Fin 6) = 4 by decide, show ¬ (1 : Fin 6) = 4 by decide,
    ite_false]
  refine ⟨h1.1, ?_⟩
  rw [k0]
  exact h2.1

lemma mvY2_supp (hE : ∀ e ∈ μ0.s, e ∈ E) {ω : Fin 6 → G} (hω : ω ∈ (mvY2 μ0).s) :
    (ω 0, ω 1) ∈ E ∧ (ω 0, ω 4) ∈ E ∧ (ω 0, ω 5) ∈ E ∧ (ω 0, ω 1 - ω 4 + ω 5) ∈ E := by
  obtain ⟨x, hx, y, hy, hk, rfl⟩ := extM_mem hω
  have k0 : x 0 = y 0 := by simpa [lin, evalv6, kmLY] using congrFun hk 0
  have k1 : x 0 + -x 1 + x 4 = y 0 + -y 1 + y 4 := by
    simpa [lin, evalv6, kmLY] using congrFun hk 1
  have h1 := mvY1_supp hE hx
  have h2 := mvY1_supp hE hy
  have hY : x 1 - x 4 + y 4 = y 1 := by
    have e : x 1 - x 4 + y 4 - y 1 = (y 0 + -y 1 + y 4 - (x 0 + -x 1 + x 4)) + (x 0 - y 0) := by
      abel
    rw [k1, k0, sub_self, sub_self, add_zero] at e
    exact sub_eq_zero.mp e
  simp only [ovr, Finset.mem_singleton]
  simp only [ite_true, show ¬ (0 : Fin 6) = 5 by decide, show ¬ (1 : Fin 6) = 5 by decide,
    show ¬ (4 : Fin 6) = 5 by decide, ite_false]
  refine ⟨h1.1, h1.2, ?_, ?_⟩
  · rw [k0]
    exact h2.2
  · rw [hY, k0]
    exact h2.1

/-- The seven edges on the support of `L6`. -/
lemma L6_supp (hE : ∀ e ∈ μ0.s, e ∈ E) {ω : Fin 6 → G} (hω : ω ∈ (L6 μ0).s) :
    (ω 0, ω 1) ∈ E ∧ (ω 2, ω 1) ∈ E ∧ (ω 3, ω 1) ∈ E ∧ (ω 0 - ω 2 + ω 3, ω 1) ∈ E ∧
      (ω 0, ω 4) ∈ E ∧ (ω 0, ω 5) ∈ E ∧ (ω 0, ω 1 - ω 4 + ω 5) ∈ E := by
  obtain ⟨x, hx, y, hy, hk, rfl⟩ := extM_mem hω
  have k0 := congrFun hk 0
  have k1 := congrFun hk 1
  simp [lin, evalv6, kmXY] at k0 k1
  have h1 := mvX2_supp hE hx
  have h2 := mvY2_supp hE hy
  simp only [ovr, Finset.mem_insert, Finset.mem_singleton]
  simp only [show ¬ ((0 : Fin 6) = 4 ∨ (0 : Fin 6) = 5) by decide,
    show ¬ ((1 : Fin 6) = 4 ∨ (1 : Fin 6) = 5) by decide,
    show ¬ ((2 : Fin 6) = 4 ∨ (2 : Fin 6) = 5) by decide,
    show ¬ ((3 : Fin 6) = 4 ∨ (3 : Fin 6) = 5) by decide, ite_false]
  refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, ?_, ?_, ?_⟩
  · rw [k0]
    exact h2.2.1
  · rw [k0]
    exact h2.2.2.1
  · rw [k0, k1]
    exact h2.2.2.2

/-! ### Symmetries of the two moves -/

variable (μ0)

/-- The swap `X ↔ C`. -/
def ΘX1 : Fin 6 → Fin 6 → ℤ :=
  ![![0, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]

/-- The exchange of the two draws `(X, C) ↔ (X', C')`. -/
def ΘXa : Fin 6 → Fin 6 → ℤ :=
  ![![1, 0, -1, 1, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]

/-- The swap inside both draws: `X ↔ C`, `X' ↔ C'`. -/
def ΘXb : Fin 6 → Fin 6 → ℤ :=
  ![![0, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![1, 0, -1, 1, 0, 0],
    ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]

/-- The swap `Y ↔ E`. -/
def ΘY1 : Fin 6 → Fin 6 → ℤ :=
  ![![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0],
    ![0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1]]

/-- The exchange of the two draws `(Y, E) ↔ (Y', E')`. -/
def ΘYa : Fin 6 → Fin 6 → ℤ :=
  ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, -1, 1], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0]]

/-- The swap inside both draws: `Y ↔ E`, `Y' ↔ E'`. -/
def ΘYb : Fin 6 → Fin 6 → ℤ :=
  ![![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0],
    ![0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, -1, 1]]

/-- The key map `(k, l) ↦ (k, 2k - l)`. -/
def Φk (v : Fin 2 → G) : Fin 2 → G := ![v 0, v 0 + v 0 - v 1]

lemma Φk_inj : Injective (Φk (G := G)) := by
  intro v w h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [Φk] at h0 h1
  funext i
  fin_cases i
  · exact h0
  · simp only [Fin.mk_one, Fin.isValue]
    rw [h0] at h1
    have := congrArg (fun t => w 0 + w 0 - t) h1
    simpa using this

theorem mvX1_inv : Inv (mvX1 μ0) (lin ΘX1) := by
  apply extM_self_inv
  intro x hx x' hx' hk
  have k0 := congrFun hk 0
  simp [lin, evalv6, kmY] at k0
  have a := mv0_zero hx
  have b := mv0_zero hx'
  funext i
  fin_cases i <;> simp [lin, evalv6, ΘX1, ovr, a.2.1, a.2.2.1, a.2.2.2, b.2.1, b.2.2.1, b.2.2.2]
  exact k0

theorem mvX2_invA : Inv (mvX2 μ0) (lin ΘXa) := by
  apply extM_self_inv
  intro x hx x' hx' hk
  have k0 : x 1 = x' 1 := by simpa [lin, evalv6, kmL] using congrFun hk 0
  have k1 : -x 0 + x 1 + x 2 = -x' 0 + x' 1 + x' 2 := by
    simpa [lin, evalv6, kmL] using congrFun hk 1
  have a := mvX1_zero hx
  have b := mvX1_zero hx'
  have hX : x 0 - x 2 + x' 2 = x' 0 := by
    have e : x 0 - x 2 + x' 2 - x' 0 =
        (-x' 0 + x' 1 + x' 2 - (-x 0 + x 1 + x 2)) + (x 1 - x' 1) := by abel
    rw [k1, k0, sub_self, sub_self, add_zero] at e
    exact sub_eq_zero.mp e
  funext i
  fin_cases i <;> simp [lin, evalv6, ΘXa, ovr, a.2.1, a.2.2, b.2.1, b.2.2]
  · rw [← hX]
    abel
  · exact k0

theorem mvX2_invB : Inv (mvX2 μ0) (lin ΘXb) := by
  apply extM_self_perm' (mvX1_inv μ0) Φk Φk_inj
  · intro x
    funext r
    fin_cases r <;> simp [lin, evalv6, kmL, ΘX1, Φk]
    abel
  · intro x hx x' hx' hk
    have k0 : x 1 = x' 1 := by simpa [lin, evalv6, kmL] using congrFun hk 0
    have k1 : -x 0 + x 1 + x 2 = -x' 0 + x' 1 + x' 2 := by
      simpa [lin, evalv6, kmL] using congrFun hk 1
    have hX : x 0 - x 2 + x' 2 = x' 0 := by
      have e : x 0 - x 2 + x' 2 - x' 0 =
          (-x' 0 + x' 1 + x' 2 - (-x 0 + x 1 + x 2)) + (x 1 - x' 1) := by abel
      rw [k1, k0, sub_self, sub_self, add_zero] at e
      exact sub_eq_zero.mp e
    funext i
    fin_cases i <;> simp [lin, evalv6, ΘXb, ΘX1, ovr]
    rw [← hX]
    abel

theorem mvY1_inv : Inv (mvY1 μ0) (lin ΘY1) := by
  apply extM_self_inv
  intro x hx x' hx' hk
  have k0 := congrFun hk 0
  simp [lin, evalv6, kmX] at k0
  have a := mv0_zero hx
  have b := mv0_zero hx'
  funext i
  fin_cases i <;> simp [lin, evalv6, ΘY1, ovr, a.1, a.2.1, a.2.2.2, b.1, b.2.1, b.2.2.2]
  exact k0

theorem mvY2_invA : Inv (mvY2 μ0) (lin ΘYa) := by
  apply extM_self_inv
  intro x hx x' hx' hk
  have k0 : x 0 = x' 0 := by simpa [lin, evalv6, kmLY] using congrFun hk 0
  have k1 : x 0 + -x 1 + x 4 = x' 0 + -x' 1 + x' 4 := by
    simpa [lin, evalv6, kmLY] using congrFun hk 1
  have a := mvY1_zero hx
  have b := mvY1_zero hx'
  have hY : x 1 - x 4 + x' 4 = x' 1 := by
    have e : x 1 - x 4 + x' 4 - x' 1 =
        (x' 0 + -x' 1 + x' 4 - (x 0 + -x 1 + x 4)) + (x 0 - x' 0) := by abel
    rw [k1, k0, sub_self, sub_self, add_zero] at e
    exact sub_eq_zero.mp e
  funext i
  fin_cases i <;> simp [lin, evalv6, ΘYa, ovr, a.1, a.2.1, b.1, b.2.1]
  · exact k0
  · rw [← hY]
    abel

theorem mvY2_invB : Inv (mvY2 μ0) (lin ΘYb) := by
  apply extM_self_perm' (mvY1_inv μ0) Φk Φk_inj
  · intro x
    funext r
    fin_cases r <;> simp [lin, evalv6, kmLY, ΘY1, Φk]
    abel
  · intro x hx x' hx' hk
    have k0 : x 0 = x' 0 := by simpa [lin, evalv6, kmLY] using congrFun hk 0
    have k1 : x 0 + -x 1 + x 4 = x' 0 + -x' 1 + x' 4 := by
      simpa [lin, evalv6, kmLY] using congrFun hk 1
    have hY : x 1 - x 4 + x' 4 = x' 1 := by
      have e : x 1 - x 4 + x' 4 - x' 1 =
          (x' 0 + -x' 1 + x' 4 - (x 0 + -x 1 + x 4)) + (x 0 - x' 0) := by abel
      rw [k1, k0, sub_self, sub_self, add_zero] at e
      exact sub_eq_zero.mp e
    funext i
    fin_cases i <;> simp [lin, evalv6, ΘYb, ΘY1, ovr]
    rw [← hY]
    abel

end FP
