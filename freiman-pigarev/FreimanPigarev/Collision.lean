import FreimanPigarev.Coords

/-!
# Section 3: one collision and a final common neighbour, set-up

The sample space is `Fin 5 → G` with coordinates `c = 0`, `d = 1`, `z = 2`, `a = 3`, `b = 4`;
the sixth entry is the linear form `e = c + d - b`.

* `colCD`: the edge law `(c, d)`.
* `colZ`: `z` is a copy of `c` given `d`.
* `colBE`: `b` is a copy of `c` given `(z, c + d)`; then `(b, e)` is a copy of `(c, d)` given
  `(z, c + d)`, because `e = c + d - b`.
* `colT`: `a` is drawn from the law of `d` given `(c, z)`, conditionally independent of
  everything else given `(c, z)`.

This file proves the six edges (S1), the stage rows (conditional independence and copy laws),
the exchange `(c, d) ↔ (b, e)` in the law of `(Q, z)`, and the bounds by `log |A|` and
`log |A + A|`, all for named linear forms. The estimates themselves are in `CollisionIneq.lean`.
-/

open Finset Function
open scoped Pointwise

noncomputable section

set_option linter.unusedSectionVars false

namespace FP

open FinDist

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-! ### Named forms of sections 3 and 4 -/

/-- Number of named forms in sections 3 and 4. -/
abbrev NC : ℕ := 18

/-- The named forms, as integer vectors in `(c, d, z, a, b)`. -/
def vC : Fin NC → Fin 5 → ℤ := ![
  ![1, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0],
  ![0, 0, 1, 0, 0],
  ![0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 1],
  ![1, 1, 0, 0, -1],
  ![-1, 0, 0, 0, 1],
  ![0, -1, 0, 0, 1],
  ![-1, 0, 0, 1, 1],
  ![-1, 0, 1, 0, 1],
  ![0, -1, 1, 0, 1],
  ![1, 0, 0, 1, 0],
  ![1, 1, 0, 0, 0],
  ![0, 0, 0, 1, 1],
  ![0, 1, 0, 1, 0],
  ![0, 0, 1, 0, 1],
  ![0, 1, 1, 0, 0],
  ![1, 0, 1, 0, 0]]

/-- `c` -/ abbrev kc : Fin NC := 0
/-- `d` -/ abbrev kd : Fin NC := 1
/-- `z` -/ abbrev kz : Fin NC := 2
/-- `a` -/ abbrev ka : Fin NC := 3
/-- `b` -/ abbrev kb : Fin NC := 4
/-- `e = c + d - b` -/ abbrev ke : Fin NC := 5
/-- `p = b - c` -/ abbrev kp : Fin NC := 6
/-- `r = b - d` -/ abbrev kr : Fin NC := 7
/-- `P = a + p` -/ abbrev kP : Fin NC := 8
/-- `R = z + p` -/ abbrev kR : Fin NC := 9
/-- `J = z + r` -/ abbrev kJ : Fin NC := 10
/-- `B = c + a` -/ abbrev kB : Fin NC := 11
/-- `c + d` -/ abbrev ks : Fin NC := 12
/-- `a + b` -/ abbrev kab : Fin NC := 13
/-- `a + d` -/ abbrev kad : Fin NC := 14
/-- `z + b` -/ abbrev kzb : Fin NC := 15
/-- `z + d` -/ abbrev kzd : Fin NC := 16
/-- `z + c` -/ abbrev kzc : Fin NC := 17

@[simp] lemma vC_kc : vC kc = ![1, 0, 0, 0, 0] := rfl
@[simp] lemma vC_kd : vC kd = ![0, 1, 0, 0, 0] := rfl
@[simp] lemma vC_kz : vC kz = ![0, 0, 1, 0, 0] := rfl
@[simp] lemma vC_ka : vC ka = ![0, 0, 0, 1, 0] := rfl
@[simp] lemma vC_kb : vC kb = ![0, 0, 0, 0, 1] := rfl
@[simp] lemma vC_ke : vC ke = ![1, 1, 0, 0, -1] := rfl
@[simp] lemma vC_kp : vC kp = ![-1, 0, 0, 0, 1] := rfl
@[simp] lemma vC_kr : vC kr = ![0, -1, 0, 0, 1] := rfl
@[simp] lemma vC_kP : vC kP = ![-1, 0, 0, 1, 1] := rfl
@[simp] lemma vC_kR : vC kR = ![-1, 0, 1, 0, 1] := rfl
@[simp] lemma vC_kJ : vC kJ = ![0, -1, 1, 0, 1] := rfl
@[simp] lemma vC_kB : vC kB = ![1, 0, 0, 1, 0] := rfl
@[simp] lemma vC_ks : vC ks = ![1, 1, 0, 0, 0] := rfl
@[simp] lemma vC_kab : vC kab = ![0, 0, 0, 1, 1] := rfl
@[simp] lemma vC_kad : vC kad = ![0, 1, 0, 1, 0] := rfl
@[simp] lemma vC_kzb : vC kzb = ![0, 0, 1, 0, 1] := rfl
@[simp] lemma vC_kzd : vC kzd = ![0, 1, 1, 0, 0] := rfl
@[simp] lemma vC_kzc : vC kzc = ![1, 0, 1, 0, 0] := rfl

lemma val_kc (ω : Fin 5 → G) : val vC kc ω = ω 0 := by
  simp [val, evalv5]
lemma val_kd (ω : Fin 5 → G) : val vC kd ω = ω 1 := by
  simp [val, evalv5]
lemma val_kz (ω : Fin 5 → G) : val vC kz ω = ω 2 := by
  simp [val, evalv5]
lemma val_ka (ω : Fin 5 → G) : val vC ka ω = ω 3 := by
  simp [val, evalv5]
lemma val_kb (ω : Fin 5 → G) : val vC kb ω = ω 4 := by
  simp [val, evalv5]
lemma val_ke (ω : Fin 5 → G) : val vC ke ω = ω 0 + ω 1 - ω 4 := by
  simp [val, evalv5]
  abel
lemma val_kB (ω : Fin 5 → G) : val vC kB ω = ω 0 + ω 3 := by
  simp [val, evalv5]
lemma val_ks (ω : Fin 5 → G) : val vC ks ω = ω 0 + ω 1 := by
  simp [val, evalv5]
lemma val_kab (ω : Fin 5 → G) : val vC kab ω = ω 3 + ω 4 := by
  simp [val, evalv5]
lemma val_kad (ω : Fin 5 → G) : val vC kad ω = ω 1 + ω 3 := by
  simp [val, evalv5]
lemma val_kzb (ω : Fin 5 → G) : val vC kzb ω = ω 2 + ω 4 := by
  simp [val, evalv5]
lemma val_kzd (ω : Fin 5 → G) : val vC kzd ω = ω 1 + ω 2 := by
  simp [val, evalv5]
lemma val_kzc (ω : Fin 5 → G) : val vC kzc ω = ω 0 + ω 2 := by
  simp [val, evalv5]

/-! ### The construction -/

/-- The edge law placed in the coordinates `c, d`. -/
def embCD (e : G × G) : Fin 5 → G := ![e.1, e.2, 0, 0, 0]

/-- Key of the first copy: `d`. -/
def keyZ : Fin 1 → Fin 5 → ℤ := ![![0, 1, 0, 0, 0]]
/-- Key of the second copy: `(z, c + d)`. -/
def keyB : Fin 2 → Fin 5 → ℤ := ![![0, 0, 1, 0, 0], ![1, 1, 0, 0, 0]]
/-- Key of the last draw: `(c, z)`. -/
def keyA : Fin 2 → Fin 5 → ℤ := ![![1, 0, 0, 0, 0], ![0, 0, 1, 0, 0]]

variable (μ0 : FinDist (G × G))

/-- `(c, d)` has the edge law. -/
def colCD : FinDist (Fin 5 → G) := μ0.map embCD

/-- `z` is a copy of `c` given `d`. -/
def colZ : FinDist (Fin 5 → G) :=
  extM (colCD μ0) (colCD μ0) (lin keyZ) (lin keyZ) (fun _ => rfl) (fun ω _ => ω 0) {2}

/-- `b` is a copy of `c` given `(z, c + d)`. -/
def colBE : FinDist (Fin 5 → G) :=
  extM (colZ μ0) (colZ μ0) (lin keyB) (lin keyB) (fun _ => rfl) (fun ω _ => ω 0) {4}

/-- `a` has the law of `d` given `(c, z)`, conditionally independent of the rest. -/
def colT : FinDist (Fin 5 → G) :=
  extM (colBE μ0) (colBE μ0) (lin keyA) (lin keyA) (fun _ => rfl) (fun ω _ => ω 1) {3}

/-! ### The six edges (S1) -/

/-- The edges `(c,d), (z,d), (c,a), (z,a), (b,e), (z,e)` of (S1). -/
def Edges6 (E : Finset (G × G)) (ω : Fin 5 → G) : Prop :=
  (ω 0, ω 1) ∈ E ∧ (ω 2, ω 1) ∈ E ∧ (ω 0, ω 3) ∈ E ∧ (ω 2, ω 3) ∈ E ∧
    (ω 4, ω 0 + ω 1 - ω 4) ∈ E ∧ (ω 2, ω 0 + ω 1 - ω 4) ∈ E

variable {μ0} {E : Finset (G × G)}

lemma colCD_supp (hE : ∀ e ∈ μ0.s, e ∈ E) {ω : Fin 5 → G} (hω : ω ∈ (colCD μ0).s) :
    (ω 0, ω 1) ∈ E ∧ ω 3 = 0 := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hω
  exact ⟨by simpa [embCD] using hE e he, by simp [embCD]⟩

lemma colZ_supp (hE : ∀ e ∈ μ0.s, e ∈ E) {ω : Fin 5 → G} (hω : ω ∈ (colZ μ0).s) :
    (ω 0, ω 1) ∈ E ∧ (ω 2, ω 1) ∈ E ∧ ω 3 = 0 := by
  obtain ⟨x, hx, y, hy, hk, rfl⟩ := extM_mem hω
  have k0 := congrFun hk 0
  simp [lin, evalv5, keyZ] at k0
  have h1 := colCD_supp hE hx
  have h2 := colCD_supp hE hy
  simp only [ovr, Finset.mem_singleton]
  simp only [ite_true, show ¬ (0 : Fin 5) = 2 by decide, show ¬ (1 : Fin 5) = 2 by decide,
    show ¬ (3 : Fin 5) = 2 by decide, ite_false]
  refine ⟨h1.1, ?_, h1.2⟩
  rw [k0]
  exact h2.1

lemma colBE_supp (hE : ∀ e ∈ μ0.s, e ∈ E) {ω : Fin 5 → G} (hω : ω ∈ (colBE μ0).s) :
    (ω 0, ω 1) ∈ E ∧ (ω 2, ω 1) ∈ E ∧ (ω 4, ω 0 + ω 1 - ω 4) ∈ E ∧
      (ω 2, ω 0 + ω 1 - ω 4) ∈ E ∧ ω 3 = 0 := by
  obtain ⟨x, hx, y, hy, hk, rfl⟩ := extM_mem hω
  have k0 := congrFun hk 0
  have k1 := congrFun hk 1
  simp [lin, evalv5, keyB] at k0 k1
  have h1 := colZ_supp hE hx
  have h2 := colZ_supp hE hy
  have he : x 0 + x 1 - y 0 = y 1 := by
    rw [k1]
    abel
  simp only [ovr, Finset.mem_singleton]
  simp only [ite_true, show ¬ (0 : Fin 5) = 4 by decide, show ¬ (1 : Fin 5) = 4 by decide,
    show ¬ (2 : Fin 5) = 4 by decide, show ¬ (3 : Fin 5) = 4 by decide, ite_false]
  refine ⟨h1.1, h1.2.1, ?_, ?_, h1.2.2⟩
  · rw [he]
    exact h2.1
  · rw [he, k0]
    exact h2.2.1

lemma colT_supp (hE : ∀ e ∈ μ0.s, e ∈ E) {ω : Fin 5 → G} (hω : ω ∈ (colT μ0).s) :
    Edges6 E ω := by
  obtain ⟨x, hx, y, hy, hk, rfl⟩ := extM_mem hω
  have k0 := congrFun hk 0
  have k1 := congrFun hk 1
  simp [lin, evalv5, keyA] at k0 k1
  have h1 := colBE_supp hE hx
  have h2 := colBE_supp hE hy
  unfold Edges6
  simp only [ovr, Finset.mem_singleton]
  simp only [ite_true, show ¬ (0 : Fin 5) = 3 by decide, show ¬ (1 : Fin 5) = 3 by decide,
    show ¬ (2 : Fin 5) = 3 by decide, show ¬ (4 : Fin 5) = 3 by decide, ite_false]
  refine ⟨h1.1, h1.2.1, ?_, ?_, h1.2.2.1, h1.2.2.2.1⟩
  · rw [k0]
    exact h2.1
  · rw [k1]
    exact h2.2.1

theorem eCD (hE : ∀ e ∈ μ0.s, e ∈ E) : EdgeIn vC E (colT μ0) kc kd := fun ω hω => by
  rw [val_kc, val_kd]
  exact (colT_supp hE hω).1
theorem eZD (hE : ∀ e ∈ μ0.s, e ∈ E) : EdgeIn vC E (colT μ0) kz kd := fun ω hω => by
  rw [val_kz, val_kd]
  exact (colT_supp hE hω).2.1
theorem eCA (hE : ∀ e ∈ μ0.s, e ∈ E) : EdgeIn vC E (colT μ0) kc ka := fun ω hω => by
  rw [val_kc, val_ka]
  exact (colT_supp hE hω).2.2.1
theorem eZA (hE : ∀ e ∈ μ0.s, e ∈ E) : EdgeIn vC E (colT μ0) kz ka := fun ω hω => by
  rw [val_kz, val_ka]
  exact (colT_supp hE hω).2.2.2.1
theorem eBE (hE : ∀ e ∈ μ0.s, e ∈ E) : EdgeIn vC E (colT μ0) kb ke := fun ω hω => by
  rw [val_kb, val_ke]
  exact (colT_supp hE hω).2.2.2.2.1
theorem eZE (hE : ∀ e ∈ μ0.s, e ∈ E) : EdgeIn vC E (colT μ0) kz ke := fun ω hω => by
  rw [val_kz, val_ke]
  exact (colT_supp hE hω).2.2.2.2.2

/-! ### Bounds by the sizes of `A` and `A + A` -/

variable {A : Finset G}

theorem colT_memA (hE : ∀ e ∈ μ0.s, e ∈ E) (hEA : E ⊆ A ×ˢ A) {ω : Fin 5 → G}
    (hω : ω ∈ (colT μ0).s) :
    ω 0 ∈ A ∧ ω 1 ∈ A ∧ ω 2 ∈ A ∧ ω 3 ∈ A ∧ ω 4 ∈ A ∧ ω 0 + ω 1 - ω 4 ∈ A := by
  have h := colT_supp hE hω
  have m : ∀ {x y : G}, (x, y) ∈ E → x ∈ A ∧ y ∈ A := fun hxy => Finset.mem_product.1 (hEA hxy)
  exact ⟨(m h.1).1, (m h.1).2, (m h.2.1).1, (m h.2.2.1).2, (m h.2.2.2.2.1).1,
    (m h.2.2.2.2.1).2⟩

theorem colT_logA (hE : ∀ e ∈ μ0.s, e ∈ E) (hEA : E ⊆ A ×ˢ A) :
    Hs vC (colT μ0) {kc} ≤ Real.log A.card ∧ Hs vC (colT μ0) {kd} ≤ Real.log A.card ∧
    Hs vC (colT μ0) {kz} ≤ Real.log A.card ∧ Hs vC (colT μ0) {ka} ≤ Real.log A.card ∧
    Hs vC (colT μ0) {kb} ≤ Real.log A.card ∧ Hs vC (colT μ0) {ke} ≤ Real.log A.card := by
  refine ⟨Hs_le_log _ kc A fun ω hω => ?_, Hs_le_log _ kd A fun ω hω => ?_,
    Hs_le_log _ kz A fun ω hω => ?_, Hs_le_log _ ka A fun ω hω => ?_,
    Hs_le_log _ kb A fun ω hω => ?_, Hs_le_log _ ke A fun ω hω => ?_⟩
  · rw [val_kc]
    exact (colT_memA hE hEA hω).1
  · rw [val_kd]
    exact (colT_memA hE hEA hω).2.1
  · rw [val_kz]
    exact (colT_memA hE hEA hω).2.2.1
  · rw [val_ka]
    exact (colT_memA hE hEA hω).2.2.2.1
  · rw [val_kb]
    exact (colT_memA hE hEA hω).2.2.2.2.1
  · rw [val_ke]
    exact (colT_memA hE hEA hω).2.2.2.2.2

theorem colT_logS (hE : ∀ e ∈ μ0.s, e ∈ E) (hEA : E ⊆ A ×ˢ A) :
    Hs vC (colT μ0) {ks} ≤ Real.log (A + A).card ∧ Hs vC (colT μ0) {kab} ≤ Real.log (A + A).card ∧
    Hs vC (colT μ0) {kad} ≤ Real.log (A + A).card ∧ Hs vC (colT μ0) {kzb} ≤ Real.log (A + A).card ∧
    Hs vC (colT μ0) {kzd} ≤ Real.log (A + A).card ∧ Hs vC (colT μ0) {kzc} ≤ Real.log (A + A).card ∧
    Hs vC (colT μ0) {kB} ≤ Real.log (A + A).card := by
  refine ⟨Hs_le_log _ ks (A + A) fun ω hω => ?_, Hs_le_log _ kab (A + A) fun ω hω => ?_,
    Hs_le_log _ kad (A + A) fun ω hω => ?_, Hs_le_log _ kzb (A + A) fun ω hω => ?_,
    Hs_le_log _ kzd (A + A) fun ω hω => ?_, Hs_le_log _ kzc (A + A) fun ω hω => ?_,
    Hs_le_log _ kB (A + A) fun ω hω => ?_⟩ <;> have h := colT_memA hE hEA hω
  · rw [val_ks]
    exact Finset.add_mem_add h.1 h.2.1
  · rw [val_kab]
    exact Finset.add_mem_add h.2.2.2.1 h.2.2.2.2.1
  · rw [val_kad]
    exact Finset.add_mem_add h.2.1 h.2.2.2.1
  · rw [val_kzb]
    exact Finset.add_mem_add h.2.2.1 h.2.2.2.2.1
  · rw [val_kzd]
    exact Finset.add_mem_add h.2.1 h.2.2.1
  · rw [val_kzc]
    exact Finset.add_mem_add h.1 h.2.2.1
  · rw [val_kB]
    exact Finset.add_mem_add h.1 h.2.2.2.1

/-! ### The stage rows, for named forms -/

variable (μ0)

theorem colCD_H : Hs vC (colCD μ0) {kc, kd} = μ0.H id := by
  rw [Hs_eq_H_lin ![kc, kd] {kc, kd} (by decide), colCD, map_H]
  apply μ0.H_eq_of_det (fun t => (t 0, t 1)) (fun e => ![e.1, e.2])
  · intro e _
    simp [lin, evalv5, embCD]
  · intro e _
    funext i
    fin_cases i <;> simp [lin, evalv5, embCD]

theorem colZ_ci : Hs vC (colZ μ0) {kc, kd} + Hs vC (colZ μ0) {kd, kz} - Hs vC (colZ μ0) {kd}
    - Hs vC (colZ μ0) {kc, kd, kz} = 0 :=
  extM_ci_lin (colCD μ0) keyZ (fun ω _ => ω 0) {2} (by decide) {kc} {kz} {kd} {kc, kd} {kd, kz}
    {kc, kd, kz} ![kd] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- The copy law of `z`: `(z, d)` has the law of `(c, d)`. -/
theorem colZ_law : SameLaw (colZ μ0) (lin (Matrix.vecCons ![0, 0, 1, 0, 0] keyZ)) (colCD μ0)
    (lin (Matrix.vecCons ![1, 0, 0, 0, 0] keyZ)) :=
  sameLaw_copy (colCD μ0) keyZ (fun ω _ => ω 0) {2} (by decide) ![0, 0, 1, 0, 0]
    ![1, 0, 0, 0, 0] (by decide) (fun y => by simp [evalv5, ovr])

theorem colZ_copy : Hs vC (colZ μ0) {kd, kz} = Hs vC (colCD μ0) {kc, kd} :=
  Hs_eq_of_sameLaw ![kz, kd] ![kc, kd] {kd, kz} {kc, kd}
    (sameLaw_lin (colZ_law μ0) ![![1, 0], ![0, 1]] (by decide) (by decide)) (by decide) (by decide)

theorem colZ_copy1 : Hs vC (colZ μ0) {kz} = Hs vC (colCD μ0) {kc} :=
  Hs_eq_of_sameLaw ![kz] ![kc] {kz} {kc}
    (sameLaw_lin (colZ_law μ0) ![![1, 0]] (by decide) (by decide)) (by decide) (by decide)

theorem colBE_ci : Hs vC (colBE μ0) {kc, kz, ks} + Hs vC (colBE μ0) {kz, kb, ks}
    - Hs vC (colBE μ0) {kz, ks} - Hs vC (colBE μ0) {kc, kz, kb, ks} = 0 :=
  extM_ci_lin (colZ μ0) keyB (fun ω _ => ω 0) {4} (by decide) {kc} {kb} {kz, ks} {kc, kz, ks}
    {kz, kb, ks} {kc, kz, kb, ks} ![kz, ks] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- The copy law of `b`: `(b, z, c + d)` has the law of `(c, z, c + d)`. -/
theorem colBE_law : SameLaw (colBE μ0) (lin (Matrix.vecCons ![0, 0, 0, 0, 1] keyB)) (colZ μ0)
    (lin (Matrix.vecCons ![1, 0, 0, 0, 0] keyB)) :=
  sameLaw_copy (colZ μ0) keyB (fun ω _ => ω 0) {4} (by decide) ![0, 0, 0, 0, 1]
    ![1, 0, 0, 0, 0] (by decide) (fun y => by simp [evalv5, ovr])

theorem colBE_copy : Hs vC (colBE μ0) {kz, kb, ks} = Hs vC (colZ μ0) {kc, kz, ks} :=
  Hs_eq_of_sameLaw ![kb, kz, ks] ![kc, kz, ks] {kz, kb, ks} {kc, kz, ks}
    (sameLaw_lin (colBE_law μ0) ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] (by decide) (by decide))
    (by decide) (by decide)

/-- `(z, e)` has the law of `(z, d)`. -/
theorem colBE_copyE2 : Hs vC (colBE μ0) {kz, ke} = Hs vC (colZ μ0) {kd, kz} :=
  Hs_eq_of_sameLaw ![ke, kz] ![kd, kz] {kz, ke} {kd, kz}
    (sameLaw_lin (colBE_law μ0) ![![-1, 0, 1], ![0, 1, 0]] (by decide) (by decide))
    (by decide) (by decide)

theorem colBE_copyE : Hs vC (colBE μ0) {ke} = Hs vC (colZ μ0) {kd} :=
  Hs_eq_of_sameLaw ![ke] ![kd] {ke} {kd}
    (sameLaw_lin (colBE_law μ0) ![![-1, 0, 1]] (by decide) (by decide)) (by decide) (by decide)

theorem colT_ci : Hs vC (colT μ0) {kc, kd, kz, kb} + Hs vC (colT μ0) {kc, kz, ka}
    - Hs vC (colT μ0) {kc, kz} - Hs vC (colT μ0) {kc, kd, kz, ka, kb} = 0 :=
  extM_ci_lin (colBE μ0) keyA (fun ω _ => ω 1) {3} (by decide) {kd, kb} {ka} {kc, kz}
    {kc, kd, kz, kb} {kc, kz, ka} {kc, kd, kz, ka, kb} ![kc, kz] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The law of the last draw: `(a, c, z)` has the law of `(d, c, z)`. -/
theorem colT_law : SameLaw (colT μ0) (lin (Matrix.vecCons ![0, 0, 0, 1, 0] keyA)) (colBE μ0)
    (lin (Matrix.vecCons ![0, 1, 0, 0, 0] keyA)) :=
  sameLaw_copy (colBE μ0) keyA (fun ω _ => ω 1) {3} (by decide) ![0, 0, 0, 1, 0]
    ![0, 1, 0, 0, 0] (by decide) (fun y => by simp [evalv5, ovr])

theorem colT_copy : Hs vC (colT μ0) {kc, kz, ka} = Hs vC (colBE μ0) {kc, kd, kz} :=
  Hs_eq_of_sameLaw ![ka, kc, kz] ![kd, kc, kz] {kc, kz, ka} {kc, kd, kz}
    (sameLaw_lin (colT_law μ0) ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] (by decide) (by decide))
    (by decide) (by decide)

theorem colT_copy2 : Hs vC (colT μ0) {kc, ka} = Hs vC (colBE μ0) {kc, kd} :=
  Hs_eq_of_sameLaw ![ka, kc] ![kd, kc] {kc, ka} {kc, kd}
    (sameLaw_lin (colT_law μ0) ![![1, 0, 0], ![0, 1, 0]] (by decide) (by decide))
    (by decide) (by decide)

theorem colT_copy1 : Hs vC (colT μ0) {ka} = Hs vC (colBE μ0) {kd} :=
  Hs_eq_of_sameLaw ![ka] ![kd] {ka} {kd}
    (sameLaw_lin (colT_law μ0) ![![1, 0, 0]] (by decide) (by decide)) (by decide) (by decide)

/-! ### The exchange `(c, d) ↔ (b, e)` in the law of `(Q, z)` -/

/-- The exchange map `(c, d, z, a, b) ↦ (b, e, z, a, c)`. -/
def ΘX : Fin 5 → Fin 5 → ℤ :=
  ![![0, 0, 0, 0, 1], ![1, 1, 0, 0, -1], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![1, 0, 0, 0, 0]]

variable {μ0} in
lemma colZ_a (hE : ∀ e ∈ μ0.s, e ∈ E) {ω : Fin 5 → G} (hω : ω ∈ (colZ μ0).s) : ω 3 = 0 :=
  (colZ_supp hE hω).2.2

theorem colBE_inv (hE : ∀ e ∈ μ0.s, e ∈ E) : Inv (colBE μ0) (lin ΘX) := by
  apply extM_self_inv
  intro x hx x' hx' hk
  have k0 := congrFun hk 0
  have k1 := congrFun hk 1
  simp [lin, evalv5, keyB] at k0 k1
  have he : x 0 + x 1 - x' 0 = x' 1 := by
    rw [k1]
    abel
  have a1 := colZ_a hE hx
  have a2 := colZ_a hE hx'
  funext i
  fin_cases i <;> simp [lin, evalv5, ΘX, ovr]
  · rw [← he]
    abel
  · exact k0
  · rw [a1, a2]

theorem colBE_X (hE : ∀ e ∈ μ0.s, e ∈ E) :
    Hs vC (colBE μ0) {kc, kz, ke} = Hs vC (colBE μ0) {kd, kz, kb} :=
  Hs_inv_lin ΘX (colBE_inv μ0 hE) ![kc, kz, ke] ![kb, kz, kd] _ _ (by decide) (by decide)
    (by decide)

/-! ### Transport to the final stage -/

theorem T_of_BE (S : Finset (Fin NC)) (hS : ∀ n ∈ S, vC n 3 = 0) :
    Hs vC (colT μ0) S = Hs vC (colBE μ0) S :=
  Hs_old (μ := colBE μ0) S (fun n hn i hi => by rw [Finset.mem_singleton.1 hi]; exact hS n hn)

theorem BE_of_Z (S : Finset (Fin NC)) (hS : ∀ n ∈ S, vC n 4 = 0) :
    Hs vC (colBE μ0) S = Hs vC (colZ μ0) S :=
  Hs_old (μ := colZ μ0) S (fun n hn i hi => by rw [Finset.mem_singleton.1 hi]; exact hS n hn)

theorem Z_of_CD (S : Finset (Fin NC)) (hS : ∀ n ∈ S, vC n 2 = 0) :
    Hs vC (colZ μ0) S = Hs vC (colCD μ0) S :=
  Hs_old (μ := colCD μ0) S (fun n hn i hi => by rw [Finset.mem_singleton.1 hi]; exact hS n hn)

/-- `H(c, d)` on the final law. -/
theorem F_CD : Hs vC (colT μ0) {kc, kd} = μ0.H id := by
  rw [T_of_BE μ0 _ (by decide), BE_of_Z μ0 _ (by decide), Z_of_CD μ0 _ (by decide), colCD_H]

theorem F_Zci : Hs vC (colT μ0) {kc, kd} + Hs vC (colT μ0) {kd, kz} - Hs vC (colT μ0) {kd}
    - Hs vC (colT μ0) {kc, kd, kz} = 0 := by
  rw [T_of_BE μ0 {kc, kd} (by decide), T_of_BE μ0 {kd, kz} (by decide),
    T_of_BE μ0 {kd} (by decide), T_of_BE μ0 {kc, kd, kz} (by decide),
    BE_of_Z μ0 {kc, kd} (by decide), BE_of_Z μ0 {kd, kz} (by decide),
    BE_of_Z μ0 {kd} (by decide), BE_of_Z μ0 {kc, kd, kz} (by decide)]
  exact colZ_ci μ0

theorem F_Zcopy : Hs vC (colT μ0) {kd, kz} = Hs vC (colT μ0) {kc, kd} := by
  rw [T_of_BE μ0 {kd, kz} (by decide), T_of_BE μ0 {kc, kd} (by decide),
    BE_of_Z μ0 {kd, kz} (by decide), BE_of_Z μ0 {kc, kd} (by decide), colZ_copy,
    Z_of_CD μ0 {kc, kd} (by decide)]

theorem F_Zc : Hs vC (colT μ0) {kz} = Hs vC (colT μ0) {kc} := by
  rw [T_of_BE μ0 {kz} (by decide), T_of_BE μ0 {kc} (by decide),
    BE_of_Z μ0 {kz} (by decide), BE_of_Z μ0 {kc} (by decide), colZ_copy1,
    Z_of_CD μ0 {kc} (by decide)]

theorem F_Bci : Hs vC (colT μ0) {kc, kz, ks} + Hs vC (colT μ0) {kz, kb, ks}
    - Hs vC (colT μ0) {kz, ks} - Hs vC (colT μ0) {kc, kz, kb, ks} = 0 := by
  rw [T_of_BE μ0 {kc, kz, ks} (by decide), T_of_BE μ0 {kz, kb, ks} (by decide),
    T_of_BE μ0 {kz, ks} (by decide), T_of_BE μ0 {kc, kz, kb, ks} (by decide)]
  exact colBE_ci μ0

theorem F_Bcopy : Hs vC (colT μ0) {kz, kb, ks} = Hs vC (colT μ0) {kc, kz, ks} := by
  rw [T_of_BE μ0 {kz, kb, ks} (by decide), T_of_BE μ0 {kc, kz, ks} (by decide), colBE_copy,
    BE_of_Z μ0 {kc, kz, ks} (by decide)]

theorem F_Ez : Hs vC (colT μ0) {kz, ke} = Hs vC (colT μ0) {kd, kz} := by
  rw [T_of_BE μ0 {kz, ke} (by decide), T_of_BE μ0 {kd, kz} (by decide), colBE_copyE2,
    BE_of_Z μ0 {kd, kz} (by decide)]

theorem F_E : Hs vC (colT μ0) {ke} = Hs vC (colT μ0) {kd} := by
  rw [T_of_BE μ0 {ke} (by decide), T_of_BE μ0 {kd} (by decide), colBE_copyE,
    BE_of_Z μ0 {kd} (by decide)]

theorem F_X (hE : ∀ e ∈ μ0.s, e ∈ E) :
    Hs vC (colT μ0) {kc, kz, ke} = Hs vC (colT μ0) {kd, kz, kb} := by
  rw [T_of_BE μ0 {kc, kz, ke} (by decide), T_of_BE μ0 {kd, kz, kb} (by decide)]
  exact colBE_X μ0 hE

theorem F_Acopy : Hs vC (colT μ0) {kc, kz, ka} = Hs vC (colT μ0) {kc, kd, kz} := by
  rw [colT_copy, T_of_BE μ0 {kc, kd, kz} (by decide)]

theorem F_Aca : Hs vC (colT μ0) {kc, ka} = Hs vC (colT μ0) {kc, kd} := by
  rw [colT_copy2, T_of_BE μ0 {kc, kd} (by decide)]

theorem F_Aa : Hs vC (colT μ0) {ka} = Hs vC (colT μ0) {kd} := by
  rw [colT_copy1, T_of_BE μ0 {kd} (by decide)]

end FP
