import FreimanPigarev.Coords

/-!
# Section 2: the translated square, set-up

Let `ν` be a law of `(U, V, Z)` on `Fin 3 → G` such that `(U, V)` lies on a graph with distinct
differences. The square lives on `Fin 5 → G` with coordinates `a = 0`, `b = 1`, `c = 2`, `d = 3`,
`e = 4`:

* `sq0`: `(a, c, d) = (U, Z, V)`, and `b = e = 0`;
* `sq1`: `b` becomes a copy of `a` given `(c, d)` (a duplication);
* `sq2`: `e` becomes a copy of `d` given `(a, b, c)` (a duplication).

This file proves, on `sq2`: the four cross edges `(a, d), (a, e), (b, d), (b, e)`, the two
symmetries inside the parts (`a ↔ b` and `d ↔ e`), the two copy rows, and the transport of the
named sets that read neither copy back to `ν`. The inequality (T1) itself is in `SquareIneq.lean`.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false

namespace FP

open FinDist

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-! ### Named forms -/

/-- The named forms of the law `ν` of `(U, V, Z)`. -/
def vT : Fin 4 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]]

/-- `U` -/ abbrev tU : Fin 4 := 0
/-- `V` -/ abbrev tV : Fin 4 := 1
/-- `Z` -/ abbrev tZ : Fin 4 := 2
/-- `U + V + Z` -/ abbrev tS : Fin 4 := 3

/-- Number of named forms of the square. -/
abbrev NQ : ℕ := 18

/-- The named forms of the square, as integer vectors in `(a, b, c, d, e)`. -/
def vQ : Fin NQ → Fin 5 → ℤ := ![
  ![1, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0],
  ![0, 0, 1, 0, 0],
  ![0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 1],
  ![1, 0, 1, 0, 0],
  ![0, 1, 1, 0, 0],
  ![0, 0, 1, 1, 0],
  ![0, 0, 1, 0, 1],
  ![1, 1, 0, 0, 0],
  ![0, 0, 0, 1, 1],
  ![1, 1, 1, 0, 0],
  ![1, 0, 1, 1, 0],
  ![0, 1, 1, 1, 0],
  ![1, 0, 1, 0, 1],
  ![0, 0, 1, 1, 1],
  ![1, 1, 1, 1, 0],
  ![1, 0, 1, 1, 1]]

/-- `a` -/ abbrev qa : Fin NQ := 0
/-- `b` -/ abbrev qb : Fin NQ := 1
/-- `c` -/ abbrev qc : Fin NQ := 2
/-- `d` -/ abbrev qd : Fin NQ := 3
/-- `e` -/ abbrev qe : Fin NQ := 4
/-- `a + c` -/ abbrev qac : Fin NQ := 5
/-- `b + c` -/ abbrev qbc : Fin NQ := 6
/-- `c + d` -/ abbrev qcd : Fin NQ := 7
/-- `c + e` -/ abbrev qce : Fin NQ := 8
/-- `a + b` -/ abbrev qab : Fin NQ := 9
/-- `d + e` -/ abbrev qde : Fin NQ := 10
/-- `a + b + c` -/ abbrev qabc : Fin NQ := 11
/-- `a + c + d` -/ abbrev qacd : Fin NQ := 12
/-- `b + c + d` -/ abbrev qbcd : Fin NQ := 13
/-- `a + c + e` -/ abbrev qace : Fin NQ := 14
/-- `c + d + e` -/ abbrev qcde : Fin NQ := 15
/-- `a + b + c + d` -/ abbrev qabcd : Fin NQ := 16
/-- `a + c + d + e` -/ abbrev qacde : Fin NQ := 17

@[simp] lemma vQ_qa : vQ qa = ![1, 0, 0, 0, 0] := rfl
@[simp] lemma vQ_qb : vQ qb = ![0, 1, 0, 0, 0] := rfl
@[simp] lemma vQ_qd : vQ qd = ![0, 0, 0, 1, 0] := rfl
@[simp] lemma vQ_qe : vQ qe = ![0, 0, 0, 0, 1] := rfl

lemma val_qa (ω : Fin 5 → G) : val vQ qa ω = ω 0 := by
  simp [val, evalv5]
lemma val_qb (ω : Fin 5 → G) : val vQ qb ω = ω 1 := by
  simp [val, evalv5]
lemma val_qd (ω : Fin 5 → G) : val vQ qd ω = ω 3 := by
  simp [val, evalv5]
lemma val_qe (ω : Fin 5 → G) : val vQ qe ω = ω 4 := by
  simp [val, evalv5]

/-- The unit forms `a, …, e` by coordinate. -/
def nmQ : Fin 5 → Fin NQ := Fin.castLE (by decide)

lemma nmQ_unit : ∀ c m, vQ (nmQ c) m = if m = c then 1 else 0 := by decide

/-! ### The construction -/

/-- `(a, b, c, d, e) = (U, 0, Z, V, 0)`. -/
def Φsq : Fin 5 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 0, 0]]

variable (ν : FinDist (Fin 3 → G))

/-- The law of `(U, Z, V)` placed in the coordinates `a, c, d`. -/
def sq0 : FinDist (Fin 5 → G) := ν.map (lin Φsq)

/-- `b` is a copy of `a` given `(c, d)`. -/
def sq1 : FinDist (Fin 5 → G) := dup (sq0 ν) 0 1

/-- `e` is a copy of `d` given `(a, b, c)`. -/
def sq2 : FinDist (Fin 5 → G) := dup (sq1 ν) 3 4

lemma sq1_inv01 : Inv (sq1 ν) (fun ω => ω ∘ Equiv.swap 0 1) := dup_swap _ (by decide)
lemma sq2_inv01 : Inv (sq2 ν) (fun ω => ω ∘ Equiv.swap 0 1) :=
  dup_perm _ (by decide) (by decide) (sq1_inv01 ν)
lemma sq2_inv34 : Inv (sq2 ν) (fun ω => ω ∘ Equiv.swap 3 4) := dup_swap _ (by decide)

variable {ν}

lemma sq0_mem {ω : Fin 5 → G} (hω : ω ∈ (sq0 ν).s) :
    ∃ x ∈ ν.s, ω 0 = x 0 ∧ ω 1 = 0 ∧ ω 2 = x 2 ∧ ω 3 = x 1 ∧ ω 4 = 0 := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hω
  exact ⟨x, hx, by simp [lin, evalv3, Φsq], by simp [lin, evalv3, Φsq],
    by simp [lin, evalv3, Φsq], by simp [lin, evalv3, Φsq], by simp [lin, evalv3, Φsq]⟩

lemma sq1_zero {ω : Fin 5 → G} (hω : ω ∈ (sq1 ν).s) : ω 4 = 0 :=
  dup_zero (μ := sq0 ν) (i := 0) (k := 1) (c := 4) (by decide)
    (fun x hx => by obtain ⟨y, _, _, _, _, _, h⟩ := sq0_mem hx; exact h) ω hω

variable {E : Finset (G × G)}

/-- The edge `(a, d)` on the final law. -/
lemma sq2_ad (hE : ∀ x ∈ ν.s, (x 0, x 1) ∈ E) {ω : Fin 5 → G} (hω : ω ∈ (sq2 ν).s) :
    (ω 0, ω 3) ∈ E := by
  obtain ⟨x1, hx1, h1⟩ := dup_keep (μ := sq1 ν) (i := 3) (k := 4) hω
  obtain ⟨x0, hx0, h0⟩ := dup_keep (μ := sq0 ν) (i := 0) (k := 1) hx1
  obtain ⟨x, hx, e0, _, _, e3, _⟩ := sq0_mem hx0
  rw [h1 0 (by decide), h1 3 (by decide), h0 0 (by decide), h0 3 (by decide), e0, e3]
  exact hE x hx

/-- The four cross edges `(a, d), (b, d), (a, e), (b, e)`. -/
lemma sq2_edges (hE : ∀ x ∈ ν.s, (x 0, x 1) ∈ E) {ω : Fin 5 → G} (hω : ω ∈ (sq2 ν).s) :
    (ω 0, ω 3) ∈ E ∧ (ω 1, ω 3) ∈ E ∧ (ω 0, ω 4) ∈ E ∧ (ω 1, ω 4) ∈ E := by
  have h01 := sq2_ad hE ((sq2_inv01 ν).mem hω)
  have h34 := sq2_ad hE ((sq2_inv34 ν).mem hω)
  have h0134 := sq2_ad hE ((sq2_inv34 ν).mem ((sq2_inv01 ν).mem hω))
  simp only [comp_apply] at h01 h34 h0134
  refine ⟨sq2_ad hE hω, ?_, ?_, ?_⟩
  · simpa [Equiv.swap_apply_def] using h01
  · simpa [Equiv.swap_apply_def] using h34
  · simpa [Equiv.swap_apply_def] using h0134

theorem eQad (hE : ∀ x ∈ ν.s, (x 0, x 1) ∈ E) : EdgeIn vQ E (sq2 ν) qa qd := fun ω hω => by
  rw [val_qa, val_qd]
  exact (sq2_edges hE hω).1
theorem eQbd (hE : ∀ x ∈ ν.s, (x 0, x 1) ∈ E) : EdgeIn vQ E (sq2 ν) qb qd := fun ω hω => by
  rw [val_qb, val_qd]
  exact (sq2_edges hE hω).2.1
theorem eQae (hE : ∀ x ∈ ν.s, (x 0, x 1) ∈ E) : EdgeIn vQ E (sq2 ν) qa qe := fun ω hω => by
  rw [val_qa, val_qe]
  exact (sq2_edges hE hω).2.2.1
theorem eQbe (hE : ∀ x ∈ ν.s, (x 0, x 1) ∈ E) : EdgeIn vQ E (sq2 ν) qb qe := fun ω hω => by
  rw [val_qb, val_qe]
  exact (sq2_edges hE hω).2.2.2

/-! ### Symmetries inside the two parts -/

variable (ν)

/-- The swap `a ↔ b` moves named sets. -/
theorem symQab {q : ℕ} (σ σ' : Fin q → Fin NQ) (S S' : Finset (Fin NQ))
    (hS : S = Finset.univ.image σ) (hS' : S' = Finset.univ.image σ')
    (hσ : ∀ r, vQ (σ' r) = ∑ i, vQ (σ r) i • Θsw 0 1 i) :
    Hs vQ (sq2 ν) S = Hs vQ (sq2 ν) S' :=
  Hs_inv_lin (Θsw 0 1) (inv_lin_swap _ 0 1 (fun _ _ => rfl) (sq2_inv01 ν)) σ σ' S S' hS hS' hσ

/-- The swap `d ↔ e` moves named sets. -/
theorem symQde {q : ℕ} (σ σ' : Fin q → Fin NQ) (S S' : Finset (Fin NQ))
    (hS : S = Finset.univ.image σ) (hS' : S' = Finset.univ.image σ')
    (hσ : ∀ r, vQ (σ' r) = ∑ i, vQ (σ r) i • Θsw 3 4 i) :
    Hs vQ (sq2 ν) S = Hs vQ (sq2 ν) S' :=
  Hs_inv_lin (Θsw 3 4) (inv_lin_swap _ 3 4 (fun _ _ => rfl) (sq2_inv34 ν)) σ σ' S S' hS hS' hσ

/-! ### The two copy rows -/

/-- At `sq1` the slot `e` is zero, so it can be added to any named set. -/
theorem sq1_e (S : Finset (Fin NQ)) : Hs vQ (sq1 ν) (insert qe S) = Hs vQ (sq1 ν) S := by
  apply Hs_eq_of_detV
  · intro n hn
    exact detV_mem (Finset.mem_insert_of_mem hn)
  · intro n hn
    rcases Finset.mem_insert.1 hn with rfl | hn
    · exact detV_const 0 (fun ω hω => (val_qe ω).trans (sq1_zero hω))
    · exact detV_mem hn

/-- Named sets that do not read `e` keep their entropy from `sq1` to `sq2`. -/
theorem sq2_of_sq1 (S : Finset (Fin NQ)) (hS : ∀ n ∈ S, vQ n 4 = 0) :
    Hs vQ (sq2 ν) S = Hs vQ (sq1 ν) S :=
  Hs_old (μ := sq1 ν) S (fun n hn i hi => by rw [Finset.mem_singleton.1 hi]; exact hS n hn)

/-- Named sets that do not read `b` keep their entropy from `sq0` to `sq1`. -/
theorem sq1_of_sq0 (S : Finset (Fin NQ)) (hS : ∀ n ∈ S, vQ n 1 = 0) :
    Hs vQ (sq1 ν) S = Hs vQ (sq0 ν) S :=
  Hs_old (μ := sq0 ν) S (fun n hn i hi => by rw [Finset.mem_singleton.1 hi]; exact hS n hn)

/-- The copy row of `b`: `b` and `a` are conditionally independent given `(c, d)`. -/
theorem sqCI1 : Hs vQ (sq2 ν) {qa, qc, qd} + Hs vQ (sq2 ν) {qb, qc, qd} - Hs vQ (sq2 ν) {qc, qd}
    - Hs vQ (sq2 ν) {qa, qb, qc, qd} = 0 := by
  have h := dup_ci (vec := vQ) (sq0 ν) (i := 0) (k := 1) (by decide) nmQ (Fin.castLE_injective _)
    nmQ_unit {qc, qd, qe} {qa, qc, qd, qe} {qb, qc, qd, qe} {qa, qb, qc, qd, qe} (by decide)
    (by decide) (by decide) (by decide)
  have e1 : Hs vQ (sq1 ν) {qa, qc, qd, qe} = Hs vQ (sq1 ν) {qa, qc, qd} :=
    (congrArg (Hs vQ (sq1 ν)) (by decide)).trans (sq1_e ν {qa, qc, qd})
  have e2 : Hs vQ (sq1 ν) {qb, qc, qd, qe} = Hs vQ (sq1 ν) {qb, qc, qd} :=
    (congrArg (Hs vQ (sq1 ν)) (by decide)).trans (sq1_e ν {qb, qc, qd})
  have e3 : Hs vQ (sq1 ν) {qc, qd, qe} = Hs vQ (sq1 ν) {qc, qd} :=
    (congrArg (Hs vQ (sq1 ν)) (by decide)).trans (sq1_e ν {qc, qd})
  have e4 : Hs vQ (sq1 ν) {qa, qb, qc, qd, qe} = Hs vQ (sq1 ν) {qa, qb, qc, qd} :=
    (congrArg (Hs vQ (sq1 ν)) (by decide)).trans (sq1_e ν {qa, qb, qc, qd})
  have h' : Hs vQ (sq1 ν) {qa, qc, qd, qe} + Hs vQ (sq1 ν) {qb, qc, qd, qe}
      - Hs vQ (sq1 ν) {qc, qd, qe} - Hs vQ (sq1 ν) {qa, qb, qc, qd, qe} = 0 := h
  rw [sq2_of_sq1 ν {qa, qc, qd} (by decide), sq2_of_sq1 ν {qb, qc, qd} (by decide),
    sq2_of_sq1 ν {qc, qd} (by decide), sq2_of_sq1 ν {qa, qb, qc, qd} (by decide)]
  linarith

/-- The copy row of `e`: `e` and `d` are conditionally independent given `(a, b, c)`. -/
theorem sqCI2 : Hs vQ (sq2 ν) {qa, qb, qc, qd} + Hs vQ (sq2 ν) {qa, qb, qc, qe}
    - Hs vQ (sq2 ν) {qa, qb, qc} - Hs vQ (sq2 ν) {qa, qb, qc, qd, qe} = 0 :=
  dup_ci (vec := vQ) (sq1 ν) (i := 3) (k := 4) (by decide) nmQ (Fin.castLE_injective _)
    nmQ_unit {qa, qb, qc} {qa, qb, qc, qd} {qa, qb, qc, qe} {qa, qb, qc, qd, qe} (by decide)
    (by decide) (by decide) (by decide)

/-! ### Back to the law of `(U, V, Z)` -/

/-- A named set of the square that reads neither copy has its entropy under `ν`. -/
theorem sqLink {q : ℕ} (σ : Fin q → Fin NQ) (σ' : Fin q → Fin 4) (S : Finset (Fin NQ))
    (S' : Finset (Fin 4)) (hS : S = Finset.univ.image σ) (hS' : S' = Finset.univ.image σ')
    (h1 : ∀ n ∈ S, vQ n 1 = 0) (h4 : ∀ n ∈ S, vQ n 4 = 0)
    (hσ : ∀ r, vT (σ' r) = ∑ i, vQ (σ r) i • Φsq i) :
    Hs vQ (sq2 ν) S = Hs vT ν S' := by
  rw [sq2_of_sq1 ν S h4, sq1_of_sq0 ν S h1]
  exact Hs_map_lin ν Φsq σ σ' S S' hS hS' hσ

end FP
