import ArithmeticKakeya.Glue

/-!
# The initial values (Masumoto, MANUSCRIPT.md §1, initial values): `a = 5, d = 1`, all rows `(4, 1, 0, 0)`.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

lemma Q_zero (j : ℕ) : Q 0 j = j + 4 := rfl

theorem out_zero : Out 0 5 1 := by
  intro α ω _ μ W A D j m hg hc
  have h2 := hc.h_le_two (by rw [Q_zero]; omega)
  have hm := hc.m_nonneg (by rw [Q_zero]; omega)
  linarith

theorem obs_zero : Obs 0 5 1 := by
  intro K hK α ω _ _ μ W A D j m hg hc xA
  refine ⟨α, μ, id, D, if xA then 1 else 0, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro h; simp [h]
  intro κ hκ hκ0
  have hQ : j + 2 ≤ Q 0 j * K ^ 3 := by
    rw [Q_zero]; nlinarith [Nat.one_le_pow 3 K (by omega)]
  have h2 := hc.h_le_two hQ
  have hm := hc.m_nonneg (by omega)
  have hK' : K ≤ Q 0 j * K ^ 3 := by
    rw [Q_zero]
    calc K ≤ K ^ 3 := Nat.le_self_pow (by norm_num) K
      _ ≤ (j + 4) * K ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨J, hJ, hcJ⟩ := hc
  refine ⟨J, by omega, fun t ht htJ => ?_⟩
  set V : α → ℝ := fun y => D y + (κ : ℝ) * readX xA A D (id y) with hV
  have hT := μ.Ic_le_Hc (D ∘ id) V (W ∘ id)
  have e : Pt (newA xA (A ∘ id) (D ∘ id) (if xA then 1 else 0))
      (newD xA (A ∘ id) (D ∘ id) (if xA then 1 else 0)) t = Pt A D t := by
    funext y; cases xA <;> simp [Pt, newA, newD]
  rw [e]
  have h1 : μ.Hc (Pt A D t) (fun y => (W (id y), V y)) ≤ μ.Hc (Pt A D t) W :=
    μ.Hc_le_Hc (Pt A D t) W V
  have h3 := hcJ t (Qset_mono hK' ht) htJ
  have : μ.Hc (D ∘ id) (W ∘ id) = μ.Hc D W := rfl
  linarith

/-- The outer bound `H(Y) - m ≤ H(X)` from one nonzero admissible point. -/
lemma outer_le {αo ω : Type*} [DecidableEq ω] {μo : FinDist αo} {Wo : αo → ω} {X Y : αo → ℝ}
    {P j : ℕ} {m : ℝ} (hc : Cap μo Wo X Y P j m) (hP : j + 2 ≤ P) :
    μo.Hc Y Wo - m ≤ μo.Hc X Wo := by
  obtain ⟨J, hJ, hcJ⟩ := hc
  obtain ⟨T, hT, hTJ, hk⟩ := exists_admissible (insert 0 J) P 1
    (by have := Finset.card_insert_le (0 : ℚ) J; omega)
  obtain ⟨t, htT⟩ := Finset.card_pos.1 (show 0 < T.card by omega)
  have htJ := Finset.disjoint_left.1 hTJ htT
  rw [Finset.mem_insert, not_or] at htJ
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast htJ.1
  have h1 := hcJ t (hT htT) htJ.2
  have h2 : μo.Hc Y Wo ≤ μo.Hc (fun x => (X x, Pt X Y t x)) Wo :=
    μo.Hc_le_of_det Wo (fun p => (p.1.2 - p.1.1) / (t : ℝ)) (fun x _ => by
      simp only [Pt]; field_simp; ring)
  linarith [μo.Hc_pair_le X (Pt X Y t) Wo]

theorem row0_zero : Row0 0 4 1 := by
  intro αo αi ω _ μo Wo X Y μi Wi A D j m mu lam ξ hgo hco hgi hci hlam hlaw
  have h1 := outer_le hco (by rw [Q_zero]; omega)
  have h2 := hci.h_le_two (by rw [Q_zero]; omega)
  have e : μo.Hc X Wo = μi.Hc (fun x => lam * D x + ξ (Wi x)) Wi :=
    Hc_of_sameLaw (hlaw.comp Prod.swap)
  have h3 : μi.Hc (fun x => lam * D x + ξ (Wi x)) Wi ≤ μi.Hc D Wi :=
    μi.Hc_le_of_det Wi (fun p => lam * p.1 + ξ p.2) (fun _ _ => rfl)
  linarith

theorem row1_zero : Row1 0 4 1 := by
  intro αo αi ω _ μo Wo X Y μi Wi A D j m mu hgo hco hgi hci hlaw
  have h1 := outer_le hco (by rw [Q_zero]; omega)
  have h2 := hci.h_le_two (by rw [Q_zero]; omega)
  have e : μo.Hc X Wo = μi.Hc A Wi := Hc_of_sameLaw (hlaw.comp Prod.swap)
  obtain ⟨φ, hφ⟩ := hgi
  have h3 : μi.Hc A Wi ≤ μi.Hc D Wi := μi.Hc_le_of_det Wi φ hφ
  linarith

theorem row2_zero : Row2 0 4 1 0 := by
  intro αo αi ω _ μo Wo X Y μi Wi A A' D j m mu mu' hgo hco hgi hci hgi' hci' hlaw
  have h1 := outer_le hco (by rw [Q_zero]; omega)
  have h2 := hci.h_le_two (by rw [Q_zero]; omega)
  have e : μo.Hc X Wo = μi.Hc A' Wi := Hc_of_sameLaw (hlaw.comp Prod.swap)
  obtain ⟨φ, hφ⟩ := hgi'
  have h3 : μi.Hc A' Wi ≤ μi.Hc D Wi := μi.Hc_le_of_det Wi φ hφ
  linarith

end AK
