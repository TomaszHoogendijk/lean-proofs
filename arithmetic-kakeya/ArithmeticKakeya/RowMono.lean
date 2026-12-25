import ArithmeticKakeya.Retain
import ArithmeticKakeya.NBasic

/-!
# Weakening the three rows in normalized coordinates

Row 0 `(f, g)` says `(1+g)/f · u - (1/f) · w ≤ mu` with `w = m - (H(Y) - u) ≥ 0`; so the row may be
weakened by lowering `(1+g)/f` and raising `1/f` (and, for row 2, raising `r/f`). This is the
outward rounding of the certificate (Part IV §2).
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

section caps
variable {α ω : Type*} [DecidableEq ω] {μ : FinDist α} {W : α → ω} {A D : α → ℝ}

/-- One admissible nonzero reading and `A` determine `D`: `H(D | W) ≤ H(A | W) + m`. -/
lemma Cap.h_le_add {P j : ℕ} {m : ℝ} (h : Cap μ W A D P j m) (hP : j + 2 ≤ P) :
    μ.Hc D W ≤ μ.Hc A W + m := by
  obtain ⟨J, hJ, h⟩ := h
  obtain ⟨T, hT, hTJ, hk⟩ := exists_admissible J P 2 (by omega)
  obtain ⟨t1, ht1, t2, ht2, hne⟩ := Finset.one_lt_card.1 (show 1 < T.card by omega)
  have key : ∀ t ∈ T, t ≠ 0 → μ.Hc D W ≤ μ.Hc A W + m := by
    intro t htT ht0
    have ht0' : (t : ℝ) ≠ 0 := by exact_mod_cast ht0
    have e := h t (hT htT) (Finset.disjoint_left.1 hTJ htT)
    have hD : μ.Hc D W ≤ μ.Hc (fun x => (A x, Pt A D t x)) W :=
      μ.Hc_le_of_det W (fun p => (p.1.2 - p.1.1) / (t : ℝ)) (fun x _ => by
        simp only [Pt]; field_simp; ring)
    linarith [μ.Hc_pair_le A (Pt A D t) W]
  by_cases h1 : t1 = 0
  · exact key t2 ht2 (fun h2 => hne (h1.trans h2.symm))
  · exact key t1 ht1 h1

end caps

/-- `H(X | W_o) = H(D | W_i)` when `X` has the law of `λ D + ξ(W)`. -/
lemma Hc_readout {αo αi ω : Type} [DecidableEq ω] {μo : FinDist αo} {Wo : αo → ω} {X : αo → ℝ}
    {μi : FinDist αi} {Wi : αi → ω} {D : αi → ℝ} {lam : ℝ} {ξ : ω → ℝ} (hlam : lam ≠ 0)
    (hlaw : SameLaw μo (fun x => (Wo x, X x)) μi (fun x => (Wi x, lam * D x + ξ (Wi x)))) :
    μo.Hc X Wo = μi.Hc D Wi := by
  rw [Hc_of_sameLaw (hlaw.comp (fun p => (p.2, p.1)))]
  exact μi.Hc_congr_of_det Wi (fun p => lam * p.1 + ξ p.2) (fun p => (p.1 - ξ p.2) / lam)
    (fun _ _ => rfl) (fun _ _ => by field_simp; ring)

/-- The scalar core of the weakening. -/
lemma lc_core {f g f' g' u w mu : ℝ} (hf : 0 < f) (hf' : 0 < f') (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hl : (1 + g') / f' ≤ (1 + g) / f) (hc : 1 / f ≤ 1 / f') (h : (1 + g) * u - w ≤ f * mu) :
    (1 + g') * u - w ≤ f' * mu := by
  have k2 : (1 + g) / f * u - 1 / f * w ≤ mu := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_le_iff₀ hf]; linarith
  have k3 : (1 + g') / f' * u - 1 / f' * w ≤ mu := by
    nlinarith [mul_le_mul_of_nonneg_right hl hu, mul_le_mul_of_nonneg_right hc hw]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_le_iff₀ hf'] at k3
  linarith

lemma Row0.lc {n : ℕ} {f g f' g' : ℝ} (h : Row0 n f g) (hf : 0 < f) (hf' : 0 < f')
    (hl : (1 + g') / f' ≤ (1 + g) / f) (hc : 1 / f ≤ 1 / f') : Row0 n f' g' := by
  intro αo αi ω _ μo Wo X Y μi Wi A D j m mu lam ξ hgo hco hgi hci hlam hlaw
  have r := h μo Wo X Y μi Wi A D j m mu lam ξ hgo hco hgi hci hlam hlaw
  have hX := Hc_readout hlam hlaw
  have hY := hco.h_le_add (by have := Q_ge n j; omega)
  have hu := μi.Hc_nonneg D Wi
  have := lc_core (u := μi.Hc D Wi) (w := m - (μo.Hc Y Wo - μi.Hc D Wi)) (mu := mu) hf hf' hu
    (by linarith) hl hc (by linarith)
  linarith

lemma Row1.lc {n : ℕ} {f g f' g' : ℝ} (h : Row1 n f g) (hf : 0 < f) (hf' : 0 < f')
    (hl : (1 + g') / f' ≤ (1 + g) / f) (hc : 1 / f ≤ 1 / f') : Row1 n f' g' := by
  intro αo αi ω _ μo Wo X Y μi Wi A D j m mu hgo hco hgi hci hlaw
  have r := h μo Wo X Y μi Wi A D j m mu hgo hco hgi hci hlaw
  have hX : μo.Hc X Wo = μi.Hc A Wi := by
    rw [Hc_of_sameLaw (hlaw.comp (fun p => (p.2, p.1)))]
  obtain ⟨φ, hφ⟩ := hgi
  have hAD : μi.Hc A Wi ≤ μi.Hc D Wi := μi.Hc_le_of_det Wi φ hφ
  have hY := hco.h_le_add (by have := Q_ge n j; omega)
  have hu := μi.Hc_nonneg D Wi
  have := lc_core (u := μi.Hc D Wi) (w := m - (μo.Hc Y Wo - μi.Hc D Wi)) (mu := mu) hf hf' hu
    (by linarith) hl hc (by linarith)
  linarith

lemma Row2.lc {n : ℕ} {f g r f' g' r' : ℝ} (h : Row2 n f g r) (hf : 0 < f) (hf' : 0 < f')
    (hl : (1 + g') / f' ≤ (1 + g) / f) (hc : 1 / f ≤ 1 / f') (hr : r / f ≤ r' / f') :
    Row2 n f' g' r' := by
  intro αo αi ω _ μo Wo X Y μi Wi A A' D j m mu mu' hgo hco hgi hci hga hca hlaw
  have r0 := h μo Wo X Y μi Wi A A' D j m mu mu' hgo hco hgi hci hga hca hlaw
  have hX : μo.Hc X Wo = μi.Hc A' Wi := by
    rw [Hc_of_sameLaw (hlaw.comp (fun p => (p.2, p.1)))]
  obtain ⟨φ, hφ⟩ := hga
  have hAD : μi.Hc A' Wi ≤ μi.Hc D Wi := μi.Hc_le_of_det Wi φ hφ
  have hY := hco.h_le_add (by have := Q_ge n j; omega)
  have hu := μi.Hc_nonneg D Wi
  have hmu' : 0 ≤ mu' := hca.m_nonneg (by have := Q_ge n j; omega)
  -- absorb the `r mu'` term into `mu`
  have k := lc_core (u := μi.Hc D Wi) (w := m - (μo.Hc Y Wo - μi.Hc D Wi))
    (mu := mu + r / f * mu') hf hf' hu (by linarith) hl hc (by
      have : f * (mu + r / f * mu') = f * mu + r * mu' := by field_simp
      rw [this]; linarith)
  have e : f' * (mu + r / f * mu') ≤ f' * mu + r' * mu' := by
    have h1 : r / f * mu' ≤ r' / f' * mu' := mul_le_mul_of_nonneg_right hr hmu'
    have h2 : f' * (r' / f' * mu') = r' * mu' := by field_simp
    nlinarith
  linarith

end AK
