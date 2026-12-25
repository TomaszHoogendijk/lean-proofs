import ArithmeticKakeya.DoubleZ

/-!
# Auxiliary facts for **double**: the scale `T`, heights, levels and the finite chain
(Part VI §§6–7, Part VII §3).
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

lemma Qset_card (P : ℕ) : (Qset P).card ≤ (2 * P + 1) * P := by
  unfold Qset
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Int.card_Icc, Nat.card_Icc]
  apply Nat.mul_le_mul_right
  omega

lemma exists_nat_notMem (S : Finset ℚ) : ∃ k : ℕ, k ≤ S.card ∧ ((k : ℚ) + 1) ∉ S := by
  by_contra hcon
  push_neg at hcon
  have hsub : (Finset.range (S.card + 1)).image (fun k : ℕ => ((k : ℚ) + 1)) ⊆ S := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    exact hcon k (by rw [Finset.mem_range] at hk; omega)
  have hinj : Function.Injective (fun k : ℕ => ((k : ℚ) + 1)) := fun x y hxy => by
    have : (x : ℚ) = y := by simpa using hxy
    exact_mod_cast this
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at this
  omega

/-- Part VI §7: a scale `T` with `λ(0) = T w / (c η)` outside the excluded set. -/
lemma exists_T (Bad : Finset ℚ) {w c : ℚ} (hw0 : w ≠ 0) (hc0 : c ≠ 0) (Hs : ℕ) :
    ∃ T : ℕ, 1 ≤ T ∧ T ≤ Bad.card * ((2 * Hs + 1) * Hs) + 1 ∧
      ∀ η : ℚ, η ≠ 0 → ht η ≤ Hs → lamR ((T : ℚ) / η) w c 0 ∉ Bad := by
  classical
  set Fb : Finset ℚ := (Bad ×ˢ Qset Hs).image (fun p => p.1 * p.2 * c / w) with hFb
  have hFc : Fb.card ≤ Bad.card * ((2 * Hs + 1) * Hs) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul_left _ (Qset_card Hs)
  obtain ⟨k, hk, hkF⟩ := exists_nat_notMem Fb
  refine ⟨k + 1, by omega, by omega, fun η hη0 hηH hB => hkF ?_⟩
  have e1 : (((k + 1 : ℕ) : ℚ)) = (k : ℚ) + 1 := by push_cast; ring
  rw [e1] at hB
  refine Finset.mem_image.2 ⟨(lamR (((k : ℚ) + 1) / η) w c 0, η),
    Finset.mem_product.2 ⟨hB, mem_Qset.2 hηH⟩, ?_⟩
  simp only [lamR]
  push_cast
  field_simp
  ring

/-- Heights of the four times of (D6) (Part VI §7). -/
lemma ht_four {F : ℕ} (hF : 2 ≤ F) {w b lam : ℚ} (hw : ht w ≤ F) (hb : ht b ≤ F)
    (hl : ht lam ≤ F ^ 10) :
    ht (gS w b lam) ≤ F ^ 31 ∧ ht (tS w b lam) ≤ F ^ 31 ∧ ht (gM w b lam) ≤ F ^ 31 ∧
      ht (tM w b lam) ≤ F ^ 31 := by
  have h2 : ht (2 : ℚ) = 2 := by simp [ht]
  have F1 : 1 ≤ F := by omega
  have p4 : 16 ≤ F ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ F ^ 4 := Nat.pow_le_pow_left hF 4
  have mono : ∀ a b : ℕ, a ≤ b → F ^ a ≤ F ^ b := fun a b h => Nat.pow_le_pow_right F1 h
  have hwl : ht (w + lam) ≤ 2 * F ^ 11 := by
    refine (ht_add _ _).trans ?_
    calc 2 * (ht w * ht lam) ≤ 2 * (F * F ^ 10) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hw hl)
      _ = 2 * F ^ 11 := by ring
  have hbl : ht (b + lam) ≤ 2 * F ^ 11 := by
    refine (ht_add _ _).trans ?_
    calc 2 * (ht b * ht lam) ≤ 2 * (F * F ^ 10) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hb hl)
      _ = 2 * F ^ 11 := by ring
  have hbwl : ht (b * (w + lam)) ≤ 2 * F ^ 12 := by
    refine (ht_mul _ _).trans ?_
    calc ht b * ht (w + lam) ≤ F * (2 * F ^ 11) := Nat.mul_le_mul hb hwl
      _ = 2 * F ^ 12 := by ring
  have hg : ht (gS w b lam) ≤ 2 * F ^ 13 := by
    unfold gS
    refine (ht_div _ _).trans ?_
    calc ht (b * (w + lam)) * ht w ≤ 2 * F ^ 12 * F := Nat.mul_le_mul hbwl hw
      _ = 2 * F ^ 13 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hg.trans ?_
    calc 2 * F ^ 13 ≤ 16 * F ^ 13 := by omega
      _ ≤ F ^ 4 * F ^ 13 := Nat.mul_le_mul_right _ p4
      _ = F ^ 17 := by ring
      _ ≤ F ^ 31 := mono _ _ (by norm_num)
  · unfold tS
    refine (ht_div _ _).trans ?_
    calc ht (b * (w + lam)) * ht (b + lam) ≤ 2 * F ^ 12 * (2 * F ^ 11) := Nat.mul_le_mul hbwl hbl
      _ = 4 * F ^ 23 := by ring
      _ ≤ 16 * F ^ 23 := by omega
      _ ≤ F ^ 4 * F ^ 23 := Nat.mul_le_mul_right _ p4
      _ = F ^ 27 := by ring
      _ ≤ F ^ 31 := mono _ _ (by norm_num)
  · unfold gM
    refine (ht_div _ _).trans ?_
    rw [h2]
    calc ht (gS w b lam) * 2 ≤ 2 * F ^ 13 * 2 := Nat.mul_le_mul_right _ hg
      _ = 4 * F ^ 13 := by ring
      _ ≤ 16 * F ^ 13 := by omega
      _ ≤ F ^ 4 * F ^ 13 := Nat.mul_le_mul_right _ p4
      _ = F ^ 17 := by ring
      _ ≤ F ^ 31 := mono _ _ (by norm_num)
  · unfold tM
    have hbw : ht (b * w) ≤ F ^ 2 := by
      refine (ht_mul _ _).trans ?_
      calc ht b * ht w ≤ F * F := Nat.mul_le_mul hb hw
        _ = F ^ 2 := by ring
    have hnum : ht (b * w * (w + lam)) ≤ 2 * F ^ 13 := by
      refine (ht_mul _ _).trans ?_
      calc ht (b * w) * ht (w + lam) ≤ F ^ 2 * (2 * F ^ 11) := Nat.mul_le_mul hbw hwl
        _ = 2 * F ^ 13 := by ring
    have h2w : ht (2 * w) ≤ 2 * F := by
      refine (ht_mul _ _).trans ?_
      rw [h2]; exact Nat.mul_le_mul_left 2 hw
    have h2wb : ht (2 * w - b) ≤ 4 * F ^ 2 := by
      refine (ht_sub _ _).trans ?_
      calc 2 * (ht (2 * w) * ht b) ≤ 2 * (2 * F * F) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul h2w hb)
        _ = 4 * F ^ 2 := by ring
    have hl2 : ht (lam * (2 * w - b)) ≤ 4 * F ^ 12 := by
      refine (ht_mul _ _).trans ?_
      calc ht lam * ht (2 * w - b) ≤ F ^ 10 * (4 * F ^ 2) := Nat.mul_le_mul hl h2wb
        _ = 4 * F ^ 12 := by ring
    have hden : ht (b * w + lam * (2 * w - b)) ≤ 8 * F ^ 14 := by
      refine (ht_add _ _).trans ?_
      calc 2 * (ht (b * w) * ht (lam * (2 * w - b))) ≤ 2 * (F ^ 2 * (4 * F ^ 12)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul hbw hl2)
        _ = 8 * F ^ 14 := by ring
    refine (ht_div _ _).trans ?_
    calc ht (b * w * (w + lam)) * ht (b * w + lam * (2 * w - b)) ≤ 2 * F ^ 13 * (8 * F ^ 14) :=
          Nat.mul_le_mul hnum hden
      _ = 16 * F ^ 27 := by ring
      _ ≤ F ^ 4 * F ^ 27 := Nat.mul_le_mul_right _ p4
      _ = F ^ 31 := by ring

/-- Levels: `Q_n(j)^{7^m} ≤ Q_{n+m}(j)`. -/
lemma Q_pow_level (n j m : ℕ) : Q n j ^ (7 ^ m) ≤ Q (n + m) j := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc Q n j ^ (7 ^ (m + 1)) = (Q n j ^ (7 ^ m)) ^ 7 := by ring
      _ ≤ Q (n + m) j ^ 7 := Nat.pow_le_pow_left ih 7
      _ ≤ Q (n + m) (2 * j + 6) ^ 7 := Nat.pow_le_pow_left (Q_mono _ (by omega)) 7
      _ ≤ Q (n + m + 1) j := Q_succ_ge _ _
      _ = Q (n + (m + 1)) j := by rw [Nat.add_assoc]

/-- The finite chain of Part VI §6, reindexed from the end (`σ k = ρ_{N−k}`). -/
lemma chain_sum (N : ℕ) {T0 A0 A1 u θ : ℝ} (σ : ℕ → ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hN : T0 ≤ A0 + u * θ * σ 0)
    (hI : ∀ k < N, T0 ≤ A1 + u * θ * σ (k + 1) - u * σ k) :
    ∀ k ≤ N, T0 * (1 - θ ^ (k + 1)) ≤
      (1 - θ) * A0 + (θ - θ ^ (k + 1)) * A1 + (1 - θ) * (u * θ) * θ ^ k * σ k := by
  intro k
  induction k with
  | zero =>
    intro _
    have := mul_le_mul_of_nonneg_left hN (by linarith : (0 : ℝ) ≤ 1 - θ)
    simp only [zero_add, pow_one, pow_zero, sub_self, zero_mul, add_zero, mul_one]
    linarith
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have hw : 0 ≤ (1 - θ) * θ ^ (k + 1) :=
      mul_nonneg (by linarith) (pow_nonneg hθ0 _)
    have hIk := mul_le_mul_of_nonneg_left (hI k (by omega)) hw
    simp only [pow_succ] at ih' hIk ⊢
    nlinarith [ih', hIk]

lemma chain_final (N : ℕ) {T0 A0 A1 u θ : ℝ} (σ : ℕ → ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hN : T0 ≤ A0 + u * θ * σ 0)
    (hI : ∀ k < N, T0 ≤ A1 + u * θ * σ (k + 1) - u * σ k)
    (hlast : T0 ≤ A1 + u * θ * σ N) :
    T0 ≤ (1 - θ) * A0 + θ * A1 + u * θ * θ ^ N * σ N := by
  have h1 := chain_sum N σ hθ0 hθ1 hN hI N le_rfl
  have h2 := mul_le_mul_of_nonneg_left hlast (pow_nonneg hθ0 (N + 1))
  simp only [pow_succ] at h1 h2 ⊢
  nlinarith [h1, h2]

end AK
