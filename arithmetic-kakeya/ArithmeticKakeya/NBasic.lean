import ArithmeticKakeya.NFix

/-!
# The basic sample rules (N1) of Part II §2 at the standard height

For `2 ≤ j ≤ 268` samples, with row 0 of the 44th ordinary state:
`(K_j, 1, 1)/L_j` is a sample rule at height `HsN n` for every level `n ≥ 48`.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace AK
open KT KT.FinDist

attribute [local irreducible] Q

/-- `f₄₄`, `g₄₄`: row 0 of the 44th ordinary state. -/
def f44 : ℚ := (Num.state 44).V0.f
def g44 : ℚ := (Num.state 44).V0.g

/-- The basic constants `K_j`, `L_j` of (N1). -/
def KB (j : ℕ) : ℚ := Kb f44 g44 j
def LB (j : ℕ) : ℚ := Lb f44 g44 j

lemma fg44 : 1 ≤ f44 - g44 := d16_ok.1

lemma R1_le_R2 (d : NData) (n0 J : ℕ) : R1of n0 J ≤ d.R2 n0 J := by
  unfold NData.R2 NData.R1
  have : R1of n0 J ≤ 2 * ((d.m + 2) * (d.m + 2)) * R1of n0 J :=
    Nat.le_mul_of_pos_left _ (by positivity)
  omega

lemma two_le_R1 (n0 J : ℕ) : 2 ≤ R1of n0 J := by
  unfold R1of
  have : 1 ≤ (J + 1) * (J + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  omega

lemma R1_le_HsN {n : ℕ} (hn : 48 ≤ n) : R1of 44 268 ≤ HsN n :=
  (R1_le_R2 d16 44 268).trans (R2_le_HsN d16 (by decide) hn)

/-- **(N1)** as a sample rule at the standard height. -/
theorem srBasic {n j : ℕ} (hn : 48 ≤ n) (hj2 : 2 ≤ j) (hj : j ≤ 268) (hK : 1 ≤ KB j)
    (hL : 2 * KB j ≤ LB j) :
    SampleRule ((KB j / LB j : ℚ) : ℝ) ((1 / LB j : ℚ) : ℝ) ((1 / LB j : ℚ) : ℝ) (HsN n) := by
  classical
  intro α ω _ μ W Q Y
  have hG : GraphRule (KB j) (LB j) (R1of 44 268) :=
    graphRule_basic (f := f44) (g := g44) row0_44 fg44 hj2 hj
  have hR1 := R1_le_HsN hn
  have hR2 : 2 ≤ R1of 44 268 := two_le_R1 44 268
  set T : Finset ℚ := (Qset (R1of 44 268)).filter (· ≠ 0) with hT
  have hTne : T.Nonempty := ⟨1, by
    simp only [hT, Finset.mem_filter, mem_Qset, ht_one]; exact ⟨by omega, one_ne_zero⟩⟩
  obtain ⟨η, hηT, hηmax⟩ := Finset.exists_max_image T
    (fun c : ℚ => μ.Ic Q (fun x => Y x + (c : ℝ) * Q x) W) hTne
  simp only [hT, Finset.mem_filter, mem_Qset] at hηT
  refine ⟨η, hηT.2, hηT.1.trans hR1, ?_⟩
  have hp := pair_rule hG (by exact_mod_cast hK) (by exact_mod_cast hL) hR2 μ W Q Y
    (e := μ.Ic Q (fun x => Y x + (η : ℝ) * Q x) W) (fun c hc hcR => hηmax c (by
      simp only [hT, Finset.mem_filter, mem_Qset]; exact ⟨hcR, hc⟩))
  have hL0 : (0 : ℝ) < LB j := by
    have : (0 : ℚ) < LB j := by linarith
    exact_mod_cast this
  rw [Rat.cast_div, Rat.cast_div, Rat.cast_one]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, ← add_div,
    div_le_iff₀ hL0, one_mul, one_mul]
  linarith

end AK
