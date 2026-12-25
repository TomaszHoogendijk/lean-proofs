import ArithmeticKakeya.CheckN
import ArithmeticKakeya.PartA
import ArithmeticKakeya.Step3

/-!
# The two fixed nested rules (N7) as sample rules at the step heights

From Part A's row 0 at level 44, `NData.sampleRule` gives rule (N7) for `n = 16` and `n = 6`
at the height `R2 44 268`; this is below the sample height `HsN n` once `n ≥ 48`.
-/

noncomputable section

namespace AK
open KT KT.FinDist

lemma R2_le_gen (d : NData) {n0 J X : ℕ} (hm2 : d.m + 2 ≤ 17) (hX350 : 350 ≤ X)
    (hQJ : Q n0 (J + 1) ≤ X) (hQm : Q n0 (d.m + 2) ≤ X)
    (hJX : 4 * (J + 1) * X + 2 * ((J + 1) * (J + 1)) ≤ X ^ 3) : d.R2 n0 J ≤ X ^ 11 := by
  have hR1 : NData.R1 n0 J ≤ X ^ 3 := by
    rw [NData.R1, R1of]
    calc 4 * (J + 1) * Q n0 (J + 1) + 2 * ((J + 1) * (J + 1))
        ≤ 4 * (J + 1) * X + 2 * ((J + 1) * (J + 1)) := by gcongr
      _ ≤ X ^ 3 := hJX
  have h1 : d.R2 n0 J ≤ 4 * 17 * X * X ^ 3 + 2 * (17 * 17) * X ^ 3 +
      2 * (17 * ((17 * X ^ 3 + 2) * X ^ 3)) * X ^ 3 := by
    rw [NData.R2]
    generalize NData.R1 n0 J = r at *
    generalize Q n0 (d.m + 2) = q at *
    generalize d.m + 2 = a at *
    gcongr
  have hX1 : 1 ≤ X := by omega
  have p4 : X ^ 4 ≤ X ^ 9 := Nat.pow_le_pow_right hX1 (by norm_num)
  have p3 : X ^ 3 ≤ X ^ 9 := Nat.pow_le_pow_right hX1 (by norm_num)
  have p6 : X ^ 6 ≤ X ^ 9 := Nat.pow_le_pow_right hX1 (by norm_num)
  have h2 : 4 * 17 * X * X ^ 3 + 2 * (17 * 17) * X ^ 3 +
      2 * (17 * ((17 * X ^ 3 + 2) * X ^ 3)) * X ^ 3 ≤ 1292 * X ^ 9 := by
    have e : 4 * 17 * X * X ^ 3 + 2 * (17 * 17) * X ^ 3 +
      2 * (17 * ((17 * X ^ 3 + 2) * X ^ 3)) * X ^ 3 =
        68 * X ^ 4 + 578 * X ^ 3 + 578 * X ^ 9 + 68 * X ^ 6 := by ring
    rw [e]; omega
  have h3 : 1292 * X ^ 9 ≤ X ^ 11 := by
    have : 1292 * X ^ 9 ≤ X ^ 2 * X ^ 9 := Nat.mul_le_mul_right _ (by nlinarith)
    calc 1292 * X ^ 9 ≤ X ^ 2 * X ^ 9 := this
      _ = X ^ 11 := by ring
  omega

lemma big_X {X : ℕ} (h : 350 ≤ X) : 4 * (268 + 1) * X + 2 * ((268 + 1) * (268 + 1)) ≤ X ^ 3 := by
  have := Nat.mul_le_mul_right X (Nat.mul_le_mul h h)
  have e : X * X * X = X ^ 3 := by ring
  omega

lemma pow_11_2401 {X : ℕ} (h : 1 ≤ X) : X ^ 11 ≤ X ^ 2401 :=
  Nat.pow_le_pow_right h (by norm_num)

lemma R2_le_HsN (d : NData) (hm : d.m ≤ 15) {n : ℕ} (hn : 48 ≤ n) :
    d.R2 44 268 ≤ HsN n := by
  have hX350 : 350 ≤ Q 44 (16 * 16 + 90) :=
    le_trans (by norm_num) (Q_ge 44 (16 * 16 + 90))
  have h0 := R2_le_gen d (n0 := 44) (J := 268) (by omega) hX350
    (Q_mono 44 (by norm_num)) (Q_mono 44 (by omega)) (big_X hX350)
  have hX1 : 1 ≤ Q 44 (16 * 16 + 90) := le_trans (by norm_num) hX350
  have h3 : Q 44 (16 * 16 + 90) ^ 11 ≤ Q 44 (16 * 16 + 90) ^ 2401 := pow_11_2401 hX1
  have h4 := Q_four_ge 44 16
  have h5 : Q (44 + 4) 16 ≤ Q n 16 := Q_le_level (by omega) 16
  have h6 : Q n 16 ≤ HsN n := by unfold HsN; omega
  generalize Q 44 (16 * 16 + 90) = X at *
  generalize Q (44 + 4) 16 = Y at *
  omega

lemma row0_44 : Row0 44 ((Num.state 44).V0.f : ℝ) ((Num.state 44).V0.g : ℝ) :=
  (claims_state 44 (by norm_num)).2.2.1

/-- Outer rule (N7), `n = 16`. -/
lemma srN4 {n : ℕ} (hn : 48 ≤ n) :
    SampleRule ((d16.Ks / d16.Ls : ℚ) : ℝ) ((1 / d16.Ls : ℚ) : ℝ) ((1 / d16.Ls : ℚ) : ℝ)
      (HsN n) := by
  have hJ : ∀ k ∈ Finset.Icc 1 d16.m, d16.N k ≤ 268 := by decide
  have hJm : d16.m ≤ 268 := by decide
  rw [Rat.cast_div, Rat.cast_div, Rat.cast_one]
  refine @SampleRule.mono _ _ _ (d16.R2 44 268) _ ?_ (R2_le_HsN d16 (by decide) hn)
  apply @NData.sampleRule d16 d16_ok 44 row0_44 268 hJ hJm

/-- Inner rule (N7), `n = 6`. -/
lemma srK4 {n : ℕ} (hn : 48 ≤ n) :
    SampleRule ((d6.Ks / d6.Ls : ℚ) : ℝ) ((1 / d6.Ls : ℚ) : ℝ) ((1 / d6.Ls : ℚ) : ℝ)
      (HsN n) := by
  have hJ : ∀ k ∈ Finset.Icc 1 d6.m, d6.N k ≤ 268 := by decide
  have hJm : d6.m ≤ 268 := by decide
  rw [Rat.cast_div, Rat.cast_div, Rat.cast_one]
  refine @SampleRule.mono _ _ _ (d6.R2 44 268) _ ?_ (R2_le_HsN d6 (by decide) hn)
  apply @NData.sampleRule d6 d6_ok 44 row0_44 268 hJ hJm

lemma ak4_le : ((d6.Ks / d6.Ls : ℚ) : ℝ) ≤ 1 := by
  have : d6.Ks / d6.Ls ≤ 1 := by decide +kernel
  exact_mod_cast this

lemma akc4_le : ((d6.Ks / d6.Ls : ℚ) : ℝ) + ((1 / d6.Ls : ℚ) : ℝ) ≤ 1 := by
  have : d6.Ks / d6.Ls + 1 / d6.Ls ≤ 1 := by decide +kernel
  exact_mod_cast this

end AK
