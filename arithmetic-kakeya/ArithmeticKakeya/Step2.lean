import ArithmeticKakeya.PairJ
import ArithmeticKakeya.CornerOut
import ArithmeticKakeya.SeedB
import ArithmeticKakeya.SeedC
import ArithmeticKakeya.SampleRules
import ArithmeticKakeya.Row1Step
import ArithmeticKakeya.Row2Step

/-!
# One phase-2 step (Part I §§5–8): from the claims at level `n` to level `n + 4`

The two-copy step `pairJ_graph` gives a linear inequality `ExF ≤ 0`; solved for `z` it is
both the new claim (B) (with `ρ = 0`) and the provider of the bound on `z_s` used by the
minimising corner, which then gives the new scalar output, observation and claim (C).
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace AK
open KT KT.FinDist

lemma SampleRule.mono {A B C : ℝ} {Hs Hs' : ℕ} (h : SampleRule A B C Hs) (hH : Hs ≤ Hs') :
    SampleRule A B C Hs' := by
  intro α ω _ μ W Q Y
  obtain ⟨η, h0, h1, h2⟩ := h μ W Q Y
  exact ⟨η, h0, h1.trans hH, h2⟩

lemma sr40 : SampleRule (2 / 41) (1 / 820) 0 40 := by
  have h : SampleRule (((40 : ℕ) : ℝ) / ((40 : ℕ) * ((40 : ℕ) + 1) / 2))
      (1 / ((40 : ℕ) * ((40 : ℕ) + 1) / 2)) 0 40 := sampleRule_fin 40 (by norm_num)
  have e1 : ((40 : ℕ) : ℝ) / ((40 : ℕ) * ((40 : ℕ) + 1) / 2) = 2 / 41 := by norm_num
  have e2 : (1 : ℝ) / ((40 : ℕ) * ((40 : ℕ) + 1) / 2) = 1 / 820 := by norm_num
  rw [e1, e2] at h
  exact @h

lemma sr15 : SampleRule (1 / 8) (1 / 120) 0 40 := by
  have h : SampleRule (((15 : ℕ) : ℝ) / ((15 : ℕ) * ((15 : ℕ) + 1) / 2))
      (1 / ((15 : ℕ) * ((15 : ℕ) + 1) / 2)) 0 15 := sampleRule_fin 15 (by norm_num)
  have e1 : ((15 : ℕ) : ℝ) / ((15 : ℕ) * ((15 : ℕ) + 1) / 2) = 1 / 8 := by norm_num
  have e2 : (1 : ℝ) / ((15 : ℕ) * ((15 : ℕ) + 1) / 2) = 1 / 120 := by norm_num
  rw [e1, e2] at h
  exact @SampleRule.mono _ _ _ 15 40 h (by norm_num)

/-- `ρ = 0` is an admissible pair deficit. -/
lemma two_pair_cap {α ω : Type} [DecidableEq α] [DecidableEq ω] {μ : FinDist α} {W : α → ω}
    {A D : α → ℝ} (b t g : ℚ) {m0 : ℝ}
    (ht1 : μ.Hc (Pt A D t) W ≤ m0) (hg1 : μ.Hc (Pt A D g) W ≤ m0) :
    0 ≤ 2 * m0 - (two μ W A D b).Hc (fun z => (Pt A D t z.1, Pt A D g z.2)) (fun z => W z.2) := by
  have e1 := (two μ W A D b).Hc_pair_le (fun z => Pt A D t z.1) (fun z => Pt A D g z.2)
    (fun z => W z.2)
  have e2 : (two μ W A D b).Hc (fun z => Pt A D t z.1) (fun z => W z.2) = μ.Hc (Pt A D t) W := by
    rw [(two μ W A D b).Hc_congr (X' := fun z => Pt A D t z.1) (W' := fun z => W z.1)
      (fun _ _ => rfl) (fun z hz => (two_mem μ W A D hz).2.2.1.symm)]
    exact Hc_of_sameLaw (sameLaw_glue_fst (hfg := fun _ => rfl) (fun x => (Pt A D t x, W x)))
  have e3 : (two μ W A D b).Hc (fun z => Pt A D g z.2) (fun z => W z.2) = μ.Hc (Pt A D g) W :=
    Hc_of_sameLaw (sameLaw_glue_snd (hfg := fun _ => rfl) (fun x => (Pt A D g x, W x)))
  linarith

/-- Solving `ExF ≤ 0` for `z`. -/
lemma exf_solve {a d z1 z2 zb an bn cn ak bk ck m0 h z db dw ρ q iR iT : ℝ}
    (hE : ExF a d z1 z2 zb an bn cn ak bk ck m0 h z db dw ρ q iR iT ≤ 0)
    (hdw : 0 ≤ dw) (hq : 0 ≤ q) (hR : 0 ≤ iR) (hT : 0 ≤ iT)
    (hAw : 0 ≤ ExF a d z1 z2 zb an bn cn ak bk ck 0 0 0 0 1 0 0 0 0)
    (hAq : 0 ≤ ExF a d z1 z2 zb an bn cn ak bk ck 0 0 0 0 0 0 1 0 0)
    (hAR : 0 ≤ ExF a d z1 z2 zb an bn cn ak bk ck 0 0 0 0 0 0 0 1 0)
    (hAT : 0 ≤ ExF a d z1 z2 zb an bn cn ak bk ck 0 0 0 0 0 0 0 0 1) :
    ExF a d z1 z2 zb an bn cn ak bk ck 0 0 1 0 0 0 0 0 0 * z ≤
      -ExF a d z1 z2 zb an bn cn ak bk ck 1 0 0 0 0 0 0 0 0 * m0 -
        ExF a d z1 z2 zb an bn cn ak bk ck 0 1 0 0 0 0 0 0 0 * h -
        ExF a d z1 z2 zb an bn cn ak bk ck 0 0 0 1 0 0 0 0 0 * db -
        ExF a d z1 z2 zb an bn cn ak bk ck 0 0 0 0 0 1 0 0 0 * ρ := by
  rw [ExF_lin] at hE
  nlinarith [mul_nonneg hAw hdw, mul_nonneg hAq hq, mul_nonneg hAR hR, mul_nonneg hAT hT]

/-- Heights for one phase-2 step. -/
lemma heights4 (n j : ℕ) :
    Q n (2 * j + 6) ≤ (40 * Q n (3 * j + 7)) ^ 16 ∧ Q n (3 * j + 7) ≤ (40 * Q n (3 * j + 7)) ^ 16 ∧
      j + 3 ≤ (40 * Q n (3 * j + 7)) ^ 16 ∧ 1 ≤ Q n (3 * j + 7) ∧
      36 * ((40 * Q n (3 * j + 7)) ^ 16) ^ 6 ≤ Q (n + 4) j := by
  set Y := Q n (3 * j + 7) with hY
  set X := Q n (16 * j + 90) with hX
  have hYX : Y ≤ X := Q_mono n (by omega)
  have hX40 : 40 ≤ X := by have := Q_ge n (16 * j + 90); omega
  have hY1 : 1 ≤ Y := by have := Q_ge n (3 * j + 7); omega
  have hYj : j + 3 ≤ Y := by have := Q_ge n (3 * j + 7); omega
  have h26 : Q n (2 * j + 6) ≤ Y := Q_mono n (by omega)
  have hYP : Y ≤ (40 * Y) ^ 16 :=
    (Nat.le_mul_of_pos_left Y (by norm_num)).trans (Nat.le_self_pow (by norm_num) _)
  refine ⟨h26.trans hYP, hYP, hYj.trans hYP, hY1, ?_⟩
  have h1 : 40 * Y ≤ X ^ 2 := by rw [sq]; exact Nat.mul_le_mul hX40 hYX
  have h2 : ((40 * Y) ^ 16) ^ 6 ≤ X ^ 192 := by
    calc ((40 * Y) ^ 16) ^ 6 ≤ ((X ^ 2) ^ 16) ^ 6 :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left h1 _) _
      _ = X ^ 192 := by ring
  have hX1 : 1 ≤ X := by omega
  calc 36 * ((40 * Y) ^ 16) ^ 6 ≤ X * X ^ 192 := Nat.mul_le_mul (by omega) h2
    _ = X ^ 193 := by ring
    _ ≤ X ^ 2401 := Nat.pow_le_pow_right hX1 (by omega)
    _ ≤ Q (n + 4) j := Q_four_ge n j

/-- `ExF` with the two sample rules (40 samples for the outer, 15 for the pair estimate). -/
abbrev EF (a d z1 z2 zb m0 h z db dw ρ q iR iT : ℝ) : ℝ :=
  ExF a d z1 z2 zb (2 / 41) (1 / 820) 0 (1 / 8) (1 / 120) 0 m0 h z db dw ρ q iR iT

/-- The sign conditions of one step. -/
def Good (a d z1 z2 zb : ℝ) : Prop :=
  0 ≤ d ∧ 0 ≤ a - 1 - d ∧ 0 < a - 1 ∧ 0 ≤ zb ∧
    0 < EF a d z1 z2 zb 0 0 1 0 0 0 0 0 0 ∧ 0 ≤ EF a d z1 z2 zb 0 0 0 1 0 0 0 0 0 ∧
    0 ≤ EF a d z1 z2 zb 0 0 0 0 1 0 0 0 0 ∧ 0 ≤ EF a d z1 z2 zb 0 0 0 0 0 0 1 0 0 ∧
    0 ≤ EF a d z1 z2 zb 0 0 0 0 0 0 0 1 0 ∧ 0 ≤ EF a d z1 z2 zb 0 0 0 0 0 0 0 0 1

lemma one_add_inv_ne {s : ℚ} (hs0 : s ≠ 0) (hs1 : s ≠ -1) : (1 : ℚ) + 1 / s ≠ 0 := by
  intro h
  apply hs1
  have := congrArg (· * s) h
  rw [add_mul, one_div, inv_mul_cancel₀ hs0, zero_mul] at this
  linarith

/-- The two-copy step provides the bound on `z_s` needed by the minimising corner. -/
theorem zprov_of {α ω : Type} [DecidableEq α] [DecidableEq ω] {μ : FinDist α} {W : α → ω}
    {A D : α → ℝ} {φ : ℝ × ω → ℝ} (hφ : ∀ x ∈ μ.s, A x = φ (D x, W x))
    {n j : ℕ} {m : ℝ} {J0 : Finset ℚ} (hJ0 : J0.card ≤ j + 1)
    {P C0 Lh Hmax : ℕ} (hP : (40 * Q n (3 * j + 7)) ^ 16 ≤ P)
    (hC0 : 3 * P * (40 * Q n (3 * j + 7)) ^ 16 * P * (2 * Lh * P) ≤ C0)
    (hHmax : 2 * P * Q n (3 * j + 7) ≤ Hmax) (hPH : P ≤ Hmax)
    (hadm : ∀ t : ℚ, ht t ≤ Hmax → t ∉ J0 → μ.Hc (Pt A D t) W ≤ m)
    {a d z1 z2 zb : ℝ} (hO : Out n a d) (hB : ClaimB n z1 z2 zb) (hC : ClaimC n a d)
    (hG : Good a d z1 z2 zb) {Z1 Z2 τ : ℝ}
    (hZ1 : Z1 * EF a d z1 z2 zb 0 0 1 0 0 0 0 0 0 = -EF a d z1 z2 zb 1 0 0 0 0 0 0 0 0)
    (hZ2 : Z2 * EF a d z1 z2 zb 0 0 1 0 0 0 0 0 0 = EF a d z1 z2 zb 0 1 0 0 0 0 0 0 0)
    (hτ : τ * EF a d z1 z2 zb 0 0 1 0 0 0 0 0 0 = EF a d z1 z2 zb 0 0 0 0 0 1 0 0 0) :
    ZProv μ W A D J0 m P C0 Lh Z1 Z2 τ := by
  obtain ⟨hd0, had, ha1, hzb, hAz, hAb, hAw, hAq, hAR, hAT⟩ := hG
  intro w c b ρ hw hb hc hwJ hbJ hcJ hwb hwc hmin l hl0 hlh s hs hs0 hs1
  have hlam0 : l * (1 + 1 / s) ≠ 0 := mul_ne_zero hl0 (one_add_inv_ne hs0 hs1)
  have hl := ht_lam hlh hs hs0
  have hxb := hadm b (hb.trans hPH) hbJ
  have hxw := hadm w (hw.trans hPH) hwJ
  obtain ⟨q, iR, iT, hq, hR, hT, hE⟩ := pairJ_graph hφ (JJ := 3 * j + 7) le_rfl hJ0 (Hs := 40)
    (Kw := P) (Kl := 2 * Lh * P) (by norm_num) hHmax hadm w b (l * (1 + 1 / s)) hw hb hl hwb
    hlam0 hxw (ρ := ρ)
    (fun t g ht1 hg1 htJ hgJ hbg hbt => hmin t g (ht1.trans hC0) (hg1.trans hP) htJ hgJ hbg hbt)
    hO hB hC sr40 sr15 hd0 had ha1 (by norm_num) (by norm_num) hzb
  have hS := exf_solve hE (by linarith) hq hR hT hAw hAq hAR hAT
  have e3 := Hc_of_sameLaw (law_23 μ W A D (w := w) (b := b)
    (fun z => (Pt A D w z.1 + ((l * (1 + 1 / s) : ℚ) : ℝ) * D z.2, W z.1)))
  rw [e3]
  have key : EF a d z1 z2 zb 0 0 1 0 0 0 0 0 0 * (Z1 * m - Z2 * μ.Hc D W - τ * ρ) =
      -EF a d z1 z2 zb 1 0 0 0 0 0 0 0 0 * m - EF a d z1 z2 zb 0 1 0 0 0 0 0 0 0 * μ.Hc D W -
        EF a d z1 z2 zb 0 0 0 0 0 1 0 0 0 * ρ := by
    linear_combination m * hZ1 - μ.Hc D W * hZ2 - ρ * hτ
  refine le_of_mul_le_mul_left ?_ hAz
  rw [key]
  have hdb : 0 ≤ m - μ.Hc (Pt A D b) W := by linarith
  nlinarith [mul_nonneg hAb hdb]

/-- The new claim (B). -/
theorem claimB_step2 {n : ℕ} {a d z1 z2 zb z1' z2' zb' : ℝ} (hO : Out n a d)
    (hB : ClaimB n z1 z2 zb) (hC : ClaimC n a d) (hG : Good a d z1 z2 zb)
    (h1 : -EF a d z1 z2 zb 1 0 0 0 0 0 0 0 0 ≤ z1' * EF a d z1 z2 zb 0 0 1 0 0 0 0 0 0)
    (h2 : z2' * EF a d z1 z2 zb 0 0 1 0 0 0 0 0 0 ≤ EF a d z1 z2 zb 0 1 0 0 0 0 0 0 0)
    (h3 : zb' * EF a d z1 z2 zb 0 0 1 0 0 0 0 0 0 ≤ EF a d z1 z2 zb 0 0 0 1 0 0 0 0 0) :
    ClaimB (n + 4) z1' z2' zb' := by
  obtain ⟨hd0, had, ha1, hzb, hAz, hAb, hAw, hAq, hAR, hAT⟩ := hG
  intro K hK α ω _ _ μ W A D j m hg hcap w b lam hw hb hl hwb hl0 hxw hxb
  obtain ⟨φ, hφ⟩ := hg
  obtain ⟨J, hJ, hcJ⟩ := hcap
  obtain ⟨hPQ, hQP, hjP, hQ1, hbig⟩ := heights4 n j
  set G := (40 * Q n (3 * j + 7)) ^ 16 with hGdef
  set Hmax := Q (n + 4) j * K ^ 4 with hHmaxd
  have hK1 : 1 ≤ K := by omega
  have hG1 : 1 ≤ G := by omega
  have hG6 : G ≤ G ^ 6 := Nat.le_self_pow (by norm_num) G
  have hGQ : 3 * G ≤ Q (n + 4) j := by omega
  have hK4 : K ^ 3 * K = K ^ 4 := by ring
  have hK34 : 1 ≤ K ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hadm : ∀ t : ℚ, ht t ≤ Hmax → t ∉ J → μ.Hc (Pt A D t) W ≤ m :=
    fun t ht1 htJ => hcJ t (mem_Qset.2 ht1) htJ
  have hT3 : 3 * K * G * K * K ≤ Hmax := by
    calc 3 * K * G * K * K = (3 * G) * K ^ 3 := by ring
      _ ≤ Q (n + 4) j * K ^ 4 := Nat.mul_le_mul hGQ (Nat.pow_le_pow_right hK1 (by norm_num))
  have hKK : 3 * K * G ≤ 3 * K * G * K * K :=
    (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hGH : G ≤ Hmax := by
    calc G ≤ 3 * K * G := by nlinarith
      _ ≤ 3 * K * G * K * K := hKK
      _ ≤ Hmax := hT3
  have hHmax : 2 * K * Q n (3 * j + 7) ≤ Hmax := by
    calc 2 * K * Q n (3 * j + 7) ≤ 3 * K * G := Nat.mul_le_mul (by omega) hQP
      _ ≤ 3 * K * G * K * K := hKK
      _ ≤ Hmax := hT3
  obtain ⟨q, iR, iT, hq, hR, hT, hE⟩ := pairJ_graph hφ (JJ := 3 * j + 7) le_rfl (J0 := J)
    (by omega) (Hs := 40) (Kw := K) (Kl := K) (Hmax := Hmax) (by norm_num) hHmax hadm w b lam
    hw hb hl hwb hl0 hxw (ρ := 0)
    (fun t g ht1 hg1 htJ hgJ _ _ => two_pair_cap b t g (hadm t (ht1.trans hT3) htJ)
      (hadm g (hg1.trans hGH) hgJ))
    hO hB hC sr40 sr15 hd0 had ha1 (by norm_num) (by norm_num) hzb
  have hS := exf_solve hE (by linarith) hq hR hT hAw hAq hAR hAT
  have hm : 0 ≤ m := (μ.Hc_nonneg _ _).trans hxw
  have hh : 0 ≤ μ.Hc D W := μ.Hc_nonneg _ _
  have hdb : 0 ≤ m - μ.Hc (Pt A D b) W := by linarith
  have p1 := mul_le_mul_of_nonneg_right h1 hm
  have p2 := mul_le_mul_of_nonneg_right h2 hh
  have p3 := mul_le_mul_of_nonneg_right h3 hdb
  refine le_of_mul_le_mul_left ?_ hAz
  linear_combination hS + p1 + p2 + p3

/-- Height bookkeeping for the corner. -/
lemma corner_nat {P Lh Hmax : ℕ} (hP : 1 ≤ P) (hL : 1 ≤ Lh) (h : 36 * Lh * P ^ 6 ≤ Hmax) :
    2 * P * P ≤ Hmax ∧ 3 * P ^ 3 * (2 * Lh * P) ≤ 6 * Lh * P ^ 4 ∧
      3 * (6 * Lh * P ^ 4) * P ^ 2 ≤ Hmax ∧ P ≤ Hmax ∧ P ≤ 6 * Lh * P ^ 4 ∧
      3 * P * P * P * (2 * Lh * P) ≤ 6 * Lh * P ^ 4 ∧ 24 * Lh * P ^ 4 ≤ Hmax := by
  have a1 : P ≤ P ^ 4 := Nat.le_self_pow (by norm_num) P
  have a4 : P ^ 4 ≤ P ^ 6 := Nat.pow_le_pow_right hP (by norm_num)
  have a2 : P * P ≤ P ^ 6 := by rw [← sq]; exact Nat.pow_le_pow_right hP (by norm_num)
  have e1 : 3 * P ^ 3 * (2 * Lh * P) = 6 * Lh * P ^ 4 := by ring
  have e2 : 3 * (6 * Lh * P ^ 4) * P ^ 2 = 18 * Lh * P ^ 6 := by ring
  have e3 : 3 * P * P * P * (2 * Lh * P) = 6 * Lh * P ^ 4 := by ring
  have b1 : Lh * (P * P) ≤ Lh * P ^ 6 := Nat.mul_le_mul_left _ a2
  have b2 : Lh * P ^ 4 ≤ Lh * P ^ 6 := Nat.mul_le_mul_left _ a4
  have b3 : P ≤ Lh * P ^ 4 := a1.trans (Nat.le_mul_of_pos_left _ (by omega))
  have h' : 36 * (Lh * P ^ 6) ≤ Hmax := by rw [← mul_assoc]; exact h
  have f1 : 2 * P * P = 2 * (P * P) := by ring
  have f2 : 18 * Lh * P ^ 6 = 18 * (Lh * P ^ 6) := by ring
  have f3 : 6 * Lh * P ^ 4 = 6 * (Lh * P ^ 4) := by ring
  have f4 : 24 * Lh * P ^ 4 = 24 * (Lh * P ^ 4) := by ring
  have b4 : P * P ≤ Lh * (P * P) := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨by rw [f1]; omega, e1.le, by rw [e2, f2]; omega, by omega, by rw [f3]; omega, e3.le,
    by rw [f4]; omega⟩

lemma big_K {n j K : ℕ} (hK : 2 ≤ K) (h : 36 * ((40 * Q n (3 * j + 7)) ^ 16) ^ 6 ≤ Q (n + 4) j) :
    36 * (2 * K ^ 2) * ((40 * Q n (3 * j + 7)) ^ 16) ^ 6 ≤ Q (n + 4) j * K ^ 3 := by
  set X := ((40 * Q n (3 * j + 7)) ^ 16) ^ 6
  calc 36 * (2 * K ^ 2) * X = (2 * K ^ 2) * (36 * X) := by ring
    _ ≤ (2 * K ^ 2) * Q (n + 4) j := Nat.mul_le_mul_left _ h
    _ = K ^ 2 * (2 * Q (n + 4) j) := by ring
    _ ≤ K ^ 2 * (K * Q (n + 4) j) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK)
    _ = Q (n + 4) j * K ^ 3 := by ring

section corner2
variable {n : ℕ} {a d z1 z2 zb Ds E a' d' Z1 Z2 τ : ℝ} (hO : Out n a d) (hB : ClaimB n z1 z2 zb)
  (hC : ClaimC n a d) (hG : Good a d z1 z2 zb)
  (hZ1 : Z1 * EF a d z1 z2 zb 0 0 1 0 0 0 0 0 0 = -EF a d z1 z2 zb 1 0 0 0 0 0 0 0 0)
  (hZ2 : Z2 * EF a d z1 z2 zb 0 0 1 0 0 0 0 0 0 = EF a d z1 z2 zb 0 1 0 0 0 0 0 0 0)
  (hτ : τ * EF a d z1 z2 zb 0 0 1 0 0 0 0 0 0 = EF a d z1 z2 zb 0 0 0 0 0 1 0 0 0)
  (h1 : Row1 n Ds E) (hE : 0 ≤ E) (hk1 : 0 < Ds - E - 1)
  (ha : 1 + Ds + 2 * E + Ds * Z1 ≤ (a' - 1) * (Ds - E - 1))
  (hd : d' * (Ds - E - 1) ≤ (Ds - E - 1) + (Ds * Z2 + 3 * E + 2))

include hO hB hC hG hZ1 hZ2 hτ h1 hE hk1 ha hd

/-- Everything the corner needs, for a graph with caps up to `Hmax ≥ 36 Lh P⁶`. -/
lemma corner_inputs {α ω : Type} [DecidableEq α] [DecidableEq ω] {μ : FinDist α} {W : α → ω}
    {A D : α → ℝ} {φ : ℝ × ω → ℝ} (hφ : ∀ x ∈ μ.s, A x = φ (D x, W x)) {j : ℕ} {m : ℝ}
    {J : Finset ℚ} (hJ : J.card ≤ j) {Lh Hmax : ℕ} (hL : 1 ≤ Lh)
    (hH : 36 * Lh * ((40 * Q n (3 * j + 7)) ^ 16) ^ 6 ≤ Hmax)
    (hadm : ∀ t : ℚ, ht t ≤ Hmax → t ∉ J → μ.Hc (Pt A D t) W ≤ m) (hm : 0 ≤ m) :
    ∀ {R : Prop},
      (∀ (P C0 : ℕ), Q n (2 * j + 6) ≤ P → 2 * P * P ≤ Hmax → 3 * P ^ 3 * (2 * Lh * P) ≤ C0 →
        3 * C0 * P ^ 2 ≤ Hmax → P ≤ Hmax → P ≤ C0 → j + 3 ≤ P → C0 = 6 * Lh * P ^ 4 →
        P = (40 * Q n (3 * j + 7)) ^ 16 → ZProv μ W A D (insert 0 J) m P C0 Lh Z1 Z2 τ → R) → R := by
  intro R k
  obtain ⟨hPQ, hQP, hjP, hQ1, hbig⟩ := heights4 n j
  set P := (40 * Q n (3 * j + 7)) ^ 16 with hPdef
  have hP1 : 1 ≤ P := by omega
  obtain ⟨hH1, hH2, hH3, hH4, hPC, hC0, -⟩ := corner_nat hP1 hL hH
  have hJ0 : (insert 0 J).card ≤ j + 1 := (Finset.card_insert_le _ _).trans (by omega)
  have hadm0 : ∀ t : ℚ, ht t ≤ Hmax → t ∉ insert 0 J → μ.Hc (Pt A D t) W ≤ m :=
    fun t h1 h2 => hadm t h1 (fun h => h2 (Finset.mem_insert_of_mem h))
  have hHmax : 2 * P * Q n (3 * j + 7) ≤ Hmax :=
    (Nat.mul_le_mul_left _ hQP).trans hH1
  exact k P (6 * Lh * P ^ 4) hPQ hH1 hH2 hH3 hH4 hPC hjP rfl rfl
    (zprov_of hφ hJ0 le_rfl hC0 hHmax hH4 hadm0 hO hB hC hG hZ1 hZ2 hτ)

/-- The new scalar output. -/
theorem out_step2 (hτ1 : Ds - E ≤ Ds * τ) : Out (n + 4) a' d' := by
  classical
  intro α ω _ μ W A D j m hg hcap
  obtain ⟨φ, hφ⟩ := hg
  have hm : 0 ≤ m := hcap.m_nonneg (by have := Q_ge (n + 4) j; omega)
  obtain ⟨J, hJ, hcJ⟩ := hcap
  obtain ⟨-, -, -, -, hbig⟩ := heights4 n j
  have hadm : ∀ t : ℚ, ht t ≤ Q (n + 4) j → t ∉ J → μ.Hc (Pt A D t) W ≤ m :=
    fun t h1 h2 => hcJ t (mem_Qset.2 h1) h2
  have hJ0 : (insert 0 J).card ≤ j + 1 := (Finset.card_insert_le _ _).trans (by omega)
  refine corner_inputs hO hB hC hG hZ1 hZ2 hτ h1 hE hk1 ha hd hφ hJ le_rfl (by omega) hadm hm
    (fun P C0 hPQ hH1 hH2 hH3 hH4 hPC hjP _ _ hZP => ?_)
  exact out_graph hφ hJ0 hPQ hH1 hH2 hH3 hH4 hPC hjP
    (fun t h1 h2 => hadm t h1 (fun h => h2 (Finset.mem_insert_of_mem h))) h1 hE hk1 hZP ha hd hm
    le_rfl hτ1

/-- The new observation. -/
theorem obs_step2 (hτ1 : Ds - E ≤ Ds * τ) : Obs (n + 4) a' d' := by
  intro K hK α ω _ _ μ W A D j m hg hcap xA
  obtain ⟨φ, hφ⟩ := hg
  have hK3 : 1 ≤ K ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hm : 0 ≤ m := hcap.m_nonneg (by have := Q_ge (n + 4) j; nlinarith)
  obtain ⟨J, hJ, hcJ⟩ := hcap
  obtain ⟨-, -, -, -, hbig⟩ := heights4 n j
  have hadm : ∀ t : ℚ, ht t ≤ Q (n + 4) j * K ^ 3 → t ∉ J → μ.Hc (Pt A D t) W ≤ m :=
    fun t h1 h2 => hcJ t (mem_Qset.2 h1) h2
  have hJ0 : (insert 0 J).card ≤ j + 1 := (Finset.card_insert_le _ _).trans (by omega)
  have h0J : (0 : ℚ) ∈ insert 0 J := Finset.mem_insert_self _ _
  refine corner_inputs hO hB hC hG hZ1 hZ2 hτ h1 hE hk1 ha hd hφ hJ (Lh := 2 * K ^ 2)
    (by nlinarith) (big_K hK hbig) hadm hm
    (fun P C0 hPQ hH1 hH2 hH3 hH4 hPC hjP hC0 hPe hZP => ?_)
  have hCH : 2 * C0 * K ≤ Q (n + 4) j * K ^ 3 := by
    rw [hC0]
    rw [← hPe] at hbig
    have hP1 : 1 ≤ P := by have := Q_pos n (2 * j + 6); omega
    have a4 : P ^ 4 ≤ P ^ 6 := Nat.pow_le_pow_right hP1 (by norm_num)
    calc 2 * (6 * (2 * K ^ 2) * P ^ 4) * K = (24 * P ^ 4) * K ^ 3 := by ring
      _ ≤ Q (n + 4) j * K ^ 3 := Nat.mul_le_mul_right _ (by omega)
  exact obs_graph hφ hJ0 h0J hPQ hH1 hH2 hH3 hH4 hPC hjP
    (fun t h1 h2 => hadm t h1 (fun h => h2 (Finset.mem_insert_of_mem h))) h1 hE hk1 hZP ha hd hm
    K hK rfl hCH hτ1 xA

/-- The new claim (C). -/
theorem claimC_step2 (hτ6 : 6 * (Ds - E - 1) + 1 ≤ Ds * τ) : ClaimC (n + 4) a' d' := by
  intro K hK α ω _ _ μ W A D j m hg hcap
  obtain ⟨φ, hφ⟩ := hg
  have hK3 : 1 ≤ K ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hm : 0 ≤ m := hcap.m_nonneg (by have := Q_ge (n + 4) j; nlinarith)
  obtain ⟨J, hJ, hcJ⟩ := hcap
  obtain ⟨-, -, -, -, hbig⟩ := heights4 n j
  have hadm : ∀ t : ℚ, ht t ≤ Q (n + 4) j * K ^ 3 → t ∉ J → μ.Hc (Pt A D t) W ≤ m :=
    fun t h1 h2 => hcJ t (mem_Qset.2 h1) h2
  have hJ0 : (insert 0 J).card ≤ j + 1 := (Finset.card_insert_le _ _).trans (by omega)
  have h0J : (0 : ℚ) ∈ insert 0 J := Finset.mem_insert_self _ _
  refine corner_inputs hO hB hC hG hZ1 hZ2 hτ h1 hE hk1 ha hd hφ hJ (Lh := 2 * K ^ 2)
    (by nlinarith) (big_K hK hbig) hadm hm
    (fun P C0 hPQ hH1 hH2 hH3 hH4 hPC hjP hC0 hPe hZP => ?_)
  have hCH : 2 * C0 * K ≤ Q (n + 4) j * K ^ 3 := by
    rw [hC0]
    rw [← hPe] at hbig
    have hP1 : 1 ≤ P := by have := Q_pos n (2 * j + 6); omega
    have a4 : P ^ 4 ≤ P ^ 6 := Nat.pow_le_pow_right hP1 (by norm_num)
    calc 2 * (6 * (2 * K ^ 2) * P ^ 4) * K = (24 * P ^ 4) * K ^ 3 := by ring
      _ ≤ Q (n + 4) j * K ^ 3 := Nat.mul_le_mul_right _ (by omega)
  exact claimC_graph hφ hJ0 h0J hPQ hH1 hH2 hH3 hH4 hPC hjP
    (fun t h1 h2 => hadm t h1 (fun h => h2 (Finset.mem_insert_of_mem h))) h1 hE hk1 hZP ha hd hm
    K hK rfl hCH hτ6

end corner2

/-- The claims carried through phase 2. -/
def Claims2 (n : ℕ) (a d z1 z2 zb Ds E f2 g2 r2 : ℝ) : Prop :=
  Out n a d ∧ Obs n a d ∧ ClaimB n z1 z2 zb ∧ ClaimC n a d ∧ Row1 n Ds E ∧ Row2 n f2 g2 r2

/-- **One phase-2 step**, level `n` to `n + 4`. -/
theorem claims2_step {n : ℕ} {a d z1 z2 zb Ds E f2 g2 r2 : ℝ}
    (h : Claims2 n a d z1 z2 zb Ds E f2 g2 r2) (hG : Good a d z1 z2 zb)
    {Z1 Z2 τ a' d' z1' z2' zb' Ds' E' f2' g2' r2' : ℝ}
    (hZ1 : Z1 * EF a d z1 z2 zb 0 0 1 0 0 0 0 0 0 = -EF a d z1 z2 zb 1 0 0 0 0 0 0 0 0)
    (hZ2 : Z2 * EF a d z1 z2 zb 0 0 1 0 0 0 0 0 0 = EF a d z1 z2 zb 0 1 0 0 0 0 0 0 0)
    (hτ : τ * EF a d z1 z2 zb 0 0 1 0 0 0 0 0 0 = EF a d z1 z2 zb 0 0 0 0 0 1 0 0 0)
    (hE : 0 ≤ E) (hk1 : 0 < Ds - E - 1) (hD : 0 ≤ Ds) (hk2 : 0 < f2 - g2 - 1) (hf2 : 0 ≤ f2)
    (ha : 1 + Ds + 2 * E + Ds * Z1 ≤ (a' - 1) * (Ds - E - 1))
    (hd : d' * (Ds - E - 1) ≤ (Ds - E - 1) + (Ds * Z2 + 3 * E + 2))
    (hτ1 : Ds - E ≤ Ds * τ) (hτ6 : 6 * (Ds - E - 1) + 1 ≤ Ds * τ)
    (hb1 : -EF a d z1 z2 zb 1 0 0 0 0 0 0 0 0 ≤ z1' * EF a d z1 z2 zb 0 0 1 0 0 0 0 0 0)
    (hb2 : z2' * EF a d z1 z2 zb 0 0 1 0 0 0 0 0 0 ≤ EF a d z1 z2 zb 0 1 0 0 0 0 0 0 0)
    (hb3 : zb' * EF a d z1 z2 zb 0 0 1 0 0 0 0 0 0 ≤ EF a d z1 z2 zb 0 0 0 1 0 0 0 0 0)
    (r1f : (f2 / (1 + f2) * (Ds * a) + (Ds - E - 1) * (r2 / (1 + f2))) /
      (f2 / (1 + f2) + (Ds - E - 1)) ≤ Ds')
    (r1g : E' ≤ (f2 / (1 + f2) * (Ds * d + E) + (Ds - E - 1) * (-(f2 - g2) / (1 + f2))) /
      (f2 / (1 + f2) + (Ds - E - 1)))
    (r2f : (Ds * (f2 / (1 + f2)) / ((Ds - E - 1) + f2 / (1 + f2)) * (f2 * a) + (f2 - g2 - 1) * 0) /
      (Ds * (f2 / (1 + f2)) / ((Ds - E - 1) + f2 / (1 + f2)) + (f2 - g2 - 1)) ≤ f2')
    (r2g : g2' ≤ (Ds * (f2 / (1 + f2)) / ((Ds - E - 1) + f2 / (1 + f2)) * (f2 * d + g2) +
      (f2 - g2 - 1) * (((Ds - E - 1) * (-(f2 - g2) / (1 + f2)) + f2 / (1 + f2) * E) /
        ((Ds - E - 1) + f2 / (1 + f2)))) /
      (Ds * (f2 / (1 + f2)) / ((Ds - E - 1) + f2 / (1 + f2)) + (f2 - g2 - 1)))
    (r2r : (Ds * (f2 / (1 + f2)) / ((Ds - E - 1) + f2 / (1 + f2)) * r2 +
      (f2 - g2 - 1) * (((Ds - E - 1) * (r2 / (1 + f2)) + f2 / (1 + f2) * Ds) /
        ((Ds - E - 1) + f2 / (1 + f2)))) /
      (Ds * (f2 / (1 + f2)) / ((Ds - E - 1) + f2 / (1 + f2)) + (f2 - g2 - 1)) ≤ r2') :
    Claims2 (n + 4) a' d' z1' z2' zb' Ds' E' f2' g2' r2' := by
  obtain ⟨hO, hOb, hB, hC, h1, h2⟩ := h
  refine ⟨out_step2 hO hB hC hG hZ1 hZ2 hτ h1 hE hk1 ha hd hτ1,
    obs_step2 hO hB hC hG hZ1 hZ2 hτ h1 hE hk1 ha hd hτ1,
    claimB_step2 hO hB hC hG hb1 hb2 hb3,
    claimC_step2 hO hB hC hG hZ1 hZ2 hτ h1 hE hk1 ha hd hτ6,
    Row1.mono (row1_step hOb h1 h2 hk1 hk2 hf2 r1f r1g) (by omega),
    Row2.mono (row2_step hOb h1 h2 hk2 hk1 hf2 hD r2f r2g r2r) (by omega)⟩

end AK
