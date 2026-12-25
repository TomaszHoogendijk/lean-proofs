import ArithmeticKakeya.Step2
import ArithmeticKakeya.Hom

/-!
# One phase-3 step: as phase 2, with the homogeneous rule (15) for both sample counts

Outer count 16 and inner count 6 (Part I §10, rule "(16, 6)"). The rule constants depend
on `p = d/(a-1)` of the current level and the sample height on the level: both rules are
used at height `HsN n = 2·Q n 16·16`.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace AK
open KT KT.FinDist

/-- The sample height at level `n`. -/
def HsN (n : ℕ) : ℕ := 2 * Q n 16 * 16

lemma HsN_pos (n : ℕ) : 1 ≤ HsN n := by
  have := Q_pos n 16; unfold HsN; omega

lemma srN {n : ℕ} {a d : ℝ} (hO : Out n a d) (hd : 0 ≤ d) (hlt : d < a - 1)
    (h2d : a - 1 ≤ 2 * d) :
    SampleRule (homK a d 16 / homL a d 16) (1 / homL a d 16) (1 / homL a d 16) (HsN n) :=
  @sampleRule_hom n a d hO hd hlt h2d 15 16 le_rfl

lemma srK {n : ℕ} {a d : ℝ} (hO : Out n a d) (hd : 0 ≤ d) (hlt : d < a - 1)
    (h2d : a - 1 ≤ 2 * d) :
    SampleRule (homK a d 6 / homL a d 6) (1 / homL a d 6) (1 / homL a d 6) (HsN n) := by
  have h := @sampleRule_hom n a d hO hd hlt h2d 5 6 le_rfl
  refine @SampleRule.mono _ _ _ _ _ h ?_
  unfold HsN
  have : Q n 6 ≤ Q n 16 := Q_mono n (by norm_num)
  norm_num
  omega

/-- `ExF` with the two homogeneous rules. -/
abbrev EF3 (a d z1 z2 zb m0 h z db dw ρ q iR iT : ℝ) : ℝ :=
  ExF a d z1 z2 zb (homK a d 16 / homL a d 16) (1 / homL a d 16) (1 / homL a d 16)
    (homK a d 6 / homL a d 6) (1 / homL a d 6) (1 / homL a d 6) m0 h z db dw ρ q iR iT

/-- The sign conditions of one phase-3 step. -/
def Good3 (a d z1 z2 zb : ℝ) : Prop :=
  0 ≤ d ∧ 0 ≤ a - 1 - d ∧ 0 < a - 1 ∧ 0 ≤ zb ∧
    0 < EF3 a d z1 z2 zb 0 0 1 0 0 0 0 0 0 ∧ 0 ≤ EF3 a d z1 z2 zb 0 0 0 1 0 0 0 0 0 ∧
    0 ≤ EF3 a d z1 z2 zb 0 0 0 0 1 0 0 0 0 ∧ 0 ≤ EF3 a d z1 z2 zb 0 0 0 0 0 0 1 0 0 ∧
    0 ≤ EF3 a d z1 z2 zb 0 0 0 0 0 0 0 1 0 ∧ 0 ≤ EF3 a d z1 z2 zb 0 0 0 0 0 0 0 0 1 ∧
    d < a - 1 ∧ a - 1 ≤ 2 * d ∧ homK a d 6 / homL a d 6 ≤ 1 ∧
    homK a d 6 / homL a d 6 + 1 / homL a d 6 ≤ 1

/-- Heights for one phase-3 step. -/
lemma heights4' (n j : ℕ) :
    Q n (2 * j + 6) ≤ (HsN n * Q n (3 * j + 7)) ^ 16 ∧
      Q n (3 * j + 7) ≤ (HsN n * Q n (3 * j + 7)) ^ 16 ∧
      j + 3 ≤ (HsN n * Q n (3 * j + 7)) ^ 16 ∧ 1 ≤ Q n (3 * j + 7) ∧
      36 * ((HsN n * Q n (3 * j + 7)) ^ 16) ^ 6 ≤ Q (n + 4) j := by
  set Y := Q n (3 * j + 7) with hY
  set X := Q n (16 * j + 90) with hX
  set H := HsN n with hH
  have hYX : Y ≤ X := Q_mono n (by omega)
  have hX40 : 40 ≤ X := by have := Q_ge n (16 * j + 90); omega
  have hY1 : 1 ≤ Y := by have := Q_ge n (3 * j + 7); omega
  have hYj : j + 3 ≤ Y := by have := Q_ge n (3 * j + 7); omega
  have h26 : Q n (2 * j + 6) ≤ Y := Q_mono n (by omega)
  have hH1 : 1 ≤ H := HsN_pos n
  have hHX : H ≤ 32 * X := by
    have : Q n 16 ≤ X := Q_mono n (by omega)
    rw [hH]; unfold HsN; omega
  have hYP : Y ≤ (H * Y) ^ 16 :=
    (Nat.le_mul_of_pos_left Y (by omega)).trans (Nat.le_self_pow (by norm_num) _)
  refine ⟨h26.trans hYP, hYP, hYj.trans hYP, hY1, ?_⟩
  have h1 : H * Y ≤ X ^ 3 := by
    calc H * Y ≤ (32 * X) * X := Nat.mul_le_mul hHX hYX
      _ ≤ X * X * X := by nlinarith
      _ = X ^ 3 := by ring
  have h2 : ((H * Y) ^ 16) ^ 6 ≤ X ^ 288 := by
    calc ((H * Y) ^ 16) ^ 6 ≤ ((X ^ 3) ^ 16) ^ 6 :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left h1 _) _
      _ = X ^ 288 := by ring
  have hX1 : 1 ≤ X := by omega
  calc 36 * ((H * Y) ^ 16) ^ 6 ≤ X * X ^ 288 := Nat.mul_le_mul (by omega) h2
    _ = X ^ 289 := by ring
    _ ≤ X ^ 2401 := Nat.pow_le_pow_right hX1 (by omega)
    _ ≤ Q (n + 4) j := Q_four_ge n j

lemma big_K3 {n j K : ℕ} (hK : 2 ≤ K)
    (h : 36 * ((HsN n * Q n (3 * j + 7)) ^ 16) ^ 6 ≤ Q (n + 4) j) :
    36 * (2 * K ^ 2) * ((HsN n * Q n (3 * j + 7)) ^ 16) ^ 6 ≤ Q (n + 4) j * K ^ 3 := by
  set X := ((HsN n * Q n (3 * j + 7)) ^ 16) ^ 6
  calc 36 * (2 * K ^ 2) * X = (2 * K ^ 2) * (36 * X) := by ring
    _ ≤ (2 * K ^ 2) * Q (n + 4) j := Nat.mul_le_mul_left _ h
    _ = K ^ 2 * (2 * Q (n + 4) j) := by ring
    _ ≤ K ^ 2 * (K * Q (n + 4) j) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK)
    _ = Q (n + 4) j * K ^ 3 := by ring

/-- The two-copy step provides the bound on `z_s` needed by the minimising corner. -/
theorem zprov3_of {α ω : Type} [DecidableEq α] [DecidableEq ω] {μ : FinDist α} {W : α → ω}
    {A D : α → ℝ} {φ : ℝ × ω → ℝ} (hφ : ∀ x ∈ μ.s, A x = φ (D x, W x))
    {n j : ℕ} {m : ℝ} {J0 : Finset ℚ} (hJ0 : J0.card ≤ j + 1)
    {P C0 Lh Hmax : ℕ} (hP : (HsN n * Q n (3 * j + 7)) ^ 16 ≤ P)
    (hC0 : 3 * P * (HsN n * Q n (3 * j + 7)) ^ 16 * P * (2 * Lh * P) ≤ C0)
    (hHmax : 2 * P * Q n (3 * j + 7) ≤ Hmax) (hPH : P ≤ Hmax)
    (hadm : ∀ t : ℚ, ht t ≤ Hmax → t ∉ J0 → μ.Hc (Pt A D t) W ≤ m)
    {a d z1 z2 zb : ℝ} (hO : Out n a d) (hB : ClaimB n z1 z2 zb) (hC : ClaimC n a d)
    (hG : Good3 a d z1 z2 zb) {Z1 Z2 τ : ℝ}
    (hZ1 : Z1 * EF3 a d z1 z2 zb 0 0 1 0 0 0 0 0 0 = -EF3 a d z1 z2 zb 1 0 0 0 0 0 0 0 0)
    (hZ2 : Z2 * EF3 a d z1 z2 zb 0 0 1 0 0 0 0 0 0 = EF3 a d z1 z2 zb 0 1 0 0 0 0 0 0 0)
    (hτ : τ * EF3 a d z1 z2 zb 0 0 1 0 0 0 0 0 0 = EF3 a d z1 z2 zb 0 0 0 0 0 1 0 0 0) :
    ZProv μ W A D J0 m P C0 Lh Z1 Z2 τ := by
  obtain ⟨hd0, had, ha1, hzb, hAz, hAb, hAw, hAq, hAR, hAT, hlt, h2d, hak, hakc⟩ := hG
  intro w c b ρ hw hb hc hwJ hbJ hcJ hwb hwc hmin l hl0 hlh s hs hs0 hs1
  have hlam0 : l * (1 + 1 / s) ≠ 0 := mul_ne_zero hl0 (one_add_inv_ne hs0 hs1)
  have hl := ht_lam hlh hs hs0
  have hxb := hadm b (hb.trans hPH) hbJ
  have hxw := hadm w (hw.trans hPH) hwJ
  obtain ⟨q, iR, iT, hq, hR, hT, hE⟩ := pairJ_graph hφ (JJ := 3 * j + 7) le_rfl hJ0 (Hs := HsN n)
    (Kw := P) (Kl := 2 * Lh * P) (HsN_pos n) hHmax hadm w b (l * (1 + 1 / s)) hw hb hl hwb
    hlam0 hxw (ρ := ρ)
    (fun t g ht1 hg1 htJ hgJ hbg hbt => hmin t g (ht1.trans hC0) (hg1.trans hP) htJ hgJ hbg hbt)
    hO hB hC (srN hO hd0 hlt h2d) (srK hO hd0 hlt h2d) hd0 had ha1 hak hakc hzb
  have hS := exf_solve hE (by linarith) hq hR hT hAw hAq hAR hAT
  have e3 := Hc_of_sameLaw (law_23 μ W A D (w := w) (b := b)
    (fun z => (Pt A D w z.1 + ((l * (1 + 1 / s) : ℚ) : ℝ) * D z.2, W z.1)))
  rw [e3]
  have key : EF3 a d z1 z2 zb 0 0 1 0 0 0 0 0 0 * (Z1 * m - Z2 * μ.Hc D W - τ * ρ) =
      -EF3 a d z1 z2 zb 1 0 0 0 0 0 0 0 0 * m - EF3 a d z1 z2 zb 0 1 0 0 0 0 0 0 0 * μ.Hc D W -
        EF3 a d z1 z2 zb 0 0 0 0 0 1 0 0 0 * ρ := by
    linear_combination m * hZ1 - μ.Hc D W * hZ2 - ρ * hτ
  refine le_of_mul_le_mul_left ?_ hAz
  rw [key]
  have hdb : 0 ≤ m - μ.Hc (Pt A D b) W := by linarith
  nlinarith [mul_nonneg hAb hdb]

/-- The new claim (B). -/
theorem claimB_step3 {n : ℕ} {a d z1 z2 zb z1' z2' zb' : ℝ} (hO : Out n a d)
    (hB : ClaimB n z1 z2 zb) (hC : ClaimC n a d) (hG : Good3 a d z1 z2 zb)
    (h1 : -EF3 a d z1 z2 zb 1 0 0 0 0 0 0 0 0 ≤ z1' * EF3 a d z1 z2 zb 0 0 1 0 0 0 0 0 0)
    (h2 : z2' * EF3 a d z1 z2 zb 0 0 1 0 0 0 0 0 0 ≤ EF3 a d z1 z2 zb 0 1 0 0 0 0 0 0 0)
    (h3 : zb' * EF3 a d z1 z2 zb 0 0 1 0 0 0 0 0 0 ≤ EF3 a d z1 z2 zb 0 0 0 1 0 0 0 0 0) :
    ClaimB (n + 4) z1' z2' zb' := by
  obtain ⟨hd0, had, ha1, hzb, hAz, hAb, hAw, hAq, hAR, hAT, hlt, h2d, hak, hakc⟩ := hG
  intro K hK α ω _ _ μ W A D j m hg hcap w b lam hw hb hl hwb hl0 hxw hxb
  obtain ⟨φ, hφ⟩ := hg
  obtain ⟨J, hJ, hcJ⟩ := hcap
  obtain ⟨hPQ, hQP, hjP, hQ1, hbig⟩ := heights4' n j
  set G := (HsN n * Q n (3 * j + 7)) ^ 16 with hGdef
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
    (by omega) (Hs := HsN n) (Kw := K) (Kl := K) (Hmax := Hmax) (HsN_pos n) hHmax hadm w b lam
    hw hb hl hwb hl0 hxw (ρ := 0)
    (fun t g ht1 hg1 htJ hgJ _ _ => two_pair_cap b t g (hadm t (ht1.trans hT3) htJ)
      (hadm g (hg1.trans hGH) hgJ))
    hO hB hC (srN hO hd0 hlt h2d) (srK hO hd0 hlt h2d) hd0 had ha1 hak hakc hzb
  have hS := exf_solve hE (by linarith) hq hR hT hAw hAq hAR hAT
  have hm : 0 ≤ m := (μ.Hc_nonneg _ _).trans hxw
  have hh : 0 ≤ μ.Hc D W := μ.Hc_nonneg _ _
  have hdb : 0 ≤ m - μ.Hc (Pt A D b) W := by linarith
  have p1 := mul_le_mul_of_nonneg_right h1 hm
  have p2 := mul_le_mul_of_nonneg_right h2 hh
  have p3 := mul_le_mul_of_nonneg_right h3 hdb
  refine le_of_mul_le_mul_left ?_ hAz
  linear_combination hS + p1 + p2 + p3

section corner3
variable {n : ℕ} {a d z1 z2 zb Ds E a' d' Z1 Z2 τ : ℝ} (hO : Out n a d) (hB : ClaimB n z1 z2 zb)
  (hC : ClaimC n a d) (hG : Good3 a d z1 z2 zb)
  (hZ1 : Z1 * EF3 a d z1 z2 zb 0 0 1 0 0 0 0 0 0 = -EF3 a d z1 z2 zb 1 0 0 0 0 0 0 0 0)
  (hZ2 : Z2 * EF3 a d z1 z2 zb 0 0 1 0 0 0 0 0 0 = EF3 a d z1 z2 zb 0 1 0 0 0 0 0 0 0)
  (hτ : τ * EF3 a d z1 z2 zb 0 0 1 0 0 0 0 0 0 = EF3 a d z1 z2 zb 0 0 0 0 0 1 0 0 0)
  (h1 : Row1 n Ds E) (hE : 0 ≤ E) (hk1 : 0 < Ds - E - 1)
  (ha : 1 + Ds + 2 * E + Ds * Z1 ≤ (a' - 1) * (Ds - E - 1))
  (hd : d' * (Ds - E - 1) ≤ (Ds - E - 1) + (Ds * Z2 + 3 * E + 2))

include hO hB hC hG hZ1 hZ2 hτ h1 hE hk1 ha hd

/-- Everything the corner needs, for a graph with caps up to `Hmax ≥ 36 Lh P⁶`. -/
lemma corner_inputs3 {α ω : Type} [DecidableEq α] [DecidableEq ω] {μ : FinDist α} {W : α → ω}
    {A D : α → ℝ} {φ : ℝ × ω → ℝ} (hφ : ∀ x ∈ μ.s, A x = φ (D x, W x)) {j : ℕ} {m : ℝ}
    {J : Finset ℚ} (hJ : J.card ≤ j) {Lh Hmax : ℕ} (hL : 1 ≤ Lh)
    (hH : 36 * Lh * ((HsN n * Q n (3 * j + 7)) ^ 16) ^ 6 ≤ Hmax)
    (hadm : ∀ t : ℚ, ht t ≤ Hmax → t ∉ J → μ.Hc (Pt A D t) W ≤ m) (hm : 0 ≤ m) :
    ∀ {R : Prop},
      (∀ (P C0 : ℕ), Q n (2 * j + 6) ≤ P → 2 * P * P ≤ Hmax → 3 * P ^ 3 * (2 * Lh * P) ≤ C0 →
        3 * C0 * P ^ 2 ≤ Hmax → P ≤ Hmax → P ≤ C0 → j + 3 ≤ P → C0 = 6 * Lh * P ^ 4 →
        P = (HsN n * Q n (3 * j + 7)) ^ 16 → ZProv μ W A D (insert 0 J) m P C0 Lh Z1 Z2 τ → R) → R := by
  intro R k
  obtain ⟨hPQ, hQP, hjP, hQ1, hbig⟩ := heights4' n j
  set P := (HsN n * Q n (3 * j + 7)) ^ 16 with hPdef
  have hP1 : 1 ≤ P := by omega
  obtain ⟨hH1, hH2, hH3, hH4, hPC, hC0, -⟩ := corner_nat hP1 hL hH
  have hJ0 : (insert 0 J).card ≤ j + 1 := (Finset.card_insert_le _ _).trans (by omega)
  have hadm0 : ∀ t : ℚ, ht t ≤ Hmax → t ∉ insert 0 J → μ.Hc (Pt A D t) W ≤ m :=
    fun t h1 h2 => hadm t h1 (fun h => h2 (Finset.mem_insert_of_mem h))
  have hHmax : 2 * P * Q n (3 * j + 7) ≤ Hmax :=
    (Nat.mul_le_mul_left _ hQP).trans hH1
  exact k P (6 * Lh * P ^ 4) hPQ hH1 hH2 hH3 hH4 hPC hjP rfl rfl
    (zprov3_of hφ hJ0 le_rfl hC0 hHmax hH4 hadm0 hO hB hC hG hZ1 hZ2 hτ)

/-- The new scalar output. -/
theorem out_step3 (hτ1 : Ds - E ≤ Ds * τ) : Out (n + 4) a' d' := by
  classical
  intro α ω _ μ W A D j m hg hcap
  obtain ⟨φ, hφ⟩ := hg
  have hm : 0 ≤ m := hcap.m_nonneg (by have := Q_ge (n + 4) j; omega)
  obtain ⟨J, hJ, hcJ⟩ := hcap
  obtain ⟨-, -, -, -, hbig⟩ := heights4' n j
  have hadm : ∀ t : ℚ, ht t ≤ Q (n + 4) j → t ∉ J → μ.Hc (Pt A D t) W ≤ m :=
    fun t h1 h2 => hcJ t (mem_Qset.2 h1) h2
  have hJ0 : (insert 0 J).card ≤ j + 1 := (Finset.card_insert_le _ _).trans (by omega)
  refine corner_inputs3 hO hB hC hG hZ1 hZ2 hτ h1 hE hk1 ha hd hφ hJ le_rfl (by omega) hadm hm
    (fun P C0 hPQ hH1 hH2 hH3 hH4 hPC hjP _ _ hZP => ?_)
  exact out_graph hφ hJ0 hPQ hH1 hH2 hH3 hH4 hPC hjP
    (fun t h1 h2 => hadm t h1 (fun h => h2 (Finset.mem_insert_of_mem h))) h1 hE hk1 hZP ha hd hm
    le_rfl hτ1

/-- The new observation. -/
theorem obs_step3 (hτ1 : Ds - E ≤ Ds * τ) : Obs (n + 4) a' d' := by
  intro K hK α ω _ _ μ W A D j m hg hcap xA
  obtain ⟨φ, hφ⟩ := hg
  have hK3 : 1 ≤ K ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hm : 0 ≤ m := hcap.m_nonneg (by have := Q_ge (n + 4) j; nlinarith)
  obtain ⟨J, hJ, hcJ⟩ := hcap
  obtain ⟨-, -, -, -, hbig⟩ := heights4' n j
  have hadm : ∀ t : ℚ, ht t ≤ Q (n + 4) j * K ^ 3 → t ∉ J → μ.Hc (Pt A D t) W ≤ m :=
    fun t h1 h2 => hcJ t (mem_Qset.2 h1) h2
  have hJ0 : (insert 0 J).card ≤ j + 1 := (Finset.card_insert_le _ _).trans (by omega)
  have h0J : (0 : ℚ) ∈ insert 0 J := Finset.mem_insert_self _ _
  refine corner_inputs3 hO hB hC hG hZ1 hZ2 hτ h1 hE hk1 ha hd hφ hJ (Lh := 2 * K ^ 2)
    (by nlinarith) (big_K3 hK hbig) hadm hm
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
theorem claimC_step3 (hτ6 : 6 * (Ds - E - 1) + 1 ≤ Ds * τ) : ClaimC (n + 4) a' d' := by
  intro K hK α ω _ _ μ W A D j m hg hcap
  obtain ⟨φ, hφ⟩ := hg
  have hK3 : 1 ≤ K ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hm : 0 ≤ m := hcap.m_nonneg (by have := Q_ge (n + 4) j; nlinarith)
  obtain ⟨J, hJ, hcJ⟩ := hcap
  obtain ⟨-, -, -, -, hbig⟩ := heights4' n j
  have hadm : ∀ t : ℚ, ht t ≤ Q (n + 4) j * K ^ 3 → t ∉ J → μ.Hc (Pt A D t) W ≤ m :=
    fun t h1 h2 => hcJ t (mem_Qset.2 h1) h2
  have hJ0 : (insert 0 J).card ≤ j + 1 := (Finset.card_insert_le _ _).trans (by omega)
  have h0J : (0 : ℚ) ∈ insert 0 J := Finset.mem_insert_self _ _
  refine corner_inputs3 hO hB hC hG hZ1 hZ2 hτ h1 hE hk1 ha hd hφ hJ (Lh := 2 * K ^ 2)
    (by nlinarith) (big_K3 hK hbig) hadm hm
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

end corner3

/-- **One phase-3 step** (homogeneous rules (16, 6)), level `n` to `n + 4`. -/
theorem claims3_step {n : ℕ} {a d z1 z2 zb Ds E f2 g2 r2 : ℝ}
    (h : Claims2 n a d z1 z2 zb Ds E f2 g2 r2) (hG : Good3 a d z1 z2 zb)
    {Z1 Z2 τ a' d' z1' z2' zb' Ds' E' f2' g2' r2' : ℝ}
    (hZ1 : Z1 * EF3 a d z1 z2 zb 0 0 1 0 0 0 0 0 0 = -EF3 a d z1 z2 zb 1 0 0 0 0 0 0 0 0)
    (hZ2 : Z2 * EF3 a d z1 z2 zb 0 0 1 0 0 0 0 0 0 = EF3 a d z1 z2 zb 0 1 0 0 0 0 0 0 0)
    (hτ : τ * EF3 a d z1 z2 zb 0 0 1 0 0 0 0 0 0 = EF3 a d z1 z2 zb 0 0 0 0 0 1 0 0 0)
    (hE : 0 ≤ E) (hk1 : 0 < Ds - E - 1) (hD : 0 ≤ Ds) (hk2 : 0 < f2 - g2 - 1) (hf2 : 0 ≤ f2)
    (ha : 1 + Ds + 2 * E + Ds * Z1 ≤ (a' - 1) * (Ds - E - 1))
    (hd : d' * (Ds - E - 1) ≤ (Ds - E - 1) + (Ds * Z2 + 3 * E + 2))
    (hτ1 : Ds - E ≤ Ds * τ) (hτ6 : 6 * (Ds - E - 1) + 1 ≤ Ds * τ)
    (hb1 : -EF3 a d z1 z2 zb 1 0 0 0 0 0 0 0 0 ≤ z1' * EF3 a d z1 z2 zb 0 0 1 0 0 0 0 0 0)
    (hb2 : z2' * EF3 a d z1 z2 zb 0 0 1 0 0 0 0 0 0 ≤ EF3 a d z1 z2 zb 0 1 0 0 0 0 0 0 0)
    (hb3 : zb' * EF3 a d z1 z2 zb 0 0 1 0 0 0 0 0 0 ≤ EF3 a d z1 z2 zb 0 0 0 1 0 0 0 0 0)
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
  refine ⟨out_step3 hO hB hC hG hZ1 hZ2 hτ h1 hE hk1 ha hd hτ1,
    obs_step3 hO hB hC hG hZ1 hZ2 hτ h1 hE hk1 ha hd hτ1,
    claimB_step3 hO hB hC hG hb1 hb2 hb3,
    claimC_step3 hO hB hC hG hZ1 hZ2 hτ h1 hE hk1 ha hd hτ6,
    Row1.mono (row1_step hOb h1 h2 hk1 hk2 hf2 r1f r1g) (by omega),
    Row2.mono (row2_step hOb h1 h2 hk2 hk1 hf2 hD r2f r2g r2r) (by omega)⟩

end AK
