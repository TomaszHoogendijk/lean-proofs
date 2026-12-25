import ArithmeticKakeya.PairD
import ArithmeticKakeya.ZC

/-!
# The instruction **shift** (Part IV §4, Part V §4): a new **Z** from **A**, **p**, **D**
and a sample rule. The output coefficients are read off the linear form `ShE`.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace AK
open KT KT.FinDist

/-- A linear form in the nine quantities of a two-copy step. -/
def Lin9 (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ m0 h z db dw ρ q iR iT, F m0 h z db dw ρ q iR iT =
    m0 * F 1 0 0 0 0 0 0 0 0 + h * F 0 1 0 0 0 0 0 0 0 + z * F 0 0 1 0 0 0 0 0 0 +
    db * F 0 0 0 1 0 0 0 0 0 + dw * F 0 0 0 0 1 0 0 0 0 + ρ * F 0 0 0 0 0 1 0 0 0 +
    q * F 0 0 0 0 0 0 1 0 0 + iR * F 0 0 0 0 0 0 0 1 0 + iT * F 0 0 0 0 0 0 0 0 1

/-- Solving `F ≤ 0` for `z` (as in (I)–(J) of Part I). -/
lemma lin9_solve {F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (hF : Lin9 F)
    {m0 h z db dw ρ q iR iT z1' z2' zb' : ℝ} (hE : F m0 h z db dw ρ q iR iT ≤ 0)
    (hm0 : 0 ≤ m0) (hh : 0 ≤ h) (hdb : 0 ≤ db) (hdw : 0 ≤ dw) (hρ : 0 ≤ ρ) (hq : 0 ≤ q)
    (hR : 0 ≤ iR) (hT : 0 ≤ iT)
    (hAz : 0 < F 0 0 1 0 0 0 0 0 0) (hAw : 0 ≤ F 0 0 0 0 1 0 0 0 0)
    (hAq : 0 ≤ F 0 0 0 0 0 0 1 0 0) (hAR : 0 ≤ F 0 0 0 0 0 0 0 1 0)
    (hAT : 0 ≤ F 0 0 0 0 0 0 0 0 1) (hτ : 5 / 2 * F 0 0 1 0 0 0 0 0 0 ≤ F 0 0 0 0 0 1 0 0 0)
    (h1 : -F 1 0 0 0 0 0 0 0 0 ≤ z1' * F 0 0 1 0 0 0 0 0 0)
    (h2 : z2' * F 0 0 1 0 0 0 0 0 0 ≤ F 0 1 0 0 0 0 0 0 0)
    (h3 : zb' * F 0 0 1 0 0 0 0 0 0 ≤ F 0 0 0 1 0 0 0 0 0) :
    z ≤ z1' * m0 - z2' * h - zb' * db - 5 / 2 * ρ := by
  rw [hF] at hE
  have p1 := mul_le_mul_of_nonneg_right h1 hm0
  have p2 := mul_le_mul_of_nonneg_right h2 hh
  have p3 := mul_le_mul_of_nonneg_right h3 hdb
  have p4 := mul_le_mul_of_nonneg_right hτ hρ
  have p5 := mul_nonneg hdw hAw
  have p6 := mul_nonneg hq hAq
  have p7 := mul_nonneg hR hAR
  have p8 := mul_nonneg hT hAT
  refine le_of_mul_le_mul_left ?_ hAz
  nlinarith

lemma ShE_lin (sm su sw aO dO an bn cn aD fD : ℝ) :
    Lin9 (ShE sm su sw aO dO an bn cn aD fD) := by
  intro m0 h z db dw ρ q iR iT
  simp only [ShE]
  ring

/-- **shift**: from **A** `(a, d)` (its claim (C)), **p** (`p h ≤ m`), **D** `(aD, fD)` and a
sample rule at the standard height, a new **Z**. -/
theorem zc_shift {n : ℕ} (hn : 48 ≤ n) {a d p aD fD an bn cn z1' z2' zb' : ℝ}
    (hC : ClaimC n a d) (hO : Out n 2 p) (hD : DC n aD fD) (hSn : SampleRule an bn cn (HsN n))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hAz : 0 < ShE a d 0 2 p an bn cn aD fD 0 0 1 0 0 0 0 0 0)
    (hAw : 0 ≤ ShE a d 0 2 p an bn cn aD fD 0 0 0 0 1 0 0 0 0)
    (hAq : 0 ≤ ShE a d 0 2 p an bn cn aD fD 0 0 0 0 0 0 1 0 0)
    (hAR : 0 ≤ ShE a d 0 2 p an bn cn aD fD 0 0 0 0 0 0 0 1 0)
    (hAT : 0 ≤ ShE a d 0 2 p an bn cn aD fD 0 0 0 0 0 0 0 0 1)
    (hτ : 5 / 2 * ShE a d 0 2 p an bn cn aD fD 0 0 1 0 0 0 0 0 0 ≤
      ShE a d 0 2 p an bn cn aD fD 0 0 0 0 0 1 0 0 0)
    (h1 : -ShE a d 0 2 p an bn cn aD fD 1 0 0 0 0 0 0 0 0 ≤
      z1' * ShE a d 0 2 p an bn cn aD fD 0 0 1 0 0 0 0 0 0)
    (h2 : z2' * ShE a d 0 2 p an bn cn aD fD 0 0 1 0 0 0 0 0 0 ≤
      ShE a d 0 2 p an bn cn aD fD 0 1 0 0 0 0 0 0 0)
    (h3 : zb' * ShE a d 0 2 p an bn cn aD fD 0 0 1 0 0 0 0 0 0 ≤
      ShE a d 0 2 p an bn cn aD fD 0 0 0 1 0 0 0 0 0) :
    ZC (n + 4) z1' z2' zb' := by
  intro Kw hKw Kl hKl α ω _ _ μ W A D j m J hg hJ hadm w b lam hw hb hl hwb hl0 hxw hxb ρ hρ hpair
  obtain ⟨φ, hφ⟩ := hg
  obtain ⟨hPQ, hQP, hjP, hQ1, hbig⟩ := heights4' n j
  set G := (HsN n * Q n (3 * j + 7)) ^ 16 with hGdef
  set Hmax := Q (n + 4) j * Kw ^ 2 with hHmaxd
  have hG1 : 1 ≤ G := by omega
  have hG6 : G ≤ G ^ 6 := Nat.le_self_pow (by norm_num) G
  have hGQ : G ≤ Q (n + 4) j := by omega
  have hHmax : 2 * Kw * Q n (3 * j + 7) ≤ Hmax := by
    calc 2 * Kw * Q n (3 * j + 7) ≤ Kw * Kw * Q (n + 4) j :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hKw) (hQP.trans hGQ)
      _ = Hmax := by ring
  have hT3 : 3 * Kw * G * Kw * Kl ≤ 3 * Kw * Q (n + 4) j * Kw * Kl := by gcongr
  obtain ⟨q, iR, iT, hq, hR, hT, hE⟩ := pairD_graph hφ (JJ := 3 * j + 7) le_rfl (J0 := J)
    (by omega) (Hs := HsN n) (Kw := Kw) (Kl := Kl) (Hmax := Hmax) (HsN_pos n) hHmax hadm w b lam
    hw hb hl hwb hl0 hxw (ρ := ρ)
    (fun t g ht1 hg1 htJ hgJ hbg hbt => hpair t g (ht1.trans hT3) (hg1.trans hGQ) htJ hgJ hbg hbt)
    hO hD hC hSn hp0 (by linarith) (by norm_num)
  have hm : 0 ≤ m := (μ.Hc_nonneg _ _).trans hxw
  have hh : 0 ≤ μ.Hc D W := μ.Hc_nonneg _ _
  have hdb : 0 ≤ m - μ.Hc (Pt A D b) W := by linarith
  have hdw : 0 ≤ m - μ.Hc (Pt A D w) W := by linarith
  exact lin9_solve (ShE_lin _ _ _ _ _ _ _ _ _ _) hE hm hh hdb hdw hρ hq hR hT hAz hAw hAq hAR hAT
    hτ h1 h2 h3

end AK
