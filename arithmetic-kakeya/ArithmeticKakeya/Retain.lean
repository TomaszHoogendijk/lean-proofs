import ArithmeticKakeya.PairR
import ArithmeticKakeya.Shift

/-!
# The retain instruction (Part III §4, Part IV §4)
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace AK
open KT KT.FinDist

/-- **retain**: from claim (C5) `(sm, su, sw)`, **p** (`p h ≤ m`), **D** `(aD, fD)` and a
sample rule at the standard height, a new **Z** (Part III §4). -/
theorem zc_retain {n : ℕ} (hn : 48 ≤ n) {sm su sw p aD fD an bn cn z1' z2' zb' : ℝ}
    (hR : RetC n sm su sw) (hO : Out n 2 p) (hD : DC n aD fD) (hSn : SampleRule an bn cn (HsN n))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hAz : 0 < ShE sm su sw 2 p an bn cn aD fD 0 0 1 0 0 0 0 0 0)
    (hAw : 0 ≤ ShE sm su sw 2 p an bn cn aD fD 0 0 0 0 1 0 0 0 0)
    (hAq : 0 ≤ ShE sm su sw 2 p an bn cn aD fD 0 0 0 0 0 0 1 0 0)
    (hAR : 0 ≤ ShE sm su sw 2 p an bn cn aD fD 0 0 0 0 0 0 0 1 0)
    (hAT : 0 ≤ ShE sm su sw 2 p an bn cn aD fD 0 0 0 0 0 0 0 0 1)
    (hτ : 5 / 2 * ShE sm su sw 2 p an bn cn aD fD 0 0 1 0 0 0 0 0 0 ≤
      ShE sm su sw 2 p an bn cn aD fD 0 0 0 0 0 1 0 0 0)
    (h1 : -ShE sm su sw 2 p an bn cn aD fD 1 0 0 0 0 0 0 0 0 ≤
      z1' * ShE sm su sw 2 p an bn cn aD fD 0 0 1 0 0 0 0 0 0)
    (h2 : z2' * ShE sm su sw 2 p an bn cn aD fD 0 0 1 0 0 0 0 0 0 ≤
      ShE sm su sw 2 p an bn cn aD fD 0 1 0 0 0 0 0 0 0)
    (h3 : zb' * ShE sm su sw 2 p an bn cn aD fD 0 0 1 0 0 0 0 0 0 ≤
      ShE sm su sw 2 p an bn cn aD fD 0 0 0 1 0 0 0 0 0) :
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
  obtain ⟨q, iR, iT, hq, hR, hT, hE⟩ := pairR_graph hφ (JJ := 3 * j + 7) le_rfl (J0 := J)
    (by omega) (Hs := HsN n) (Kw := Kw) (Kl := Kl) (Hmax := Hmax) (HsN_pos n) hHmax hadm w b lam
    hw hb hl hwb hl0 hxw (ρ := ρ)
    (fun t g ht1 hg1 htJ hgJ hbg hbt => hpair t g (ht1.trans hT3) (hg1.trans hGQ) htJ hgJ hbg hbt)
    hO hD hR hSn hp0 (by linarith) (by norm_num)
  have hm : 0 ≤ m := (μ.Hc_nonneg _ _).trans hxw
  have hh : 0 ≤ μ.Hc D W := μ.Hc_nonneg _ _
  have hdb : 0 ≤ m - μ.Hc (Pt A D b) W := by linarith
  have hdw : 0 ≤ m - μ.Hc (Pt A D w) W := by linarith
  exact lin9_solve (ShE_lin _ _ _ _ _ _ _ _ _ _) hE hm hh hdb hdw hρ hq hR hT hAz hAw hAq hAR hAT
    hτ h1 h2 h3

end AK
