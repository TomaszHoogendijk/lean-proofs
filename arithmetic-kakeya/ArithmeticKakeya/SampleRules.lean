import ArithmeticKakeya.SamplesC
import ArithmeticKakeya.Defs2

/-!
# The two sample rules (D) used here: no samples, and the finite rule (13)
-/

open Finset Function

noncomputable section

namespace AK
open KT KT.FinDist

theorem sampleRule_zero : SampleRule 0 0 0 1 := by
  intro α ω _ μ W Q Y
  refine ⟨1, one_ne_zero, by simp [ht], ?_⟩
  simp only [zero_mul, sub_zero, add_zero]
  exact μ.Ic_nonneg _ _ _

theorem sampleRule_fin (n : ℕ) (hn : 1 ≤ n) :
    SampleRule ((n : ℝ) / (n * (n + 1) / 2)) (1 / (n * (n + 1) / 2)) 0 n := by
  intro α ω _ μ W Q Y
  classical
  set T : Finset ℤ := (Finset.Icc (-(n : ℤ)) n).erase 0 with hT
  have hne : T.Nonempty := ⟨1, by simp [hT]; omega⟩
  obtain ⟨η, hηT, hmax⟩ := T.exists_max_image
    (fun c : ℤ => μ.Ic Q (fun x => Y x + (c : ℝ) * Q x) W) hne
  simp only [hT, Finset.mem_erase, Finset.mem_Icc] at hηT
  obtain ⟨hη0, hη1, hη2⟩ := hηT
  have hs := sample_lemmaC μ Q Y W n hn (μ.Ic Q (fun x => Y x + (η : ℝ) * Q x) W)
    (fun c hc0 hcn => hmax c (by
      simp only [hT, Finset.mem_erase, Finset.mem_Icc]
      exact ⟨hc0, (abs_le.1 hcn).1, (abs_le.1 hcn).2⟩))
  refine ⟨(η : ℚ), by exact_mod_cast hη0, ?_, ?_⟩
  · rw [ht_intCast]; omega
  · have hC : (0 : ℝ) < n * (n + 1) / 2 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      positivity
    have e : ((η : ℚ) : ℝ) = (η : ℝ) := by push_cast; rfl
    rw [e]
    rw [show (n : ℝ) / (n * (n + 1) / 2) * μ.Ic Q Y W - 1 / (n * (n + 1) / 2) * μ.Hc Y W +
      0 * μ.Hc Q W = ((n : ℝ) * μ.Ic Q Y W - μ.Hc Y W) / (n * (n + 1) / 2) by field_simp; ring]
    rw [div_le_iff₀ hC]
    linarith

end AK
