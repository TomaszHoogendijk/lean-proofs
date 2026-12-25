import ArithmeticKakeya.PartB
import ArithmeticKakeya.PartAFinal

/-!
# The finite phase-2 bound, final form: `H(X - Y) ≤ 1.672398086 · max_r H(X + rY)`

Part I §§5–8 with the finite sample rules (40, 15) on top of Masumoto's Part A.
The slope set is `R = {(M+1+t)⁻¹ - 1 : ht t ≤ M}` with `M = Q₉₃(0)`.
-/

noncomputable section

namespace AK
open KT KT.FinDist AK.Num

/-- The height bound of the final slope set. -/
irreducible_def Mfin : ℕ := Q 93 0

/-- **Finite bound.** For every finitely supported joint law of real `X, Y`,
`H(X - Y) ≤ 1.672398086 · max_{ht t ≤ M} H(X + ((M+1+t)⁻¹ - 1) Y)`, `M = Q₉₃(0)`. -/
theorem kakeya_finite {α : Type} (μ : FinDist α) (X Y : α → ℝ) (m : ℝ)
    (hm : ∀ t ∈ Qset Mfin, μ.H (fun x => X x + ((1 / (Mfin + 1 + t) - 1 : ℚ) : ℝ) * Y x) ≤ m) :
    μ.H (fun x => X x - Y x) ≤ 1672398086 / 10 ^ 9 * m := by
  set M := Mfin
  set D : α → ℝ := fun x => X x - Y x
  set A : α → ℝ := fun x => Y x + ((M : ℝ) + 1) * D x
  have hcap : Cap μ (fun _ => ()) A D (Q 93 0) 0 m := by
    rw [← Mfin_def]
    refine ⟨∅, by simp, fun t ht _ => ?_⟩
    rw [Hc_unit]
    have htM : |(t : ℝ)| ≤ M := (abs_le_ht t).trans (by exact_mod_cast mem_Qset.1 ht)
    have hpos : 0 < (M : ℝ) + 1 + t := by
      have := neg_abs_le (t : ℝ); linarith
    have e : Pt A D t = fun x => ((M : ℝ) + 1 + t) *
        (X x + ((1 / (M + 1 + t) - 1 : ℚ) : ℝ) * Y x) := by
      funext x; simp only [Pt, A, D]; push_cast; field_simp; ring
    rw [e, H_smul _ _ hpos.ne']
    exact hm t ht
  have hout := out_any partB_out μ (fun _ => ()) A D 0 m hcap
  rw [Hc_unit] at hout
  have hd : (0 : ℝ) < (state2 12).d := by
    have : (0 : ℚ) < (state2 12).d := by decide +kernel
    exact_mod_cast this
  have hm0 : 0 ≤ m := (μ.H_nonneg _).trans (hm 0 (mem_Qset.2 (by
    simp only [ht, Rat.num_zero, Int.natAbs_zero, Rat.den_zero]
    have : 0 < M := by rw [show M = Mfin from rfl, Mfin_def]; exact Q_pos 93 0
    omega)))
  have hr := partB_ratio
  rw [div_lt_iff₀ hd] at hr
  have h1 : μ.H D ≤ ((state2 12).a - 1) / (state2 12).d * m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]; linarith
  have h2 : ((state2 12).a - 1 : ℝ) / (state2 12).d ≤ 1672398086 / 10 ^ 9 := by
    rw [div_le_iff₀ hd]; linarith
  calc μ.H D ≤ _ := h1
    _ ≤ 1672398086 / 10 ^ 9 * m := mul_le_mul_of_nonneg_right h2 hm0

end AK
