import ArithmeticKakeya.PartD
import ArithmeticKakeya.HomFinal

/-!
# The nested bound, final form: `H(X - Y) ≤ 1.67236638 · max_r H(X + rY)`

Part I §§5–8 with the two nested sample rules (N7) of Part II (n = 16, 6) on top of
Masumoto's Part A. The slope set is `R = {(M+1+t)⁻¹ - 1 : ht t ≤ M}` with `M = Q₉₆(0)`.
The exact final ratio is `22921906664994790213414884493505 / 13706270917559698560395302587909`
(≈ 1.6723663791).
-/

noncomputable section

namespace AK
open KT KT.FinDist AK.Num

irreducible_def Mnest : ℕ := Q 96 0

/-- **Bound 1.67236638.** For every finitely supported joint law of real `X, Y`,
`H(X - Y) ≤ 1.67236638 · max_{ht t ≤ M} H(X + ((M+1+t)⁻¹ - 1) Y)`, `M = Q₉₆(0)`. -/
theorem kakeya_nested {α : Type} (μ : FinDist α) (X Y : α → ℝ) (m : ℝ)
    (hm : ∀ t ∈ Qset Mnest, μ.H (fun x => X x + ((1 / (Mnest + 1 + t) - 1 : ℚ) : ℝ) * Y x) ≤ m) :
    μ.H (fun x => X x - Y x) ≤ 167236638 / 10 ^ 8 * m := by
  set M := Mnest
  set D : α → ℝ := fun x => X x - Y x
  set A : α → ℝ := fun x => Y x + ((M : ℝ) + 1) * D x
  have hcap : Cap μ (fun _ => ()) A D (Q 96 0) 0 m := by
    rw [← Mnest_def]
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
  have hout := out_any partD_out μ (fun _ => ()) A D 0 m hcap
  rw [Hc_unit] at hout
  have hd : (0 : ℝ) < (state4 12).d := by
    have : (0 : ℚ) < (state4 12).d := by decide +kernel
    exact_mod_cast this
  have hm0 : 0 ≤ m := (μ.H_nonneg _).trans (hm 0 (mem_Qset.2 (by
    simp only [ht, Rat.num_zero, Int.natAbs_zero, Rat.den_zero]
    have : 0 < M := by rw [show M = Mnest from rfl, Mnest_def]; exact Q_pos 96 0
    omega)))
  have hr := partD_ratio
  rw [div_lt_iff₀ hd] at hr
  have h1 : μ.H D ≤ ((state4 12).a - 1) / (state4 12).d * m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]; linarith
  have h2 : ((state4 12).a - 1 : ℝ) / (state4 12).d ≤ 167236638 / 10 ^ 8 := by
    rw [div_le_iff₀ hd]; linarith
  calc μ.H D ≤ _ := h1
    _ ≤ 167236638 / 10 ^ 8 * m := mul_le_mul_of_nonneg_right h2 hm0

end AK
