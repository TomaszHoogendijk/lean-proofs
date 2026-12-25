import ArithmeticKakeya.PartA
import ArithmeticKakeya.Table
import ArithmeticKakeya.CornerAlg

/-!
# Masumoto Part A, final form: `H(X - Y) ≤ 1.6724426310857480 · max_r H(X + rY)`

The slope set is `R = {(M+1+t)⁻¹ - 1 : ht t ≤ M}` with `M = Q₅₃(0)`; it does not depend on
the distribution. No independence is assumed.
-/

noncomputable section

namespace AK
open KT KT.FinDist AK.Num

/-- The output claim for any pair, not only graphs (table reduction, §1). -/
theorem out_any {n : ℕ} {a d : ℝ} (hO : Out n a d) {α ω : Type} [DecidableEq ω]
    (μ : FinDist α) (W : α → ω) (A D : α → ℝ) (j : ℕ) (m : ℝ)
    (hcap : Cap μ W A D (Q n j) j m) : d * μ.Hc D W ≤ (a - 1) * m := by
  classical
  set ν := tabSpace μ W A D
  obtain ⟨J, hJ, hc⟩ := hcap
  have hcap' : Cap ν (fun z => (W z.1, z.2)) (fun z => z.2 (D z.1)) (fun z => D z.1)
      (Q n j) j m := by
    refine ⟨J, hJ, fun t ht htJ => ?_⟩
    refine (ν.Hc_anti (X := Pt (fun z => z.2 (D z.1)) (fun z => D z.1) t)
      (W := fun z => W z.1) (W' := fun z => (W z.1, z.2)) Prod.fst (fun _ _ => rfl)).trans ?_
    refine le_of_eq_of_le (Hc_of_sameLaw ((tab_law μ W A D).comp
      (fun p => (p.2.2 + (t : ℝ) * p.2.1, p.1)))) ?_
    exact hc t ht htJ
  have := hO ν (fun z => (W z.1, z.2)) (fun z => z.2 (D z.1)) (fun z => D z.1) j m
    ⟨fun p => p.2.2 p.1, fun _ _ => rfl⟩ hcap'
  rwa [tab_ci] at this

lemma Hc_unit {α β : Type*} [DecidableEq β] (μ : FinDist α) (X : α → β) :
    μ.Hc X (fun _ => ()) = μ.H X := by
  unfold FinDist.Hc
  rw [μ.H_const (), μ.H_eq_of_det (X := fun x => (X x, ())) (Y := X) Prod.fst
    (fun b => (b, ())) (fun _ _ => rfl) (fun _ _ => rfl)]
  ring

lemma H_smul {α : Type*} (μ : FinDist α) (X : α → ℝ) {c : ℝ} (hc : c ≠ 0) :
    μ.H (fun x => c * X x) = μ.H X :=
  μ.H_eq_of_det (fun b => b / c) (fun b => c * b) (fun x _ => by field_simp) (fun _ _ => rfl)

lemma abs_le_ht (t : ℚ) : |(t : ℝ)| ≤ ht t := by
  have h1 : |t| ≤ |(t.num : ℚ)| := by
    rw [← Rat.num_div_den t, abs_div]
    simp only [Rat.num_div_den]
    have hd : (1 : ℚ) ≤ |(t.den : ℚ)| := by
      rw [abs_of_pos (by exact_mod_cast t.den_pos)]; exact_mod_cast t.den_pos
    exact div_le_self (abs_nonneg _) hd
  have h2 : |(t.num : ℚ)| ≤ ht t := by
    have := abs_num_le t; exact_mod_cast this
  have : |t| ≤ (ht t : ℚ) := h1.trans h2
  have := (Rat.cast_le (K := ℝ)).2 this
  push_cast at this; exact this

/-- The height bound of the final slope set. -/
irreducible_def Mstar : ℕ := Q 53 0

/-- **Masumoto Part A.** For every finitely supported joint law of real `X, Y`,
`H(X - Y) ≤ 1.6724426310857480 · max_{ht t ≤ M} H(X + ((M+1+t)⁻¹ - 1) Y)`. -/
theorem kakeya_partA {α : Type} (μ : FinDist α) (X Y : α → ℝ) (m : ℝ)
    (hm : ∀ t ∈ Qset Mstar, μ.H (fun x => X x + ((1 / (Mstar + 1 + t) - 1 : ℚ) : ℝ) * Y x) ≤ m) :
    μ.H (fun x => X x - Y x) ≤ 16724426310857480 / 10 ^ 16 * m := by
  set M := Mstar
  set D : α → ℝ := fun x => X x - Y x
  set A : α → ℝ := fun x => Y x + ((M : ℝ) + 1) * D x
  have hcap : Cap μ (fun _ => ()) A D (Q 53 0) 0 m := by
    rw [← Mstar_def]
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
  have hout := out_any (partA_out) μ (fun _ => ()) A D 0 m hcap
  rw [Hc_unit] at hout
  have hd : (0 : ℝ) < (state 53).d := by
    have : (0 : ℚ) < (state 53).d := by decide +kernel
    exact_mod_cast this
  have hm0 : 0 ≤ m := (μ.H_nonneg _).trans (hm 0 (mem_Qset.2 (by
    simp only [ht, Rat.num_zero, Int.natAbs_zero, Rat.den_zero]
    have : 0 < M := by rw [show M = Mstar from rfl, Mstar_def]; exact Q_pos 53 0
    omega)))
  have hr := partA_ratio
  rw [div_lt_iff₀ hd] at hr
  have h1 : μ.H D ≤ ((state 53).a - 1) / (state 53).d * m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]; linarith
  have h2 : ((state 53).a - 1 : ℝ) / (state 53).d ≤ 16724426310857480 / 10 ^ 16 := by
    rw [div_le_iff₀ hd]; linarith
  calc μ.H D ≤ _ := h1
    _ ≤ 16724426310857480 / 10 ^ 16 * m := mul_le_mul_of_nonneg_right h2 hm0

end AK
