import ArithmeticKakeya.CertSound
import ArithmeticKakeya.CertData
import ArithmeticKakeya.NestedFinal

/-!
# The certificate bound: `H(X - Y) ≤ 1.6722837 · max_r H(X + rY)`

The 568 steps of the certificate `scripts/certificate-568.json` (Part VII of the written proof, on top
of Parts I to VI) are checked by the kernel (`cert_check`), and `cert_sound`
turns the check into the claims of every step. The answer pair (claim S1 of step 532, row 1 of
step 567) gives, through the observation rule, an output claim at level `28214` whose ratio is
exactly `9001305207589498057524462501128 / 5382642501344198509511937369747` (≈ 1.67228367950).
The slope set is `{(M+1+t)⁻¹ - 1 : ht t ≤ M}` with `M = Q₂₈₂₁₄(0)`.
-/

noncomputable section

namespace AK
open KT KT.FinDist AK.Num

attribute [local irreducible] Q certSteps G

/-- The kernel checks all 568 steps with exact rational arithmetic. -/
theorem cert_check : rangeB certSteps 0 certSteps.length = true := by decide +kernel

theorem cert_all : ∀ i < certSteps.length, (G certSteps i).sem := cert_sound certSteps cert_check

def aStar : ℚ := bA (G certSteps 532).o1 (G certSteps 567).o1 (G certSteps 567).o2
def dStar : ℚ := bD (G certSteps 532).o2 (G certSteps 567).o1 (G certSteps 567).o2

theorem ans_facts : (G certSteps 532).kd.ty = .Z ∧ (G certSteps 567).kd.ty = .J ∧
    (G certSteps 532).lev ≤ 28210 ∧ (G certSteps 567).lev ≤ 28210 ∧ certSteps.length = 568 ∧
    okObs (G certSteps 532).o1 (G certSteps 532).o2 (G certSteps 567).o1 (G certSteps 567).o2
      aStar dStar ∧
    (aStar - 1) / dStar = 9001305207589498057524462501128 / 5382642501344198509511937369747 ∧
    0 < dStar := by
  decide +kernel

theorem cert_out : Out 28214 (aStar : ℝ) dStar := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := ans_facts
  have s1 := @sem_of certSteps _ _ (cert_all 532 (lt_of_lt_of_eq (by norm_num : 532 < 568) h5.symm)) h1 28210 h3
  have s2 := @sem_of certSteps _ _ (cert_all 567 (lt_of_lt_of_eq (by norm_num : 567 < 568) h5.symm)) h2 28210 h4
  simp only [semT] at s1 s2
  obtain ⟨-, h⟩ := @sound_obs 28210 _ _ _ _ _ _ _ s1.1 s1.2 s2 h6
  assumption

set_option linter.deprecated.syntax false in
irreducible_def Mcert : ℕ := Q 28214 0

/-- **Bound 1.6722837**, with the exact ratio. For every finitely supported joint law of real
`X, Y`, `H(X - Y) ≤ ρ · max_{ht t ≤ M} H(X + ((M+1+t)⁻¹ - 1) Y)`, `M = Q₂₈₂₁₄(0)`,
`ρ = 9001305207589498057524462501128 / 5382642501344198509511937369747`. -/
theorem kakeya_cert_exact {α : Type} (μ : FinDist α) (X Y : α → ℝ) (m : ℝ)
    (hm : ∀ t ∈ Qset Mcert, μ.H (fun x => X x + ((1 / (Mcert + 1 + t) - 1 : ℚ) : ℝ) * Y x) ≤ m) :
    μ.H (fun x => X x - Y x) ≤
      ((9001305207589498057524462501128 / 5382642501344198509511937369747 : ℚ) : ℝ) * m := by
  set M := Mcert
  set D : α → ℝ := fun x => X x - Y x
  set A : α → ℝ := fun x => Y x + ((M : ℝ) + 1) * D x
  have hcap : Cap μ (fun _ => ()) A D (Q 28214 0) 0 m := by
    rw [← Mcert_def]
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
  have hout := out_any cert_out μ (fun _ => ()) A D 0 m hcap
  rw [Hc_unit] at hout
  obtain ⟨-, -, -, -, -, -, hr, hd⟩ := ans_facts
  have hd' : (0 : ℝ) < dStar := by exact_mod_cast hd
  have hr' : ((aStar : ℝ) - 1) / dStar =
      ((9001305207589498057524462501128 / 5382642501344198509511937369747 : ℚ) : ℝ) := by
    rw [← hr]; push_cast; ring
  rw [← hr', div_mul_eq_mul_div, le_div_iff₀ hd']
  linarith

/-- **Bound 1.6722837.** `H(X - Y) ≤ 1.6722837 · max_{ht t ≤ M} H(X + ((M+1+t)⁻¹ - 1) Y)`,
`M = Q₂₈₂₁₄(0)`, for every finitely supported joint law of real `X, Y`. -/
theorem kakeya_cert {α : Type} (μ : FinDist α) (X Y : α → ℝ) (m : ℝ)
    (hm : ∀ t ∈ Qset Mcert, μ.H (fun x => X x + ((1 / (Mcert + 1 + t) - 1 : ℚ) : ℝ) * Y x) ≤ m) :
    μ.H (fun x => X x - Y x) ≤ 16722837 / 10 ^ 7 * m := by
  have h := kakeya_cert_exact μ X Y m hm
  have hm0 : 0 ≤ m := (μ.H_nonneg _).trans (hm 0 (mem_Qset.2 (by
    simp only [ht, Rat.num_zero, Int.natAbs_zero, Rat.den_zero]
    have : 0 < Mcert := by rw [Mcert_def]; exact Q_pos 28214 0
    omega)))
  have hq : ((9001305207589498057524462501128 / 5382642501344198509511937369747 : ℚ) : ℝ) ≤
      16722837 / 10 ^ 7 := by
    push_cast; norm_num
  exact h.trans (mul_le_mul_of_nonneg_right hq hm0)

end AK
