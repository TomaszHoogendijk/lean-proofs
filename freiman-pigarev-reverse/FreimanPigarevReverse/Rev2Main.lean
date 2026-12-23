import FreimanPigarevReverse.RFinal
import FreimanPigarevReverse.RSetup
import FreimanPigarevReverse.RStatement

/-!
# Part I: the exponent `4/3 - 2/1377`

For every finite set `A` with at least two elements in an abelian group,
`|A + A| ≤ |A - A| ^ (4/3 - 2/1377)` (`FP.Reverse2Statement`, proved as `rev2_theorem`).

The law of `sum_law` and `θ ≥ 0` (`theta_nonneg`) feed `rev2_log`:
`1377 log |A + A| ≤ 1834 log |A - A|`, and `1834 / 1377 = 4/3 - 2/1377`.  For the companion
constant of 3e (finite non-empty sets of integers): `1 ≤ C_3e_rev ≤ 4/3 - 2/1377 < 4/3`.
-/

open Finset Function
open scoped Pointwise

noncomputable section

namespace FP

open FinDist

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- `1377 log |A + A| ≤ 1834 log |A - A|` for every nonempty finite set. -/
theorem rev2_main_log (A : Finset G) (hA : A.Nonempty) :
    1377 * Real.log (A + A).card ≤ 1834 * Real.log (A - A).card := by
  obtain ⟨μ0, E, hE, hdec, hEA, hH⟩ := sum_law A hA
  exact rev2_log (μ0 := μ0) hE hdec hEA hH (theta_nonneg A hA)

/-- `|A + A| ≤ |A - A| ^ (1834 / 1377)` for every nonempty finite set. -/
theorem rev2_rpow (A : Finset G) (hA : A.Nonempty) :
    ((A + A).card : ℝ) ≤ ((A - A).card : ℝ) ^ ((1834 : ℝ) / 1377) := by
  have h := rev2_main_log A hA
  have hD : (0 : ℝ) < (A - A).card := by exact_mod_cast (hA.sub hA).card_pos
  have hS : (0 : ℝ) < (A + A).card := by exact_mod_cast (hA.add hA).card_pos
  rw [← Real.log_le_log_iff hS (Real.rpow_pos_of_pos hD _), Real.log_rpow hD]
  linarith

/-- **Part I.** For every finite set `A` with at least two elements in an abelian group,
`|A + A| ≤ |A - A| ^ (4/3 - 2/1377)`. -/
theorem rev2_theorem : FP.Reverse2Statement := by
  intro G _ _ A hA
  have hne : A.Nonempty := Finset.card_pos.1 (by omega)
  rw [show (4 : ℝ) / 3 - 2 / 1377 = 1834 / 1377 by norm_num]
  exact rev2_rpow A hne

/-! ### The companion constant of 3e -/

theorem admissible_3e_rev2 : FP.IsAdmissible3eRev (1834 / 1377) := fun A hA => rev2_rpow A hA

theorem one_le_of_admissible_rev {C : ℝ} (hC : FP.IsAdmissible3eRev C) : 1 ≤ C := by
  have h := hC {0, 1} (by simp)
  have h3 : (({0, 1} : Finset ℤ) - {0, 1}).card = 3 := by decide
  have h3' : (({0, 1} : Finset ℤ) + {0, 1}).card = 3 := by decide
  rw [h3, h3'] at h
  by_contra hlt
  rw [not_le] at hlt
  have h4 : (3 : ℝ) ^ C < 3 ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
  rw [Real.rpow_one] at h4
  norm_num at h
  linarith

theorem bddBelow_admissible_3e_rev : BddBelow {C : ℝ | FP.IsAdmissible3eRev C} :=
  ⟨1, fun _ hC => one_le_of_admissible_rev hC⟩

/-- The companion constant of 3e: `1 ≤ C_3e_rev ≤ 4/3 - 2/1377 < 4/3`. -/
theorem C_3e_rev_bounds2 : 1 ≤ FP.C_3e_rev ∧ FP.C_3e_rev ≤ 4 / 3 - 2 / 1377 ∧ FP.C_3e_rev < 4 / 3 := by
  have hle : FP.C_3e_rev ≤ 4 / 3 - 2 / 1377 := by
    rw [show (4 : ℝ) / 3 - 2 / 1377 = 1834 / 1377 by norm_num]
    exact csInf_le bddBelow_admissible_3e_rev admissible_3e_rev2
  exact ⟨le_csInf ⟨_, admissible_3e_rev2⟩ (fun _ hC => one_le_of_admissible_rev hC), hle,
    lt_of_le_of_lt hle (by norm_num)⟩

end FP
