import FreimanPigarevReverse.CrossFinal
import FreimanPigarevReverse.RSetup
import FreimanPigarevReverse.RStatement
import FreimanPigarevReverse.Rev2Main

/-!
# The reverse direction: `|A + A| ≤ |A - A| ^ (4/3 - 106/66495)`

For every finite set `A` with at least two elements in an abelian group,
`|A + A| ≤ |A - A| ^ (4/3 - 106/66495)` (`FP.ReverseStatement`, proved as `reverse_theorem`).

The law of `sum_law` and `θ ≥ 0` (`theta_nonneg`) feed `cross_log`:
`22165 log |A + A| ≤ 29518 log |A - A|`, and `29518 / 22165 = 4/3 - 106/66495`.  For the
companion constant of 3e (finite non-empty sets of integers):
`1 ≤ C_3e_rev ≤ 4/3 - 106/66495 < 4/3` (`C_3e_rev_bounds`).
-/

open Finset Function
open scoped Pointwise

noncomputable section

namespace FP

open FinDist

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- `22165 log |A + A| ≤ 29518 log |A - A|` for every nonempty finite set. -/
theorem reverse_main_log (A : Finset G) (hA : A.Nonempty) :
    22165 * Real.log (A + A).card ≤ 29518 * Real.log (A - A).card := by
  obtain ⟨μ0, E, hE, hdec, hEA, hH⟩ := sum_law A hA
  exact cross_log (μ0 := μ0) hE hdec hEA hH (theta_nonneg A hA)

/-- `|A + A| ≤ |A - A| ^ (29518 / 22165)` for every nonempty finite set. -/
theorem reverse_rpow (A : Finset G) (hA : A.Nonempty) :
    ((A + A).card : ℝ) ≤ ((A - A).card : ℝ) ^ ((29518 : ℝ) / 22165) := by
  have h := reverse_main_log A hA
  have hD : (0 : ℝ) < (A - A).card := by exact_mod_cast (hA.sub hA).card_pos
  have hS : (0 : ℝ) < (A + A).card := by exact_mod_cast (hA.add hA).card_pos
  rw [← Real.log_le_log_iff hS (Real.rpow_pos_of_pos hD _), Real.log_rpow hD]
  linarith

/-- **The reverse direction.** For every finite set `A` with at least two elements in an
abelian group, `|A + A| ≤ |A - A| ^ (4/3 - 106/66495)`. -/
theorem reverse_theorem : FP.ReverseStatement := by
  intro G _ _ A hA
  have hne : A.Nonempty := Finset.card_pos.1 (by omega)
  rw [show (4 : ℝ) / 3 - 106 / 66495 = 29518 / 22165 by norm_num]
  exact reverse_rpow A hne

/-! ### The companion constant of 3e -/

theorem admissible_3e_rev : FP.IsAdmissible3eRev (29518 / 22165) :=
  fun A hA => reverse_rpow A hA

/-- The companion constant of 3e: `1 ≤ C_3e_rev ≤ 4/3 - 106/66495 < 4/3`. -/
theorem C_3e_rev_bounds :
    1 ≤ FP.C_3e_rev ∧ FP.C_3e_rev ≤ 4 / 3 - 106 / 66495 ∧ FP.C_3e_rev < 4 / 3 := by
  have hle : FP.C_3e_rev ≤ 4 / 3 - 106 / 66495 := by
    rw [show (4 : ℝ) / 3 - 106 / 66495 = 29518 / 22165 by norm_num]
    exact csInf_le bddBelow_admissible_3e_rev admissible_3e_rev
  exact ⟨le_csInf ⟨_, admissible_3e_rev⟩ (fun _ hC => one_le_of_admissible_rev hC), hle,
    lt_of_le_of_lt hle (by norm_num)⟩

end FP
