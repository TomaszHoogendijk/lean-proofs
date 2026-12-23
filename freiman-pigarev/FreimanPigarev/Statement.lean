import Mathlib

/-!
# The statement to be proved

For every finite set `A` with at least two elements in an abelian group,
`|A - A| ≤ |A + A| ^ (4/3 - 1/912)`.

`C_3e` is constant 3e of Tao's optimization-constants list: for finite non-empty sets `A` of
integers, the least `C` with `|A - A| ≤ |A + A| ^ C`.
-/

open Pointwise

namespace FP

/-- The theorem to be proved, in every abelian group. -/
def MainStatement : Prop :=
  ∀ {G : Type} [AddCommGroup G] [DecidableEq G] (A : Finset G), 2 ≤ A.card →
    ((A - A).card : ℝ) ≤ ((A + A).card : ℝ) ^ ((4 : ℝ) / 3 - 1 / 912)

/-- `C` is admissible for constant 3e. -/
def IsAdmissible3e (C : ℝ) : Prop :=
  ∀ A : Finset ℤ, A.Nonempty → ((A - A).card : ℝ) ≤ ((A + A).card : ℝ) ^ C

/-- Constant 3e: the least admissible exponent. -/
noncomputable def C_3e : ℝ := sInf {C : ℝ | IsAdmissible3e C}

example : (4 : ℝ) / 3 - 1 / 912 = 1215 / 912 := by norm_num

end FP
