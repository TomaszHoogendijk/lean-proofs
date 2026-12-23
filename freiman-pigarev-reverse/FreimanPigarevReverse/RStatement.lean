import Mathlib

/-!
# The statement of the reverse direction

For every finite set `A` with at least two elements in an abelian group,
`|A + A| ≤ |A - A| ^ (4/3 - 106/66495)` (`ReverseStatement`).  Part I of the written proof
gives the exponent `4/3 - 2/1377` on its own (`Reverse2Statement`).

`C_3e_rev` is the companion constant on page 3e of Tao's optimization-constants list: for
finite non-empty sets `A` of integers, the least `C` with `|A + A| ≤ |A - A| ^ C`.
-/

open Pointwise

namespace FP

/-- Part I: `|A + A| ≤ |A - A| ^ (4/3 - 2/1377)` in every abelian group. -/
def Reverse2Statement : Prop :=
  ∀ {G : Type} [AddCommGroup G] [DecidableEq G] (A : Finset G), 2 ≤ A.card →
    ((A + A).card : ℝ) ≤ ((A - A).card : ℝ) ^ ((4 : ℝ) / 3 - 2 / 1377)

/-- The reverse direction: `|A + A| ≤ |A - A| ^ (4/3 - 106/66495)` in every abelian group. -/
def ReverseStatement : Prop :=
  ∀ {G : Type} [AddCommGroup G] [DecidableEq G] (A : Finset G), 2 ≤ A.card →
    ((A + A).card : ℝ) ≤ ((A - A).card : ℝ) ^ ((4 : ℝ) / 3 - 106 / 66495)

/-- `C` is admissible for the companion constant of 3e. -/
def IsAdmissible3eRev (C : ℝ) : Prop :=
  ∀ A : Finset ℤ, A.Nonempty → ((A + A).card : ℝ) ≤ ((A - A).card : ℝ) ^ C

/-- The companion constant of 3e: the least admissible exponent. -/
noncomputable def C_3e_rev : ℝ := sInf {C : ℝ | IsAdmissible3eRev C}

example : (4 : ℝ) / 3 - 2 / 1377 = 1834 / 1377 := by norm_num

example : (4 : ℝ) / 3 - 106 / 66495 = 29518 / 22165 := by norm_num

end FP
