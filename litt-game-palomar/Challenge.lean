module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

/-!
# Strict changes of favourite in Litt’s game
Both words are counted in the same random text. Adjacent horizons must have strictly
opposite probability leads. An intervening tie cannot create a change.
-/

-- The following definitions are from artnoage/litts-game-lean
-- 1eddaa800e0b31ff08e4342a7708b71ef774408e, Litt/Statement.lean and Litt/Laws.lean.
namespace Litt

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Number of occurrences of `w` in `s`, overlaps included: the number of suffixes of `s` that start with `w`. -/
def occ (w s : List α) : ℕ := s.tails.countP (fun t => w.isPrefixOf t)


/-- Probability of the word `w`: the product of its letter probabilities. -/
def wordProb (p : α → ℝ) (w : List α) : ℝ := (w.map p).prod

/-- Probability that `X` occurs strictly more often than `Y` in `n` independent letters with law `p`. -/
noncomputable def winProb (p : α → ℝ) (X Y : List α) (n : ℕ) : ℝ :=
  ∑ s : Fin n → α with occ Y (List.ofFn s) < occ X (List.ofFn s), ∏ i, p (s i)

/-- Weight of the self-overlap of `w` at shift `j`: the probability of the last `j` letters of `w`
if `w` shifted by `j` agrees with `w` on the common part, and `0` otherwise. Used for `1 ≤ j < ℓ`. -/
noncomputable def selfOverlap (p : α → ℝ) (w : List α) (j : ℕ) : ℝ :=
  if w.drop j = w.take (w.length - j) then wordProb p (w.drop (w.length - j)) else 0

/-- A positive letter distribution whose probabilities sum to one. -/
structure IsLaw (p : α → ℝ) : Prop where
  pos : ∀ x, 0 < p x
  sum_eq_one : ∑ x, p x = 1


end Litt

namespace Litt

/-- A finite alphabet with two letters per level and one spare letter. -/
abbrev Letters (m : ℕ) := Option (Bool × Fin (m+1))

open Finset
noncomputable section

-- End this alphabet's scope before Wins so its Type* gets the same universe name as in Rational.lean.
section
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Probability of a strict B win minus probability of a strict A win at horizon n. -/
def lead (p : α → ℝ) (A B : List α) (n : ℕ) :=
  winProb p B A n - winProb p A B n

/-- Times n from 1 through twice the length minus one when the strict lead switches. -/
def changes (p : α → ℝ) (A B : List α) :=
  (range (2*A.length)).filter fun n => 0 < n ∧ lead p A B (n-1) * lead p A B n < 0

end

/-- Distinct length-l words of equal weight and unequal proper self-overlap
profiles under a positive law, with at least r strict adjacent reversals. -/
def Wins {α : Type*} [DecidableEq α] [Fintype α] (p : α → ℝ)
    (A B : List α) (l r : ℕ) : Prop :=
  IsLaw p ∧ A.length = l ∧ B.length = l ∧ A ≠ B ∧
  wordProb p A = wordProb p B ∧
  (∃ j, 1 ≤ j ∧ j < A.length ∧ selfOverlap p A j ≠ selfOverlap p B j) ∧
  r ≤ (changes p A B).card

end
end Litt

namespace Litt

/-- One distribution, chosen before the requested reversal count. -/
theorem fixed_three :
    ∃ p : Fin 3 → ℝ, IsLaw p ∧ ∀ r : ℕ, ∃ (l : ℕ) (A B : List (Fin 3)),
      3 ≤ l ∧ A.Perm B ∧ Wins p A B l r := by
  sorry

/-- A rational law gives the logarithmic lower bound for each length at least three. -/
theorem rational_all (l : ℕ) (hl : 3 ≤ l) :
    ∃ (q : Letters (Nat.log 2 (l+1)-1) → ℚ) (A B : List (Letters (Nat.log 2 (l+1)-1))),
      Wins (fun a => (q a : ℝ)) A B l (Nat.log 2 (l+1)-2) := by
  sorry

/-- A rational instance with at least r reversals at length 2^(r+2) minus one. -/
theorem rational_unbounded (r : ℕ) :
    ∃ (q : Letters (r+1) → ℚ) (A B : List (Letters (r+1))),
      Wins (fun a => (q a : ℝ)) A B (2^(r+2)-1) r := by
  sorry

end Litt
