import Mathlib

/-!
# The statements

Both use only Mathlib. `1.6722837` is the decimal `16722837 / 10 ^ 7`.

* `RealStatement`: there is a finite set `R` of rational slopes, not containing `-1`, such that for
  every finite set `E` of pairs of reals, the number of differences `x - y` is at most the largest
  number of values `x + r y` (`r ∈ R`) to the power `1.6722837`.
* `IntegerStatement`: the same for finite sets of integer pairs and a finite set `V` of integer
  directions, none of them parallel to `(1, -1)`, as in the arithmetic Kakeya problem of Katz and
  Tao: the differences are the values of `(1, -1)` and the projections are the values of `v ∈ V`.
-/

namespace AK

def RealStatement : Prop :=
  ∃ R : Finset ℚ, (-1 : ℚ) ∉ R ∧ ∀ E : Finset (ℝ × ℝ),
    ((E.image fun p => p.1 - p.2).card : ℝ) ≤
      ((R.sup fun r => (E.image fun p => p.1 + (r : ℝ) * p.2).card : ℕ) : ℝ) ^ (1.6722837 : ℝ)

def IntegerStatement : Prop :=
  ∃ V : Finset (ℤ × ℤ), (∀ v ∈ V, v.1 + v.2 ≠ 0) ∧ ∀ G : Finset (ℤ × ℤ),
    ((G.image fun g => g.1 - g.2).card : ℝ) ≤
      ((V.sup fun v => (G.image fun g => v.1 * g.1 + v.2 * g.2).card : ℕ) : ℝ) ^ (1.6722837 : ℝ)

end AK
