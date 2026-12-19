import BatchCodesEvenQ.Minimum
import BatchCodesEvenQ.Classification

/-!
# The list size N+1 for functional batch codes

Main theorems in the namespace `BatchCodesEvenQ`:
* `fb_even` is the requested numerical equality.
* `fb_prime_power` and `fb_over` give the result for every field order q > 2.
* `doubled_serves` is the locality-two serving theorem for arbitrary
  representatives. `projective_serving` takes a list of projective points.
* `server_set` works with sets of actual vectors, and `optimal_iff`
  characterizes all length-2N matrices serving every such list.
-/
