import FreimanPigarevReverse.DupTools
import FreimanPigarevReverse.PartCTools

/-!
# Small coordinate tools shared by the three parts of the proof

* `evalv3`, `evalv4`, `evalv5`: a linear form on `G^3`, `G^4`, `G^5` written out.
* `Θsw a b`: the matrix of the swap of two coordinates.
-/

open Finset Function

noncomputable section

namespace FP

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma evalv3 (c : Fin 3 → ℤ) (ω : Fin 3 → G) :
    evalv c ω = c 0 • ω 0 + c 1 • ω 1 + c 2 • ω 2 := by
  simp [evalv, Fin.sum_univ_three]

lemma evalv4 (c : Fin 4 → ℤ) (ω : Fin 4 → G) :
    evalv c ω = c 0 • ω 0 + c 1 • ω 1 + c 2 • ω 2 + c 3 • ω 3 := by
  simp [evalv, Fin.sum_univ_four]

lemma evalv5 (c : Fin 5 → ℤ) (ω : Fin 5 → G) :
    evalv c ω = c 0 • ω 0 + c 1 • ω 1 + c 2 • ω 2 + c 3 • ω 3 + c 4 • ω 4 := by
  simp [evalv, Fin.sum_univ_five]

/-- The matrix of the swap of two coordinates. -/
def Θsw {K : ℕ} (a b : Fin K) : Fin K → Fin K → ℤ :=
  fun c m => if m = Equiv.swap a b c then 1 else 0

end FP
