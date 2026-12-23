import FreimanPigarevReverse.RTools

/-!
# Shared names for the copy inequality

The copy inequality (Part I, (R9), and its eight-copy version in Part II) is stated for any law
`κ` of five entries `(B, V, W, U, q)`, the coordinates of `Fin 5 → G`.  The entry `W` is the
one we condition on; an unconditional use takes `W = 0`.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false

namespace FP

open FinDist

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The five coordinates as named forms. -/
def v5 : Fin 5 → Fin 5 → ℤ := ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
  ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]

/-- `B` -/ abbrev w5B : Fin 5 := 0
/-- `V` -/ abbrev w5V : Fin 5 := 1
/-- `W` -/ abbrev w5W : Fin 5 := 2
/-- `U` -/ abbrev w5U : Fin 5 := 3
/-- `q` -/ abbrev w5q : Fin 5 := 4

/-- The key `(B, V, W)` of the copies. -/
def w5Key : Fin 3 → Fin 5 → ℤ := ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0]]

/-- The copied entries `(U, q)`. -/
def w5Z : Fin 2 → Fin 5 → ℤ := ![![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]

/-- The law of linear forms under a linear image of the sample space. -/
lemma sameLaw_map_lin {K K' p : ℕ} (κ : FinDist (Fin K' → G)) (Φ : Fin K → Fin K' → ℤ)
    (M : Fin p → Fin K → ℤ) (M' : Fin p → Fin K' → ℤ) (h : M' = mmul M Φ) :
    SameLaw (κ.map (lin Φ)) (lin M) κ (lin M') := by
  intro d
  rw [map_mass, h, lin_mmul]
  rfl

end FP
