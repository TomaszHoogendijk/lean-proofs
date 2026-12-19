module

public import FormalConjectures.ErdosProblems.«216»
public import Erdos216.Upper
public import Erdos216.Lower

/-!
# The empty quadrilateral number (Erdős 216, variant)

The original problem module supplies `cardSet` and `g`. Its target name
is already occupied, so the new declaration adds the suffix `.proof`.
-/

@[expose] public section

open EuclideanGeometry

namespace Erdos216

/-- The first size that forces an empty convex quadrilateral is five. -/
theorem erdos_216.variants.g4.proof : (cardSet 4).Nonempty ∧ g 4 = 5 := by
  have h5 : 5 ∈ cardSet 4 := Plane.five
  have hleast : IsLeast (cardSet 4) 5 := by
    refine ⟨h5, ?_⟩
    intro n hn
    by_contra! h
    obtain ⟨P, hc, hg, hno⟩ := Plane.smaller n h
    exact hno (hn P hc hg)
  exact ⟨⟨5, h5⟩, hleast.csInf_eq⟩

end Erdos216

#print axioms Erdos216.erdos_216.variants.g4.proof
