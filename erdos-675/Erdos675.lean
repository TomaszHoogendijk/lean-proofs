module

public import FormalConjectures.ErdosProblems.«675»
public import Erdos675.Sieve

/-!
# Squarefree translations (Erdős 675, variant)

The upstream module defines the predicates and reserves the target name.
The new proof lives under that name with suffix `.proof`.
-/

@[expose] public section

namespace Erdos675

/-- The positive integers free of prime squares have the translation property. -/
theorem erdos_675.variants.squarefree.proof : HasTranslationProperty {m : ℕ | Squarefree m} := by
  intro n
  obtain ⟨s, hs, h⟩ := Sieve.exists_multiplier n
  exact ⟨Sieve.modulus (2 * n + 1) * s,
    Nat.mul_pos (Sieve.modulus_pos _) (Finset.mem_Icc.mp hs).1, h⟩

end Erdos675

#print axioms Erdos675.erdos_675.variants.squarefree.proof
