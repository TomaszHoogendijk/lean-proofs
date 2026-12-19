import PressingSequences.Switching
import PressingSequences.Cycles

/-!
# Edge indifference over F₃

Question 1 of Cooper, Liming and Whitlatch (arXiv:2612.12450, §5).
`Switching` proves the forest direction. Independently, `Cycles` proves the
converse by constructing a distinguishing order for any non-bridge edge.
-/

/-- Question 1 of Cooper–Liming–Whitlatch. Every forest is edge indifferent over F₃. -/
theorem acyclic_edgeIndifferent {n : ℕ} (Γ : SimpleGraph (Fin n)) (h : Γ.IsAcyclic) :
    EdgeIndifferent Γ :=
  Pressing.forest_edgeIndifferent Γ h

/-- The full characterization over F₃ on finite vertex sets. -/
theorem edgeIndifferent_iff_isAcyclic {V : Type*} [Finite V] (Γ : SimpleGraph V) :
    EdgeIndifferent Γ ↔ Γ.IsAcyclic :=
  ⟨Pressing.edgeIndifferent_acyclic Γ, Pressing.forest_edgeIndifferent Γ⟩
