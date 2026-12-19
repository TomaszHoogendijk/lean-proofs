import PressingSequences
import Lean.Util.CollectAxioms
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Independent checks

Import the package as a client. Compare Definition 9 to a direct formulation
using pairs of matrices and recursion on lists, and check the paper's example.
-/

open Pressing

example {n : ℕ} (Γ : SimpleGraph (Fin n)) (h : Γ.IsAcyclic) : EdgeIndifferent Γ :=
  acyclic_edgeIndifferent Γ h

example {n : ℕ} (Γ : SimpleGraph (Fin n)) : EdgeIndifferent Γ ↔ Γ.IsAcyclic :=
  edgeIndifferent_iff_isAcyclic Γ

namespace Specification

variable {V : Type*}

/-- Direct recursive reading of Definitions 2–4 over F₃, checking entries
of the final matrix one at a time. A legal pivot is 1, so division drops out. -/
def succeeds : Matrix V V (ZMod 3) → List V → Prop
  | G, [] => ∀ x y, G x y = 0
  | G, v :: vs =>
    G v v = 1 ∧ succeeds (Matrix.of fun x y => G x y - G x v * G y v) vs

theorem succeeds_iff (G : Coloring V) (vs : List V) : succeeds G vs ↔ Successful G vs := by
  induction vs generalizing G with
  | nil =>
    rw [succeeds, successful_nil]
    exact ⟨fun h => Matrix.ext h, fun h x y => by rw [h, Matrix.zero_apply]⟩
  | cons v vs ih =>
    rw [succeeds, successful_cons, positive_iff, ih]
    exact and_congr_right fun hv => by simp [press, hv]

/-- Check the unbundled formulation with the same diagonal and the same
nonzero off-diagonal support, directly for every list. -/
theorem edgeIndifferent_iff (Γ : SimpleGraph V) :
    EdgeIndifferent Γ ↔
      ∀ G G' : Matrix V V (ZMod 3), G.IsSymm → G'.IsSymm →
        (∀ x, G x x = G' x x) →
        (∀ x y, x ≠ y → (G x y ≠ 0 ↔ Γ.Adj x y)) →
        (∀ x y, x ≠ y → (G' x y ≠ 0 ↔ Γ.Adj x y)) →
        ∀ vs, succeeds G vs ↔ succeeds G' vs := by
  constructor
  · intro h G G' hs hs' hd he he' vs
    have e := h (fun x => G' x x) G G' ⟨hs, hd, he⟩ ⟨hs', fun _ => rfl, he'⟩
    rw [succeeds_iff, succeeds_iff]
    exact Set.ext_iff.mp e vs
  · intro h c G G' hG hG'
    apply Set.ext
    intro vs
    have e := h G G' hG.symm hG'.symm (fun x => (hG.diag x).trans (hG'.diag x).symm)
      (fun _ _ hxy => hG.support hxy) (fun _ _ hxy => hG'.support hxy) vs
    rw [succeeds_iff, succeeds_iff] at e
    exact e

end Specification

namespace PaperExample

/-- The example on p. 2 with the paper's vertices 1,2,3,4 indexed by 0,1,2,3.
Only the edge joining vertices 2 and 3 depends on t. -/
def graph (t : ZMod 3) : Coloring (Fin 4) :=
  !![1, 1, 0, 2;
     1, 0, t, 1;
     0, t, 2, 2;
     2, 1, 2, 2]

theorem three_presses : Successful (graph 2) [0, 3, 1] := by
  rw [← Specification.succeeds_iff]
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem changed_edge : ¬ Successful (graph 1) [0, 3, 1] := by
  rw [← Specification.succeeds_iff]
  intro h
  exact (one_ne_zero : (1 : ZMod 3) ≠ 0) (h.2.2.2 2 2)

theorem four_presses : Successful (graph 1) [0, 3, 1, 2] := by
  rw [← Specification.succeeds_iff]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

end PaperExample

#print axioms Pressing.positive_iff
#print axioms Pressing.press_symm
#print axioms Pressing.exists_vertex_signs
#print axioms Pressing.exists_diagonal_congruence
#print axioms Pressing.press_switch
#print axioms Pressing.run_switch
#print axioms Pressing.legal_switch
#print axioms Pressing.successful_switch
#print axioms acyclic_edgeIndifferent
#print axioms Pressing.complete_order
#print axioms Pressing.distinguish_nonbridge
#print axioms Pressing.nonbridge_counterexample
#print axioms Pressing.edgeIndifferent_acyclic
#print axioms edgeIndifferent_iff_isAcyclic
#print axioms Specification.edgeIndifferent_iff
#print axioms PaperExample.three_presses
#print axioms PaperExample.changed_edge
#print axioms PaperExample.four_presses

-- Check all library declarations, including private helpers and generated declarations.
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`PressingSequences).isPrefixOf mod then
      for decl in data.constNames do
        for ax in ← collectAxioms decl do
          unless allowed.contains ax do
            throwError "{decl} has an unexpected dependency on {ax}"
        count := count + 1
  if count == 0 then throwError "No PressingSequences declarations found"
  logInfo m!"Checked {count} library declarations for nonstandard axioms."
