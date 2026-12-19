import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Pressing over the three-element field

Definitions 1–4 and 9 of Cooper, Liming and Whitlatch,
*Algebraic Positive Definiteness and Pressing Sequences* (arXiv:2612.12450).

The matrix operations are total. Only lists whose pivots are positive at the
time of use count as pressing sequences. Symmetry is required by `Realizes`.
-/

namespace Pressing

abbrev Coloring (V : Type*) := Matrix V V (ZMod 3)

variable {V : Type*}

/-- An F₃-graph with support Γ and vertex coloring c. The support ignores the diagonal. -/
structure Realizes (Γ : SimpleGraph V) (c : V → ZMod 3) (G : Coloring V) : Prop where
  symm : G.IsSymm
  diag : ∀ x, G x x = c x
  support : ∀ ⦃x y⦄, x ≠ y → (G x y ≠ 0 ↔ Γ.Adj x y)

/-- Definition 2. A positive vertex has nonzero square color. -/
def Positive (G : Coloring V) (v : V) : Prop :=
  G v v ≠ 0 ∧ ∃ t : ZMod 3, G v v = t ^ 2

/-- The two units of F₃ both square to 1. -/
theorem sq_of_ne_zero : ∀ a : ZMod 3, a ≠ 0 → a ^ 2 = 1 := by decide

theorem positive_iff (G : Coloring V) (v : V) : Positive G v ↔ G v v = 1 := by
  constructor
  · rintro ⟨hne, t, ht⟩
    rw [ht]
    exact sq_of_ne_zero t (fun h => hne (by simp [ht, h]))
  · intro h
    exact ⟨by simp [h], 1, by simp [h]⟩

/-- Definition 3. The vertex set stays fixed, including the pressed vertex. -/
def press (G : Coloring V) (v : V) : Coloring V :=
  Matrix.of fun x y => G x y - G x v * G y v / G v v

theorem press_apply (G : Coloring V) (v x y : V) :
    press G v x y = G x y - G x v * G y v / G v v := rfl

theorem press_symm {G : Coloring V} (h : G.IsSymm) (v : V) : (press G v).IsSymm := by
  apply Matrix.IsSymm.ext
  intro x y
  rw [press_apply, press_apply, h.apply x y, mul_comm (G y v)]

/-- Definition 4. Every press has to be legal in the current matrix. -/
def Legal : Coloring V → List V → Prop
  | _, [] => True
  | G, v :: vs => Positive G v ∧ Legal (press G v) vs

/-- The matrix left after applying the updates from left to right. -/
def run (G : Coloring V) (vs : List V) : Coloring V := vs.foldl press G

/-- Success requires the whole final matrix to vanish. -/
def Successful (G : Coloring V) (vs : List V) : Prop := Legal G vs ∧ run G vs = 0

@[simp] theorem successful_nil (G : Coloring V) : Successful G [] ↔ G = 0 :=
  and_iff_right trivial

@[simp] theorem successful_cons (G : Coloring V) (v : V) (vs : List V) :
    Successful G (v :: vs) ↔ Positive G v ∧ Successful (press G v) vs :=
  and_assoc

/-- All successful lists, with no restriction on their length. -/
def successfulSequences (G : Coloring V) : Set (List V) := {vs | Successful G vs}

/-- First part of Definition 9, with the vertex coloring fixed. -/
def EdgeIndifferentAt (Γ : SimpleGraph V) (c : V → ZMod 3) : Prop :=
  ∀ G G' : Coloring V, Realizes Γ c G → Realizes Γ c G' →
    successfulSequences G = successfulSequences G'

end Pressing

/-- Definition 9. Edge indifference over F₃ for every vertex coloring. -/
def EdgeIndifferent {V : Type*} (Γ : SimpleGraph V) : Prop :=
  ∀ c : V → ZMod 3, Pressing.EdgeIndifferentAt Γ c
