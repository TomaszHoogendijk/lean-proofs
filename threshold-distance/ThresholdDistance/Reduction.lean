import ThresholdDistance.Dual

/-!
# The positive-index identity (6.4)

Use one auxiliary form on the vertex and cell spaces. Completing the
squares in the cell variables yields the distance form and h−1 additional
positive directions. Completing in the vertex variables yields the dual
form and no additional positive directions.
-/

noncomputable section
namespace ThresholdDistance
open Finset Matrix Reduction

private theorem neg_diag {ι : Type*} [Fintype ι] (w x : ι → ℝ) :
    diagForm (-w) x = -diagForm w x := by
  simp [diagForm, sum_neg_distrib]

namespace Signature
variable (s : Signature) {V : Type*} [Fintype V]

/-- Auxiliary form in the original vertex variables x and one variable z per cell. -/
def mixed (cell : V → s.Cell) (p : (V → ℝ) × Vec (2*s.h)) : ℝ :=
  diagForm (-(cellWeight ∘ cell)) p.1 + 2 * (∑ v, p.1 v * p.2 (cell v)) +
    diagForm (-s.signs) (diff _ p.2)

private theorem signs_square (p y : Vec (2*s.h)) :
    diagForm s.signs p + diagForm (-s.signs) (y - s.signs * p) =
      2 * (∑ i, p i * y i) + diagForm (-s.signs) y := by
  unfold diagForm
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.mul_apply]
  rcases sq_eq_one_iff.mp (s.signs_sq i) with h | h <;> rw [h] <;> ring

private theorem vertex_square (cell : V → s.Cell) (x : V → ℝ) (z : Vec (2*s.h)) :
    let w := cellWeight ∘ cell
    diagForm (-w) (x - w⁻¹ * (z ∘ cell)) + (∑ v, z (cell v)^2 / cellWeight (cell v)) =
      diagForm (-w) x + 2 * ∑ v, x v * z (cell v) := by
  dsimp only
  unfold diagForm
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.mul_apply, Pi.inv_apply, Function.comp_apply]
  have hw := (cellWeight_pos (cell v)).ne'
  field_simp
  ring

private theorem vertex_nonpos (cell : V → s.Cell) :
    HasIndex (diagForm (-(cellWeight ∘ cell))) 0 := by
  apply HasIndex.nonpos (by simp [diagForm])
  intro x
  apply sum_nonpos
  intro v _
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (cellWeight_pos (cell v)).le)
    (sq_nonneg _)

namespace Realizes
variable {s} {G : SimpleGraph V} {cell : V → s.Cell}
  (h : s.Realizes G cell)
include h

theorem mixed_vertex (x : V → ℝ) (z : Vec (2*s.h)) :
    s.mixed cell (x, z) =
    diagForm (-(cellWeight ∘ cell)) (x - (cellWeight ∘ cell)⁻¹ * (z ∘ cell)) + s.dualForm z := by
  have hw : (∑ v, z (cell v)^2 / cellWeight (cell v)) =
      ∑ i, (s.size i : ℝ) / cellWeight i * z i ^ 2 := by
    rw [h.sum_cells (fun i => z i^2 / cellWeight i)]
    apply sum_congr rfl
    intro i _
    rw [nsmul_eq_mul]
    ring
  have hs := s.vertex_square cell x z
  dsimp only at hs
  rw [hw] at hs
  unfold mixed dualForm
  dsimp only
  rw [neg_diag s.signs]
  linarith only [hs]

theorem mixed_dual_index : HasIndex (s.mixed cell) s.dualIndex := by
  let L : Vec (2*s.h) →ₗ[ℝ] (V → ℝ) :=
    (LinearMap.mulLeft ℝ (cellWeight ∘ cell)⁻¹).comp (LinearMap.funLeft ℝ ℝ cell)
  let a := LinearMap.fst ℝ (V → ℝ) (Vec (2*s.h))
  let b := LinearMap.snd ℝ (V → ℝ) (Vec (2*s.h))
  let f := (a - L.comp b).prod b
  let g := (a + L.comp b).prod b
  have hi := (s.vertex_nonpos cell).sum s.dual_index
  rw [zero_add] at hi
  apply hi.transfer f g
  · intro p
    exact h.mixed_vertex p.1 p.2
  · rintro ⟨x, z⟩
    change _ = s.mixed cell (x + (cellWeight ∘ cell)⁻¹ * (z ∘ cell), z)
    rw [h.mixed_vertex, add_sub_cancel_right]

variable [DecidableEq V]

theorem mixed_cell (x : V → ℝ) (z : Vec (2*s.h)) :
    s.mixed cell (x, z) = qf (distanceMatrix G) x +
      diagForm (-s.signs) (diff _ z - s.signs * cumulative cell x) := by
  have ht := s.signs_square (cumulative cell x) (diff _ z)
  rw [exchange, suffix_diff] at ht
  unfold mixed
  dsimp only
  rw [h.distance_qf, neg_diag (cellWeight ∘ cell)]
  linarith only [ht]

theorem mixed_distance_index : HasIndex (s.mixed cell) (distanceIndex G + (s.h-1)) := by
  let L := (LinearMap.mulLeft ℝ s.signs).comp (cumulative cell)
  let a := LinearMap.fst ℝ (V → ℝ) (Vec (2*s.h))
  let b := LinearMap.snd ℝ (V → ℝ) (Vec (2*s.h))
  let f := a.prod ((diff _).comp b - L.comp a)
  let g := a.prod ((suffixSum _).comp (b + L.comp a))
  apply ((spectral_index _ (distance_hermitian G)).sum s.minus_signs_index).transfer f g
  · intro p
    exact h.mixed_cell p.1 p.2
  · rintro ⟨x, y⟩
    change _ = s.mixed cell (x, suffixSum _ (y + s.signs * cumulative cell x))
    rw [h.mixed_cell, diff_suffix, add_sub_cancel_right]

/-- The positive part of Schmidt and Tura (6.4), proved from the adjacency rule. -/
theorem reduction : distanceIndex G + (s.h - 1) = s.dualIndex :=
  h.mixed_distance_index.unique h.mixed_dual_index

/-- The exact rational count for a graph of the given signature. -/
theorem exact_count :
    distanceIndex G + (s.h - 1) = Pivots.count (some 0) (List.ofFn s.entry) :=
  h.reduction.trans s.dual_count

/-- An independent route to the bound via the tridiagonal matrix. -/
theorem bound : distanceIndex G ≤ (Fintype.card V + 4) / 6 := by
  rw [h.card_eq]
  exact s.bound_of_identity h.reduction

end Realizes

theorem graph_bound : distanceIndex s.graph ≤ (s.order + 4) / 6 :=
  s.bound_of_identity s.realizes_graph.reduction

end Signature
end ThresholdDistance
