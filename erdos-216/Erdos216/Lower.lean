module

public import Erdos216.Orientation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Four points do not suffice

The point (1,1) is the centroid of the triangle with vertices (0,0),
(3,0) and (0,3). Every smaller size is covered by taking a subset.
-/

@[expose] public section

open EuclideanGeometry

namespace Erdos216.Plane

noncomputable section

private def A : ℝ² := !₂[0, 0]
private def B : ℝ² := !₂[3, 0]
private def C : ℝ² := !₂[0, 3]
private def I : ℝ² := !₂[1, 1]

private def sample : Finset ℝ² := {A, B, C, I}

private lemma distinct : A ≠ B ∧ A ≠ C ∧ A ≠ I ∧ B ≠ C ∧ B ≠ I ∧ C ≠ I := by
  have test {x y : ℝ²} (i : Fin 2) (h : x i ≠ y i) : x ≠ y := fun e => h (by rw [e])
  refine ⟨test 0 ?_, test 1 ?_, test 0 ?_, test 0 ?_, test 0 ?_, test 0 ?_⟩ <;>
    norm_num [A, B, C, I]

private lemma sample_card : sample.card = 4 := by
  obtain ⟨ab, ac, ai, bc, bi, ci⟩ := distinct
  exact Finset.card_eq_four.mpr ⟨A, B, C, I, ab, ac, ai, bc, bi, ci, rfl⟩

private lemma sample_general : NonTrilinear (sample : Set ℝ²) := by
  intro x hx y hy z hz hxy hyz hxz hcol
  have hd := det_zero_of_collinear hcol
  simp only [sample, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl <;>
    first | exact hxy rfl | exact hyz rfl | exact hxz rfl | norm_num [det, A, B, C, I] at hd

private lemma sample_dependent : ¬ ConvexIndep (sample : Set ℝ²) := by
  intro hi
  apply hi I (by simp [sample])
  let H := convexHull ℝ ((sample : Set ℝ²) \ {I})
  have h : Convex ℝ H := convex_convexHull _ _
  obtain ⟨_, _, ai, _, bi, ci⟩ := distinct
  have ha : A ∈ H := subset_convexHull _ _ (by simp [sample, ai])
  have hb : B ∈ H := subset_convexHull _ _ (by simp [sample, bi])
  have hc : C ∈ H := subset_convexHull _ _ (by simp [sample, ci])
  let M := (1 / 2 : ℝ) • B + (1 / 2 : ℝ) • C
  have hm : M ∈ H := h hb hc (by norm_num) (by norm_num) (by norm_num)
  have heq : I = (1 / 3 : ℝ) • A + (2 / 3 : ℝ) • M := by
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [A, B, C, I, M]
  change I ∈ H
  rw [heq]
  exact h ha hm (by norm_num) (by norm_num) (by norm_num)

end

/-- Subsets of the same example give counterexamples for every n below five. -/
theorem smaller (n : ℕ) (hn : n < 5) :
    ∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) ∧ ¬ HasEmptyConvexNGon 4 P := by
  obtain ⟨P, hp, hc⟩ := Finset.exists_subset_card_eq (show n ≤ sample.card by
    rw [sample_card]
    omega)
  refine ⟨P, hc, Set.Triplewise.mono (Finset.coe_subset.mpr hp) sample_general, ?_⟩
  rintro ⟨Q, hq, hsub, hi, _⟩
  have hqs : Q ⊆ sample := (Finset.coe_subset.mp hsub).trans hp
  have heq := Finset.eq_of_subset_of_card_le hqs (by rw [sample_card, hq])
  exact sample_dependent (heq ▸ hi)

end Erdos216.Plane
