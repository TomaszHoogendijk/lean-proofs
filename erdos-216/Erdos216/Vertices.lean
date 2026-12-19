module

public import FormalConjecturesForMathlib.Geometry.«2d»
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Strict.Extreme

/-!
# Vertices of a finite planar hull

Krein–Milman loses its closure here since the extreme points are a
subset of the finite generating set. This connects the deletion test
in `ConvexIndep` to the interior test in `HasEmptyConvexNGon`.
-/

@[expose] public section

open EuclideanGeometry

namespace Erdos216.Plane

def vertices (S : Set ℝ²) : Set ℝ² := (convexHull ℝ S).extremePoints ℝ

lemma vertices_subset {S : Set ℝ²} : vertices S ⊆ S := extremePoints_convexHull_subset

private lemma hull_vertices {S : Set ℝ²} (hs : S.Finite) :
    convexHull ℝ (vertices S) = convexHull ℝ S := by
  have hf : (vertices S).Finite := hs.subset vertices_subset
  rw [← (hf.isClosed_convexHull ℝ).closure_eq]
  exact closure_convexHull_extremePoints (hs.isCompact_convexHull ℝ) (convex_convexHull ℝ S)

/-- Even the full hull after deletion misses the deleted vertex. -/
lemma vertex_notMem {x : ℝ²} {S T : Set ℝ²} (hx : x ∈ vertices S) (ht : T ⊆ S)
    (hmiss : x ∉ T) : x ∉ convexHull ℝ T := by
  intro h
  have he : x ∈ vertices T :=
    inter_extremePoints_subset_extremePoints_of_subset (convexHull_mono ht) ⟨h, hx⟩
  exact hmiss (vertices_subset he)

lemma vertex_indep {x : ℝ²} {S T : Set ℝ²} (hx : x ∈ vertices S) (ht : T ⊆ S) :
    x ∉ convexHull ℝ (T \ {x}) :=
  vertex_notMem hx (Set.sdiff_subset.trans ht) (by simp)

private lemma extreme_of_indep {S : Set ℝ²} (hs : S.Finite) (hi : ConvexIndep S)
    {x : ℝ²} (hx : x ∈ S) : x ∈ vertices S := by
  by_contra hn
  have hsub := Set.subset_sdiff_singleton (vertices_subset (S := S)) hn
  apply hi x hx
  apply convexHull_mono hsub
  rw [hull_vertices hs]
  exact subset_convexHull ℝ S hx

/-- A convex-independent four-set is empty if only original vertices were omitted. -/
lemma empty_of_omitted_vertices {P : Set ℝ²} {Q : Finset ℝ²} (hc : Q.card = 4)
    (hs : (Q : Set ℝ²) ⊆ P) (hi : ConvexIndep Q)
    (ho : ∀ x ∈ P, x ∉ Q → x ∈ vertices P) : HasEmptyConvexNGon 4 P := by
  refine ⟨Q, hc, hs, hi, ?_⟩
  intro x hx hint
  by_cases h : x ∈ Q
  · exact Set.disjoint_left.mp (disjoint_interior_extremePoints _) hint
      (extreme_of_indep Q.finite_toSet hi h)
  · exact vertex_notMem (ho x hx h) hs h (interior_subset hint)

private lemma collinear_hull {S : Set ℝ²} (h : Collinear ℝ S) :
    Collinear ℝ (convexHull ℝ S) := by
  rw [collinear_iff_rank_le_one, ← direction_affineSpan, affineSpan_convexHull,
    direction_affineSpan]
  exact (collinear_iff_rank_le_one ℝ S).mp h

lemma three_vertices {P : Finset ℝ²} (hc : P.card = 5) (hg : NonTrilinear (P : Set ℝ²)) :
    3 ≤ (vertices P).ncard := by
  have hn : ¬ Collinear ℝ (vertices P) := by
    intro he
    have hh := collinear_hull he
    rw [hull_vertices P.finite_toSet] at hh
    obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ :=
      Finset.two_lt_card_iff.mp (show 2 < P.card by omega)
    apply hg ha hb hc' hab hbc hac
    apply Collinear.subset _ hh
    apply Set.Subset.trans _ (subset_convexHull ℝ (P : Set ℝ²))
    exact Set.insert_subset_iff.mpr ⟨ha, Set.insert_subset_iff.mpr ⟨hb, Set.singleton_subset_iff.mpr hc'⟩⟩
  have hf := P.finite_toSet.subset vertices_subset
  by_contra! h
  apply hn
  rcases Nat.lt_or_eq_of_le (show (vertices P).ncard ≤ 2 by omega) with hlt | heq
  · obtain ⟨x, hx⟩ := (Set.ncard_le_one_iff_subset_singleton hf).mp (by omega)
    exact (collinear_singleton ℝ x).subset hx
  · obtain ⟨x, y, _, hxy⟩ := Set.ncard_eq_two.mp heq
    rw [hxy]
    exact collinear_pair ℝ x y

end Erdos216.Plane
