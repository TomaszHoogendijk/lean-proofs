module

public import Erdos216.Orientation
public import Erdos216.Vertices

/-!
# Five points suffice

Mark three original vertices. The two unmarked points form a supporting
edge after choosing two marks on the same side of their line.
-/

@[expose] public section

open EuclideanGeometry

namespace Erdos216.Plane

private lemma from_same_side {P : Set ℝ²} {u v a b : ℝ²} (hu : u ∈ P) (hv : v ∈ P)
    (huv : u ≠ v) (hcover : ∀ z ∈ P, z = u ∨ z = v ∨ z ∈ vertices P)
    (ha : a ∈ vertices P) (hb : b ∈ vertices P) (hab : a ≠ b)
    (hside : 0 < det u v a * det u v b) : HasEmptyConvexNGon 4 P := by
  classical
  have hua : u ≠ a := by rintro rfl; simp at hside
  have hub : u ≠ b := by rintro rfl; simp at hside
  have hva : v ≠ a := by rintro rfl; simp at hside
  have hvb : v ≠ b := by rintro rfl; simp at hside
  let Q : Finset ℝ² := {u, v, a, b}
  have hc : Q.card = 4 :=
    Finset.card_eq_four.mpr ⟨u, v, a, b, huv, hua, hub, hva, hvb, hab, rfl⟩
  have mem (z : ℝ²) : z ∈ Q ↔ z = u ∨ z = v ∨ z = a ∨ z = b := by simp [Q]
  have hs : (Q : Set ℝ²) ⊆ P := by
    intro z hz
    rcases (mem z).mp hz with rfl | rfl | rfl | rfl
    exacts [hu, hv, vertices_subset ha, vertices_subset hb]
  have hpos : 0 < det u v a * det u v a := mul_self_pos.mpr (left_ne_zero_of_mul hside.ne')
  have hed : ∀ z ∈ (Q : Set ℝ²), z = u ∨ z = v ∨ 0 < det u v a * det u v z := by
    intro z hz
    rcases (mem z).mp hz with h | h | rfl | rfl
    exacts [.inl h, .inr (.inl h), .inr (.inr hpos), .inr (.inr hside)]
  apply empty_of_omitted_vertices hc hs
  · intro x hx
    rcases (mem x).mp hx with rfl | rfl | rfl | rfl
    · exact endpoint huv (det_left _ _) (det_right _ _) hed
    · exact endpoint huv.symm (det_right _ _) (det_left _ _)
        (fun z hz => or_left_comm.mp (hed z hz))
    · exact vertex_indep ha hs
    · exact vertex_indep hb hs
  · intro z hz hnot
    rcases hcover z hz with h | h | h
    · exact (hnot ((mem z).mpr (.inl h))).elim
    · exact (hnot ((mem z).mpr (.inr (.inl h)))).elim
    · exact h

/-- Works both when the three marks are all vertices and when a fourth vertex is unmarked. -/
private lemma from_marks {P T : Finset ℝ²} (hc : P.card = 5)
    (hg : NonTrilinear (P : Set ℝ²)) (ht : T.card = 3)
    (hvtx : (T : Set ℝ²) ⊆ vertices P) : HasEmptyConvexNGon 4 P := by
  classical
  have hsub : T ⊆ P := Finset.coe_subset.mp (hvtx.trans vertices_subset)
  have hc' : (P \ T).card = 2 := by rw [Finset.card_sdiff_of_subset hsub, hc, ht]
  obtain ⟨u, v, huv, huv'⟩ := Finset.card_eq_two.mp hc'
  have hu : u ∈ P ∧ u ∉ T := Finset.mem_sdiff.mp (by rw [huv']; simp)
  have hv : v ∈ P ∧ v ∉ T := Finset.mem_sdiff.mp (by rw [huv']; simp)
  have hcover : ∀ z ∈ (P : Set ℝ²), z = u ∨ z = v ∨ z ∈ vertices P := by
    intro z hz
    by_cases h : z ∈ T
    · exact .inr (.inr (hvtx h))
    have hm : z ∈ P \ T := Finset.mem_sdiff.mpr ⟨hz, h⟩
    rw [huv', Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.imp_right Or.inl
  have hdet (z : ℝ²) (hz : z ∈ T) : det u v z ≠ 0 := by
    intro he
    exact hg hu.1 hv.1 (hsub hz) huv (ne_of_mem_of_not_mem hz hv.2).symm
      (ne_of_mem_of_not_mem hz hu.2).symm (collinear_of_det_zero huv he)
  obtain ⟨a, b, c, ha, hb, hc'', hab, hac, hbc⟩ :=
    Finset.two_lt_card_iff.mp (show 2 < T.card by omega)
  rcases same_side (hdet a ha) (hdet b hb) (hdet c hc'') with h | h | h
  · exact from_same_side hu.1 hv.1 huv hcover (hvtx ha) (hvtx hb) hab h
  · exact from_same_side hu.1 hv.1 huv hcover (hvtx ha) (hvtx hc'') hac h
  · exact from_same_side hu.1 hv.1 huv hcover (hvtx hb) (hvtx hc'') hbc h

/-- Any five points in general position contain an empty convex quadrilateral. -/
theorem five (P : Finset ℝ²) (hc : P.card = 5) (hg : NonTrilinear (P : Set ℝ²)) :
    HasEmptyConvexNGon 4 P := by
  classical
  let hf : (vertices P).Finite := P.finite_toSet.subset vertices_subset
  let V := hf.toFinset
  have hV : (V : Set ℝ²) = vertices P := hf.coe_toFinset
  have hsub : V ⊆ P := Finset.coe_subset.mp (hV.subset.trans vertices_subset)
  have hlo : 3 ≤ V.card := by
    rw [← Set.ncard_coe_finset, hV]
    exact three_vertices hc hg
  have hhi := Finset.card_le_card hsub
  have hcases : V.card = 5 ∨ V.card = 4 ∨ V.card = 3 := by omega
  rcases hcases with h5 | h4 | h3
  · -- Every point is extreme, so any four work.
    have heq : V = P := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [heq] at hV
    obtain ⟨Q, hQ, hQc⟩ := Finset.exists_subset_card_eq (show 4 ≤ P.card by omega)
    have hQP := Finset.coe_subset.mpr hQ
    exact empty_of_omitted_vertices hQc hQP
      (fun _ hx => vertex_indep (hV.subset (hQP hx)) hQP)
      (fun _ hx _ => hV.subset hx)
  · -- Leave one vertex unmarked along with the nonvertex.
    obtain ⟨T, ht, ht'⟩ := Finset.exists_subset_card_eq (show 3 ≤ V.card by omega)
    exact from_marks hc hg ht' ((Finset.coe_subset.mpr ht).trans hV.subset)
  · -- Mark exactly the three vertices.
    exact from_marks hc hg h3 hV.subset

end Erdos216.Plane
