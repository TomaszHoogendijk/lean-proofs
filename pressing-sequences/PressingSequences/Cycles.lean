import PressingSequences.Completion
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Ring

/-!
# Detecting the sign of a non-bridge edge

For an edge `uv`, measure distances to `v` in the graph with `uv` deleted.
Press internal vertices of a shortest remaining path from `u` to `v`. The
invariant below uses distance levels to exclude chords. It imposes no
conditions on edges joining two vertices of the same level.
-/

namespace Pressing

open SimpleGraph

section Distance

variable {V : Type*} {H : SimpleGraph V} {u v x : V} {k : ℕ} {A B : Coloring V}

private theorem closer (hx : H.dist x v = k + 1) :
    ∃ y, H.Adj x y ∧ H.dist y v = k := by
  obtain ⟨p, hp⟩ := exists_walk_of_dist_ne_zero (show H.dist x v ≠ 0 by omega)
  cases p with
  | nil => simp at hx
  | cons hxy p =>
    refine ⟨_, hxy, ?_⟩
    have hle := dist_le p
    have htri := hxy.reachable.dist_triangle_left v
    rw [dist_eq_one_iff_adj.mpr hxy] at htri
    rw [Walk.length_cons] at hp
    omega

private theorem adjacent_bound {i j : V} (h : H.Adj i j) (v : V) :
    H.dist i v ≤ H.dist j v + 1 := by
  have ht := h.reachable.dist_triangle_left v
  rwa [dist_eq_one_iff_adj.mpr h, Nat.add_comm] at ht

/-- Edges running between different levels up to k still have the original support. -/
private def Levels (H : SimpleGraph V) (v : V) (k : ℕ) (A : Coloring V) : Prop :=
  ∀ ⦃i j⦄, H.dist j v < H.dist i v → H.dist i v ≤ k → (A j i ≠ 0 ↔ H.Adj i j)

private theorem Levels.zero (h : Levels H v k A) {i j : V}
    (hgap : H.dist j v + 1 < H.dist i v) (hi : H.dist i v ≤ k) :
    A j i = 0 := by
  by_contra hn
  exact (not_le_of_gt hgap) (adjacent_bound ((h (by omega) hi).mp hn) v)

/-- Over F₃ the edge values may differ only by sign if they have equal square.
A common nonzero correction makes their squares different. -/
private theorem correction {a b t : ZMod 3} (hab : a ≠ b) (hs : a ^ 2 = b ^ 2) (ht : t ≠ 0) :
    (a - t) ^ 2 ≠ (b - t) ^ 2 := by
  intro he
  have h : 2 * t * (a - b) = 0 := by
    calc
      _ = (a ^ 2 - b ^ 2) - ((a - t) ^ 2 - (b - t) ^ 2) := by ring
      _ = 0 := by rw [he, hs, sub_self, sub_self, sub_self]
  exact mul_ne_zero (mul_ne_zero (by decide : (2 : ZMod 3) ≠ 0) ht) (sub_ne_zero.mpr hab) h

variable [DecidableEq V]

/-- At the next step every entry between two different lower levels is
unchanged. The lower endpoint was too far from the pivot to be adjacent. -/
private theorem Levels.step (h : Levels H v (k + 1) A) (hx : H.dist x v = k + 1) :
    Levels H v k (eliminate A x) := by
  intro i j hji hi
  have hji' : j ≠ i := by rintro rfl; omega
  have hjx : j ≠ x := by rintro rfl; omega
  have hix : i ≠ x := by rintro rfl; omega
  have hz : A j x = 0 := h.zero (by omega) (by omega)
  rw [eliminate_apply _ hji' hjx hix, hz, zero_mul, sub_zero]
  exact h hji (by omega)

/-- Columns other than the two ends of the chosen edge are identical. -/
private def AgreeAway (u v : V) (A B : Coloring V) : Prop :=
  ∀ i j, j ≠ u → j ≠ v → A i j = B i j

private theorem AgreeAway.step (h : AgreeAway u v A B) (hxu : x ≠ u) (hxv : x ≠ v) :
    AgreeAway u v (eliminate A x) (eliminate B x) := by
  intro i j hju hjv
  simp only [eliminate, press_apply, paint, Matrix.of_apply, h i j hju hjv, h i x hxu hxv,
    h j x hxu hxv, h x x hxu hxv]

/-- The current edge from u to x is nonzero, and x has distance k+1 to v.
Apart from v, no vertex closer than x is yet joined to u. One unit pivot
either detects the sign change or moves the nonzero edge one level closer. -/
private theorem detect {s : Finset V} (huv : u ≠ v) (hs : Inside s A) (ha : A.IsSymm)
    (hu : u ∈ s) (hv : v ∈ s) (agree : AgreeAway u v A B) (diff : A u v ≠ B u v)
    (hx : H.dist x v = k + 1) (hu' : k + 1 < H.dist u v)
    (link : A u x ≠ 0) (gap : ∀ z, z ≠ v → H.dist z v < k + 1 → A u z = 0)
    (levels : Levels H v (k + 1) A) :
    Distinguishable s A B := by
  induction k using Nat.strong_induction_on generalizing s x A B with
  | h k ih =>
    by_cases hsq : A u v ^ 2 = B u v ^ 2
    case neg => exact distinguish_of_ne_sq hs ha hu hv huv hsq
    have hxu : x ≠ u := by rintro rfl; omega
    have hxv : x ≠ v := by rintro rfl; simp at hx
    have hxs : x ∈ s := by
      by_contra hn
      exact link ((ha.apply x u).trans (hs x hn u hxu))
    -- Prepend x to the order found on the smaller active set.
    have col (i) := agree i x hxu hxv
    apply Distinguishable.lift hs hxs col
    have hs' := hs.eliminate ha x
    have ha' := eliminate_symm ha x
    have hum := Finset.mem_erase.mpr ⟨hxu.symm, hu⟩
    have hvm := Finset.mem_erase.mpr ⟨hxv.symm, hv⟩
    have hv0 : H.dist v v = 0 := by simp
    cases k with
    | zero =>
      -- x is now adjacent to both endpoints of the changed edge.
      have hvx : A v x ≠ 0 :=
        (levels (by omega) (by omega)).mpr (dist_eq_one_iff_adj.mp hx)
      apply distinguish_of_ne_sq hs' ha' hum hvm huv
      rw [eliminate_apply _ huv hxu.symm hxv.symm, eliminate_apply _ huv hxu.symm hxv.symm,
        ← col u, ← col v]
      exact correction diff hsq (mul_ne_zero link hvx)
    | succ k =>
      -- x has no edge to v yet. Pressing it creates the next link u–y.
      obtain ⟨y, hxy, hy⟩ := closer hx
      have hyu : y ≠ u := by rintro rfl; omega
      have hyv : y ≠ v := by rintro rfl; omega
      have hyx : A y x ≠ 0 := (levels (by omega) (by omega)).mpr hxy
      have link' : eliminate A x u y ≠ 0 := by
        rw [eliminate_apply _ hyu.symm hxu.symm hxy.ne.symm, gap y hyv (by omega), zero_sub]
        exact neg_ne_zero.mpr (mul_ne_zero link hyx)
      have gap' (z : V) (hzv : z ≠ v) (hz : H.dist z v < k + 1) :
          eliminate A x u z = 0 := by
        have hzu : z ≠ u := by rintro rfl; omega
        have hzx : z ≠ x := by rintro rfl; omega
        have hz0 : A z x = 0 := levels.zero (by omega) (by omega)
        rw [eliminate_apply _ hzu.symm hxu.symm hzx, hz0, mul_zero, sub_zero, gap z hzv (by omega)]
      have diff' : eliminate A x u v ≠ eliminate B x u v := by
        rw [eliminate_apply _ huv hxu.symm hxv.symm, eliminate_apply _ huv hxu.symm hxv.symm,
          ← col u, ← col v]
        exact fun he => diff (sub_left_inj.mp he)
      exact ih k (Nat.lt_succ_self k) hs' ha' hum hvm (agree.step hxu hxv) diff' hy (by omega)
        link' gap' (levels.step hx)

/-- For *any* choice of edge colors, changing just one non-bridge edge
can be detected by choosing vertex colors and a full pressing order. -/
theorem distinguish_nonbridge [Fintype V] {Γ : SimpleGraph V} {c : V → ZMod 3}
    (hA : Realizes Γ c A) (huv : Γ.Adj u v) (hb : ¬ Γ.IsBridge s(u, v))
    (diff : A u v ≠ B u v) (same : ∀ i j, s(i, j) ≠ s(u, v) → A i j = B i j) :
    Distinguishable Finset.univ A B := by
  let H := Γ.deleteEdges {s(u, v)}
  have reach : H.Reachable u v := not_not.mp (mt isBridge_iff.mpr hb)
  have noEdge : ¬ H.Adj u v := by simp [H]
  have hlen := reach.one_lt_dist_of_ne_of_not_adj huv.ne noEdge
  obtain ⟨k, hk⟩ : ∃ k, H.dist u v = k + 1 + 1 := ⟨H.dist u v - 2, by omega⟩
  obtain ⟨x, hux, hx⟩ := closer hk
  have ha : Γ.Adj u x := (deleteEdges_adj.mp hux).1
  have agree : AgreeAway u v A B := by
    intro i j hju hjv
    apply same
    simp [hju, hjv]
  have gap (z : V) (hzv : z ≠ v) (hz : H.dist z v < k + 1) : A u z = 0 := by
    have huz : u ≠ z := by rintro rfl; omega
    by_contra hn
    have e : H.Adj u z := deleteEdges_adj.mpr ⟨(hA.support huz).mp hn, by
      simp [hzv, huv.ne]⟩
    have := adjacent_bound e v
    omega
  have levels : Levels H v (k + 1) A := by
    intro i j hji hi
    have hji' : j ≠ i := by rintro rfl; omega
    have hiu : i ≠ u := by rintro rfl; omega
    have hju : j ≠ u := by rintro rfl; omega
    rw [hA.support hji', adj_comm, deleteEdges_adj]
    simp [hiu, hju]
  exact detect huv.ne (by simp [Inside]) hA.symm (Finset.mem_univ _) (Finset.mem_univ _)
    agree diff hx (by omega) ((hA.support ha.ne).mpr ha) gap levels

end Distance

variable {V : Type*} [Finite V] {Γ : SimpleGraph V} {u v : V}

/-- A counterexample using just the sign of a specified non-bridge edge.
The two matrices agree everywhere else. The distinguishing list is a permutation. -/
theorem nonbridge_counterexample (huv : Γ.Adj u v) (hb : ¬ Γ.IsBridge s(u, v)) :
    ∃ (c : V → ZMod 3) (G G' : Coloring V) (vs : List V),
      Realizes Γ c G ∧ Realizes Γ c G' ∧
      G u v = 1 ∧ G' u v = -1 ∧ (∀ i j, s(i, j) ≠ s(u, v) → G i j = G' i j) ∧
      vs.Nodup ∧ (∀ i, i ∈ vs) ∧ Successful G vs ∧ ¬ Successful G' vs := by
  classical
  let _ := Fintype.ofFinite V
  let M := fun a : ZMod 3 => Matrix.of fun i j =>
    if Γ.Adj i j then (if s(i, j) = s(u, v) then a else 1) else 0
  have real (a : ZMod 3) (ha : a ≠ 0) : Realizes Γ 0 (M a) := by
    constructor
    · apply Matrix.IsSymm.ext
      intro i j
      simp only [M, Matrix.of_apply, Γ.adj_comm j i,
        show s(j, i) = s(i, j) from Sym2.eq_swap]
    · intro i
      simp [M]
    · intro i j _
      simp only [M, Matrix.of_apply]
      split
      · rename_i he
        refine iff_of_true ?_ he
        split
        · exact ha
        · exact one_ne_zero
      · rename_i he
        exact iff_of_false (not_not.mpr rfl) he
  have same (i j) (h : s(i, j) ≠ s(u, v)) : M 1 i j = M (-1) i j := by
    simp only [M, Matrix.of_apply, h, ↓reduceIte]
  have diff : M 1 u v ≠ M (-1) u v := by
    simpa [M, huv] using (by decide : (1 : ZMod 3) ≠ -1)
  have hA := real 1 one_ne_zero
  have hB := real (-1) (neg_ne_zero.mpr one_ne_zero)
  obtain ⟨c, vs, hc, hfail⟩ := distinguish_nonbridge hA huv hb diff same
  refine ⟨c, _, _, vs, hA.paint c, hB.paint c, ?_, ?_, ?_, hc.nodup, ?_, hc.success, hfail⟩
  · rw [paint_off _ _ huv.ne]
    simp [M, huv]
  · rw [paint_off _ _ huv.ne]
    simp [M, huv]
  · intro i j h
    simp only [paint, Matrix.of_apply, same i j h]
  · intro i
    rw [← List.mem_toFinset, hc.vertices]
    exact Finset.mem_univ _

/-- Proposition 4. Every edge in an edge-indifferent graph is a bridge. -/
theorem edgeIndifferent_acyclic (Γ : SimpleGraph V) (h : EdgeIndifferent Γ) :
    Γ.IsAcyclic := by
  apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
  intro u v huv
  by_contra hb
  obtain ⟨c, G, G', vs, hG, hG', _, _, _, _, _, hs, hf⟩ := nonbridge_counterexample huv hb
  have hm : vs ∈ successfulSequences G := hs
  rw [h c G G' hG hG'] at hm
  exact hf hm

end Pressing
