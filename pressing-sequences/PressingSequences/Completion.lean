import PressingSequences.Basic

/-!
# Choosing a diagonal for a prescribed first press

To construct examples we work backwards. A symmetric matrix supplies the
edge colors. Its diagonal is discarded by `paint`. On an active set of
vertices, we may pick a first pivot and then finish on the smaller set.
-/

namespace Pressing

variable {V : Type*} [DecidableEq V] {A B : Coloring V} {s : Finset V} {v : V}

/-- Give a matrix new vertex colors, keeping all off-diagonal entries. -/
def paint (A : Coloring V) (c : V → ZMod 3) : Coloring V :=
  Matrix.of fun i j => if i = j then c i else A i j

@[simp] theorem paint_diag (A : Coloring V) (c : V → ZMod 3) (i : V) :
    paint A c i i = c i := by simp [paint]

theorem paint_off (A : Coloring V) (c : V → ZMod 3) {i j : V} (h : i ≠ j) :
    paint A c i j = A i j := by simp [paint, h]

theorem paint_symm (h : A.IsSymm) (c : V → ZMod 3) : (paint A c).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  by_cases hij : i = j
  · subst j
    rfl
  · rw [paint_off _ _ hij, paint_off _ _ (Ne.symm hij), h.apply i j]

/-- Repainting the diagonal preserves symmetry and the support graph. -/
theorem Realizes.paint {Γ : SimpleGraph V} {c : V → ZMod 3} (h : Realizes Γ c A)
    (d : V → ZMod 3) : Realizes Γ d (Pressing.paint A d) where
  symm := paint_symm h.symm d
  diag := paint_diag A d
  support := by
    intro i j hij
    rw [paint_off _ _ hij, h.support hij]

/-- Off-diagonal entries resulting from a unit pivot at v. Other input
diagonal entries have no effect on these entries. -/
def eliminate (A : Coloring V) (v : V) : Coloring V :=
  press (paint A (fun _ => 1)) v

theorem eliminate_symm (h : A.IsSymm) (v : V) : (eliminate A v).IsSymm :=
  press_symm (paint_symm h _) v

theorem eliminate_apply (A : Coloring V) {i j : V} (hij : i ≠ j) (hi : i ≠ v) (hj : j ≠ v) :
    eliminate A v i j = A i j - A i v * A j v := by
  rw [eliminate, press_apply, paint_diag, div_one, paint_off _ _ hij, paint_off _ _ hi,
    paint_off _ _ hj]

/-- Undo the change in the diagonal caused by pressing v. -/
def restore (A : Coloring V) (v : V) (c : V → ZMod 3) (i : V) : ZMod 3 :=
  if i = v then 1 else c i + A i v ^ 2

@[simp] theorem restore_self (A : Coloring V) (v : V) (c : V → ZMod 3) :
    restore A v c v = 1 := by simp [restore]

theorem press_restore (A : Coloring V) {c : V → ZMod 3} (hc : c v = 0) :
    press (paint A (restore A v c)) v = paint (eliminate A v) c := by
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i = v
    · subst i
      simp [press_apply, hc]
    · rw [press_apply, paint_diag, paint_diag, paint_diag, restore_self, div_one,
        paint_off _ _ hi]
      simp [restore, hi, sq]
  · rw [paint_off _ _ hij, eliminate, press_apply, press_apply, paint_off _ _ hij,
      paint_off _ _ hij, paint_diag, paint_diag, restore_self]
    have hcol (x : V) : paint A (restore A v c) x v = paint A (fun _ => 1) x v := by
      by_cases h : x = v
      · simp [h]
      · rw [paint_off _ _ h, paint_off _ _ h]
    rw [hcol, hcol]

/-- Outside the active set every off-diagonal row is zero. -/
def Inside (s : Finset V) (A : Coloring V) : Prop :=
  ∀ i, i ∉ s → ∀ j, i ≠ j → A i j = 0

/-- Only active vertices can be assigned a nonzero color. -/
def OnSet (s : Finset V) (c : V → ZMod 3) : Prop :=
  ∀ i, i ∉ s → c i = 0

theorem Inside.eliminate (hs : Inside s A) (ha : A.IsSymm) (v : V) :
    Inside (s.erase v) (Pressing.eliminate A v) := by
  intro i hi j hij
  rw [Pressing.eliminate, press_apply, paint_diag, div_one, paint_off _ _ hij]
  by_cases hiv : i = v
  · subst i
    rw [paint_diag, one_mul, paint_off _ _ hij.symm, ha.apply v j, sub_self]
  · have his : i ∉ s := fun h => hi (Finset.mem_erase.mpr ⟨hiv, h⟩)
    rw [paint_off _ _ hiv, hs i his v hiv, hs i his j hij, zero_mul, sub_zero]

theorem OnSet.restore (hs : Inside s A) (hv : v ∈ s) {c : V → ZMod 3}
    (hc : OnSet (s.erase v) c) : OnSet s (Pressing.restore A v c) := by
  intro i hi
  have hiv : i ≠ v := fun h => hi (h.symm ▸ hv)
  have hc' := hc i (fun h => hi (Finset.mem_of_mem_erase h))
  simp [Pressing.restore, hiv, hc', hs i hi v hiv]

theorem successful_restore (A : Coloring V) {c : V → ZMod 3} (hc : c v = 0) (vs : List V) :
    Successful (paint A (restore A v c)) (v :: vs) ↔ Successful (paint (eliminate A v) c) vs := by
  rw [successful_cons, positive_iff, paint_diag, restore_self, press_restore A hc,
    and_iff_right rfl]

/-- A successful ordering of exactly the active vertices, with all inactive
vertices assigned color zero. -/
structure Completion (s : Finset V) (A : Coloring V) (c : V → ZMod 3) (vs : List V) : Prop where
  colors : OnSet s c
  nodup : vs.Nodup
  vertices : vs.toFinset = s
  success : Successful (paint A c) vs

/-- Prepending a prescribed first pivot fixes its color and determines how to
change the other colors. -/
theorem Completion.cons (hs : Inside s A) (hv : v ∈ s) {c : V → ZMod 3} {vs : List V}
    (h : Completion (s.erase v) (eliminate A v) c vs) :
    Completion s A (restore A v c) (v :: vs) where
  colors := h.colors.restore hs hv
  nodup := List.nodup_cons.mpr ⟨by
    rw [← List.mem_toFinset, h.vertices]
    exact Finset.notMem_erase _ _, h.nodup⟩
  vertices := by rw [List.toFinset_cons, h.vertices, Finset.insert_erase hv]
  success := (successful_restore A (h.colors v (Finset.notMem_erase _ _)) vs).mpr h.success

/-- The diagonal-completion part of Proposition 2, for any prescribed order. -/
theorem complete_order (ha : A.IsSymm) (vs : List V) (hn : vs.Nodup)
    (hs : Inside vs.toFinset A) :
    ∃ c, Completion vs.toFinset A c vs := by
  induction vs generalizing A with
  | nil =>
    refine ⟨0, fun _ _ => rfl, hn, rfl, (successful_nil _).mpr ?_⟩
    ext i j
    by_cases hij : i = j
    · simp [hij]
    · rw [paint_off _ _ hij, hs i (by simp) j hij, Matrix.zero_apply]
  | cons v vs ih =>
    obtain ⟨hv, hvs⟩ := List.nodup_cons.mp hn
    have herase : (v :: vs).toFinset.erase v = vs.toFinset := by
      rw [List.toFinset_cons, Finset.erase_insert (by simpa using hv)]
    have hs' := hs.eliminate ha v
    rw [herase] at hs'
    obtain ⟨c, hc⟩ := ih (eliminate_symm ha v) hvs hs'
    refine ⟨restore A v c, Completion.cons hs (v := v) (by simp) ?_⟩
    rwa [herase]

/-- Two sets of edge colors distinguished by a common diagonal and a full order. -/
def Distinguishable (s : Finset V) (A B : Coloring V) : Prop :=
  ∃ (c : V → ZMod 3) (vs : List V), Completion s A c vs ∧ ¬ Successful (paint B c) vs

/-- A distinguishing order after a common pivot lifts to a distinguishing
order before the pivot whenever the two pivot columns agree. -/
theorem Distinguishable.lift (hs : Inside s A) (hv : v ∈ s) (hcol : ∀ i, A i v = B i v)
    (h : Distinguishable (s.erase v) (eliminate A v) (eliminate B v)) :
    Distinguishable s A B := by
  obtain ⟨c, vs, hc, hfail⟩ := h
  refine ⟨_, _, hc.cons hs hv, ?_⟩
  have heq : restore A v c = restore B v c := by
    funext i
    simp only [restore, hcol]
  rwa [heq, successful_restore B (hc.colors v (Finset.notMem_erase _ _))]

/-- If v and then u are legal, the original color at u recovers the square
of the edge color between them. -/
private theorem second_pivot {u : V} (huv : u ≠ v) {c : V → ZMod 3} {vs : List V}
    (h : Successful (paint A c) (v :: u :: vs)) : c u - A u v ^ 2 = 1 := by
  rw [successful_cons, positive_iff, paint_diag, successful_cons, positive_iff,
    press_apply, paint_diag, paint_diag, paint_off _ _ huv] at h
  simpa only [h.1, div_one, sq] using h.2.1

/-- Different edge squares can be detected by prescribing the first two pivots. -/
theorem distinguish_of_ne_sq {u : V} (hs : Inside s A) (ha : A.IsSymm)
    (hu : u ∈ s) (hv : v ∈ s) (huv : u ≠ v) (hne : A u v ^ 2 ≠ B u v ^ 2) :
    Distinguishable s A B := by
  let t := (s.erase v).erase u
  have hs' := hs.eliminate ha v
  have ha' := eliminate_symm ha v
  have ht : Inside t (eliminate (eliminate A v) u) := hs'.eliminate ha' u
  obtain ⟨c, hc⟩ := complete_order (eliminate_symm ha' u) t.toList t.nodup_toList
    (by simpa using ht)
  rw [Finset.toList_toFinset] at hc
  have h := (hc.cons hs' (Finset.mem_erase.mpr ⟨huv, hu⟩)).cons hs hv
  refine ⟨_, _, h, fun h' => hne ?_⟩
  exact sub_right_inj.mp ((second_pivot huv h.success).trans (second_pivot huv h').symm)

end Pressing
