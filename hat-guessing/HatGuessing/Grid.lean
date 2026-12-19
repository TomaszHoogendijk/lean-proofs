module

public import HatGuessing.Words

/-!
# Choosing a block for the deletion

The six natural numbers are the signatures (x,u), (y,v), (z,w) of the
three successive blocks. A move decrements one close count and increments
the corresponding open count. The inverse selects the block from these
updated signatures alone.
-/

@[expose] public section

namespace HatMatching

inductive Move where
  | left
  | middle
  | right
  | stop
  deriving DecidableEq

/-- On the exceptional rectangle follow the path down the last column and
then along the bottom to (1,0). Elsewhere use the last unmatched close. -/
def step (x u y v z w : ℕ) : Move :=
  if y + v = x + u + (z + w) then
    if u = 0 ∧ 0 < z then .right
    else if z = 0 ∧ 1 < x then .left
    else if x = 1 ∧ z = 0 then .stop
    else .middle
  else
    if x + (y - u) < w then .right
    else if u < y then .middle
    else if 0 < x then .left
    else .stop

variable {x u y v z w : ℕ}

/-- A stop identifies either the ordinary balanced case with a survivor in
the first block, or the end of the exceptional path with one in the middle. -/
theorem step_spec (h : x + y + z = u + v + w) (hi : 0 < x + u) :
    (step x u y v z w = .left ∧ 0 < x) ∨
    (step x u y v z w = .middle ∧ 0 < y) ∨
    (step x u y v z w = .right ∧ 0 < z) ∨
    (x = 0 ∧ w = 0 ∧ y < u ∧ 0 < z) ∨
    (x = 1 ∧ z = 0 ∧ v = 1 ∧ y = w + u) := by
  unfold step
  split_ifs <;> simp <;> omega

/-- Test the possible predecessors of a view, in order. The default does
not matter on a view which is not the image of any deletion. -/
def back (x u y v z w : ℕ) : Move :=
  if 0 < u ∧ step (x+1) (u-1) y v z w = .left then .left
  else if 0 < v ∧ step x u (y+1) (v-1) z w = .middle then .middle
  else .right

theorem back_left (h : step x u y v z w = .left) (hx : 0 < x) :
    back (x-1) (u+1) y v z w = .left := by
  simp [back, Nat.sub_add_cancel hx, h]

theorem back_middle (h : step x u y v z w = .middle) (hy : 0 < y) :
    back x u (y-1) (v+1) z w = .middle := by
  have hn : ¬ (0 < u ∧ step (x+1) (u-1) (y-1) (v+1) z w = .left) := by
    rintro ⟨hu, he⟩
    unfold step at h he
    split_ifs at h he <;> first | contradiction | omega
  unfold back
  rw [ite_eq_right hn, Nat.sub_add_cancel hy, Nat.add_sub_cancel]
  simp [h]

theorem back_right (h : step x u y v z w = .right) (hz : 0 < z) (hi : 0 < x + u) :
    back x u y v (z-1) (w+1) = .right := by
  have hl : ¬ (0 < u ∧ step (x+1) (u-1) y v (z-1) (w+1) = .left) := by
    rintro ⟨hu, he⟩
    unfold step at h he
    split_ifs at h he <;> first | contradiction | omega
  have hm : ¬ (0 < v ∧ step x u (y+1) (v-1) (z-1) (w+1) = .middle) := by
    rintro ⟨hv, he⟩
    unfold step at h he
    split_ifs at h he <;> first | contradiction | omega
  unfold back
  rw [ite_eq_right hl, ite_eq_right hm]

variable {α : Type*} [DecidableEq α] {S : Finset α} {L R Q : List α}

/-- The clique's guess on the long-gap branch. -/
def readThree (d : α) (L R Q : List α) (T : Finset α) : α :=
  match back (red T L).1 (red T L).2 (red T R).1 (red T R).2 (red T Q).1 (red T Q).2 with
  | .left => first T d L
  | .middle => first T d R
  | .right => first T d Q
  | .stop => d

theorem three_cases (d : α) (nd : (L ++ R ++ Q).Nodup)
    (hl : red S L = (x, u)) (hr : red S R = (y, v)) (hq : red S Q = (z, w))
    (h : x + y + z = u + v + w) (hi : 0 < x + u) :
    (∃ c ∈ S, readThree d L R Q (S.erase c) = c) ∨
    (x = 0 ∧ w = 0 ∧ y < u ∧ 0 < z) ∨
    (x = 1 ∧ z = 0 ∧ v = 1 ∧ y = w + u) := by
  have dlr := nd.of_append_left.disjoint
  have dlq := (List.disjoint_append_left.mp nd.disjoint).1
  have drq := (List.disjoint_append_left.mp nd.disjoint).2
  rcases step_spec h hi with ⟨hs, hp⟩ | ⟨hs, hp⟩ | ⟨hs, hp⟩ | stop
  · obtain ⟨c, hc, hL, hf, he⟩ := delete_close d nd.of_append_left.of_append_left hl hp
    refine Or.inl ⟨c, hc, ?_⟩
    unfold readThree
    rw [he, red_erase (dlr hL), red_erase (dlq hL), hr, hq]
    simp only [back_left hs hp, hf]
  · obtain ⟨c, hc, hR, hf, he⟩ := delete_close d nd.of_append_left.of_append_right hr hp
    refine Or.inl ⟨c, hc, ?_⟩
    unfold readThree
    rw [he, red_erase (dlr.symm hR), red_erase (drq hR), hl, hq]
    simp only [back_middle hs hp, hf]
  · obtain ⟨c, hc, hQ, hf, he⟩ := delete_close d nd.of_append_right hq hp
    refine Or.inl ⟨c, hc, ?_⟩
    unfold readThree
    rw [he, red_erase (dlq.symm hQ), red_erase (drq.symm hQ), hl, hr]
    simp only [back_right hs hp hi, hf]
  · exact Or.inr stop

end HatMatching
