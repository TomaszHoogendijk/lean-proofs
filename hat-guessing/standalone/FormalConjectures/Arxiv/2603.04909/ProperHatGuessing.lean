/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import FormalConjecturesUtil

/-!
# The proper hat guessing number

In the hat guessing game on a graph $G$, an adversary gives every vertex a hat colour from $q$
colours. Each vertex sees the colours of its neighbours and guesses its own colour. The players
choose their strategy in advance and win if at least one vertex guesses correctly. In the proper
version the adversary may only use proper colourings, so adjacent vertices get different colours.
The proper hat guessing number $\mathrm{HG}_P(G)$ is the largest $q$ for which the players have a
winning strategy.

The paper shows $\mathrm{HG}_P(K_n) = 2n - 1$ for $n \ge 2$. For $K_n - e$, the complete graph minus
an edge, it shows that $\mathrm{HG}_P$ is $2n - 3$ or $2n - 2$, and asks which.

*Reference:* [arxiv/2603.04909](https://arxiv.org/abs/2603.04909)
**Hat guessing with proper colorings**
by *Sam Adriaensen, Peter Bentley, Anurag Bishnoi, Wouter Cames van Batenburg, Michael Kreiger,
Lars van der Kuil, Saptarshi Mandal, Anurag Ramachandran and James Tuite*
-/

@[expose] public section

/-!
# Parenthesis cancellation on a list of colours

A used colour is a close. An unused one is an open. The signature counts
unmatched closes and then unmatched opens. The inverse of deleting the last
unmatched close is to use the first unmatched open.
-/

namespace HatMatching

variable {α : Type*} [DecidableEq α]

/-- Combine two signatures, cancelling across their boundary. -/
def join (p q : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 + (q.1 - p.2), q.2 + (p.2 - q.1))

theorem join_assoc (p q r : ℕ × ℕ) :
    join (join p q) r = join p (join q r) := by
  apply Prod.ext <;> simp only [join] <;> omega

/-- The two counts left after cancellation. -/
def red (S : Finset α) : List α → ℕ × ℕ
  | [] => (0, 0)
  | a :: l => join (if a ∈ S then (1, 0) else (0, 1)) (red S l)

variable {S T : Finset α} {l r w : List α} {a b : α} {x u y v : ℕ}

@[simp] theorem red_nil (S : Finset α) : red S [] = (0, 0) := rfl

theorem red_cons_in (h : a ∈ S) (l : List α) :
    red S (a :: l) = ((red S l).1 + 1, (red S l).2) := by
  simp [red, h, join, Nat.add_comm]

theorem red_cons_out (h : a ∉ S) (l : List α) :
    red S (a :: l) = ((red S l).1 - 1, (red S l).2 + (1 - (red S l).1)) := by
  simp [red, h, join]

theorem red_append (S : Finset α) (l r : List α) :
    red S (l ++ r) = join (red S l) (red S r) := by
  induction l with
  | nil => simp [join]
  | cons a l ih => simp only [List.cons_append, red, ih, join_assoc]

theorem red_cat (hl : red S l = (x, u)) (hr : red S r = (y, v)) :
    red S (l ++ r) = (x + (y - u), v + (u - y)) := by
  rw [red_append, hl, hr]
  rfl

theorem red_erase (h : a ∉ l) (S : Finset α) : red (S.erase a) l = red S l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hne : b ≠ a := fun e => h (by simp [e])
    have hn : a ∉ l := fun e => h (by simp [e])
    simp [red, ih hn, hne]

theorem red_length (S : Finset α) (l : List α) :
    (red S l).1 + l.length = (red S l).2 + 2 * (l.filter (· ∈ S)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : a ∈ S
    · rw [red_cons_in h]
      simp only [List.filter_cons, h, decide_true, ↓reduceIte, List.length_cons]
      omega
    · rw [red_cons_out h]
      simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons]
      omega

theorem red_count (nd : l.Nodup) (hs : ∀ a ∈ S, a ∈ l) :
    (red S l).1 + l.length = (red S l).2 + 2 * S.card := by
  have he : (l.filter (· ∈ S)).toFinset = S := by
    ext a
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨hs a h, h⟩⟩
  have h := List.toFinset_card_of_nodup (nd.filter (fun a => decide (a ∈ S)))
  rw [he] at h
  rw [red_length, h]

/-- Factor at the last unmatched close. -/
theorem split_close (hw : red S w = (x, u)) (hx : 0 < x) :
    ∃ l a r, w = l ++ a :: r ∧ a ∈ S ∧ red S l = (x - 1, 0) ∧ red S r = (0, u) := by
  induction w generalizing x u with
  | nil => simp at hw; omega
  | cons a w ih =>
    obtain ⟨y, v, hy⟩ : ∃ y v, red S w = (y, v) := ⟨_, _, rfl⟩
    by_cases ha : a ∈ S
    · rw [red_cons_in ha, hy, Prod.mk.injEq] at hw
      by_cases h : y = 0
      · exact ⟨[], a, w, rfl, ha, by simp; omega, by rw [hy]; simp; omega⟩
      obtain ⟨l, b, r, e, hb, hl, hr⟩ := ih hy (by omega)
      exact ⟨a :: l, b, r, by rw [e]; rfl, hb,
        by rw [red_cons_in ha, hl]; simp; omega, by rw [hr]; simp; omega⟩
    · rw [red_cons_out ha, hy, Prod.mk.injEq] at hw
      obtain ⟨l, b, r, e, hb, hl, hr⟩ := ih hy (by omega)
      exact ⟨a :: l, b, r, by rw [e]; rfl, hb,
        by rw [red_cons_out ha, hl]; simp; omega, by rw [hr]; simp; omega⟩

/-- Factor at the first unmatched open. -/
theorem split_open (hw : red S w = (x, u)) (hu : 0 < u) :
    ∃ l a r, w = l ++ a :: r ∧ a ∉ S ∧ red S l = (x, 0) ∧ red S r = (0, u - 1) := by
  induction w generalizing x u with
  | nil => simp at hw; omega
  | cons a w ih =>
    obtain ⟨y, v, hy⟩ : ∃ y v, red S w = (y, v) := ⟨_, _, rfl⟩
    by_cases ha : a ∈ S
    · rw [red_cons_in ha, hy, Prod.mk.injEq] at hw
      obtain ⟨l, b, r, e, hb, hl, hr⟩ := ih hy (by omega)
      exact ⟨a :: l, b, r, by rw [e]; rfl, hb,
        by rw [red_cons_in ha, hl]; simp; omega, by rw [hr]; simp; omega⟩
    · rw [red_cons_out ha, hy, Prod.mk.injEq] at hw
      by_cases h : y = 0
      · exact ⟨[], a, w, rfl, ha, by simp; omega, by rw [hy]; simp; omega⟩
      obtain ⟨l, b, r, e, hb, hl, hr⟩ := ih hy (by omega)
      exact ⟨a :: l, b, r, by rw [e]; rfl, hb,
        by rw [red_cons_out ha, hl]; simp; omega, by rw [hr]; simp; omega⟩

/-- Return the first unmatched open, with a default on impossible inputs. -/
def first (S : Finset α) (d : α) : List α → α
  | [] => d
  | a :: w =>
    if a ∉ S ∧ (red S w).1 = 0 then a else first S d w

theorem first_at (d : α) (ha : a ∉ S) (hl : (red S l).2 = 0) (hr : (red S r).1 = 0) :
    first S d (l ++ a :: r) = a := by
  induction l with
  | nil => simp [first, ha, hr]
  | cons b l ih =>
    rw [List.cons_append, first]
    by_cases h : b ∈ S
    · rw [red_cons_in h] at hl
      rw [ite_eq_right (by simp [h])]
      exact ih hl
    · rw [red_cons_out h] at hl
      have hp : (red S (l ++ a :: r)).1 ≠ 0 := by
        rw [red_append, red_cons_out ha]
        simp only [join] at *
        omega
      rw [ite_eq_right (fun e => hp e.2)]
      apply ih
      omega

/-- Deletion is local, preserves the free length and can be undone from the smaller set. -/
theorem delete_close (d : α) (nd : w.Nodup) (hw : red S w = (x, u)) (hx : 0 < x) :
    ∃ c ∈ S, c ∈ w ∧ first (S.erase c) d w = c ∧ red (S.erase c) w = (x - 1, u + 1) := by
  obtain ⟨l, c, r, rfl, hc, hl, hr⟩ := split_close hw hx
  have hn : c ∉ l := fun e => nd.disjoint e List.mem_cons_self
  have hm : c ∉ r := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
  have hl' : red (S.erase c) l = (x - 1, 0) := (red_erase hn S).trans hl
  have hr' : red (S.erase c) r = (0, u) := (red_erase hm S).trans hr
  refine ⟨c, hc, by simp, first_at d (Finset.notMem_erase _ _) (by rw [hl']) (by rw [hr']), ?_⟩
  rw [red_append, red_cons_out (Finset.notMem_erase _ _), hl', hr']
  simp [join]

end HatMatching

/-!
# The two endpoint guesses

The survivors are the two unused colours with balanced gaps between them.
Only the cyclic order matters. First prove that these gaps and their labels
are unique up to swapping, then order them by gap length and by label.
-/

namespace HatMatching

open List

variable {α : Type*} {W P Q L R : List α} {a b c d : α}

theorem rotate_to (h : a ∈ W) : ∃ t, W ~r (a :: t) := by
  obtain ⟨l, r, rfl, _⟩ := List.eq_append_cons_of_mem h
  exact ⟨r ++ l, List.isRotated_append (l := l) (l' := a :: r)⟩

theorem same_start (nd : (a :: P).Nodup) (h : (a :: P) ~r (a :: Q)) : P = Q := by
  obtain ⟨n, e⟩ := h
  have hn := Nat.mod_lt n (show 0 < (a :: P).length by simp)
  rw [← List.rotate_mod] at e
  have he := List.head?_rotate hn
  rw [e, List.getElem?_eq_getElem hn] at he
  have hz : n % (a :: P).length = 0 :=
    nd.eq_of_getElem_eq hn (by simp : 0 < (a :: P).length) (Option.some.inj he.symm)
  rw [hz, List.rotate_zero] at e
  exact (List.cons.inj e).2

theorem same_cut (nd : (P ++ b :: Q).Nodup) (e : P ++ b :: Q = L ++ b :: R) :
    P = L ∧ Q = R := by
  have hb : b ∉ P := fun hm => nd.disjoint hm List.mem_cons_self
  have hb' : b ∉ L := fun hm =>
    (show (L ++ b :: R).Nodup from e ▸ nd).disjoint hm List.mem_cons_self
  rcases List.append_eq_append_iff.mp e with ⟨s, hs, he⟩ | ⟨s, hs, he⟩
  · cases s with
    | nil => simp_all
    | cons t s =>
      have ht := (List.cons.inj he).1
      exact False.elim (hb' (by simp [hs, ht]))
  · cases s with
    | nil => simp_all
    | cons t s =>
      have ht := (List.cons.inj he).1
      exact False.elim (hb (by simp [hs, ht]))

section

variable [DecidableEq α] {S : Finset α}

/-- Two surviving opens with their clockwise gaps. -/
structure Survivors (W : List α) (S : Finset α) (a b : α) (P Q : List α) : Prop where
  rot : W ~r (a :: (P ++ b :: Q))
  left : a ∉ S
  right : b ∉ S
  gap : red S P = (0, 0)
  other : red S Q = (0, 0)

namespace Survivors

theorem flip (h : Survivors W S a b P Q) : Survivors W S b a Q P := by
  refine ⟨h.rot.trans ?_, h.right, h.left, h.other, h.gap⟩
  exact List.isRotated_append (l := a :: P) (l' := b :: Q)

theorem tail (h : Survivors W S a b P Q) : red S (P ++ b :: Q) = (0, 1) := by
  rw [red_append, red_cons_out h.right, h.gap, h.other]
  rfl

theorem outside_gap (h : Survivors W S a b P Q) (nd : W.Nodup)
    (ht : W ~r (c :: L)) (hc : c ∉ S) (hl : (red S L).1 = 0) : c ∉ P := by
  intro hm
  obtain ⟨u, v, rfl, _⟩ := List.eq_append_cons_of_mem hm
  have hrot : W ~r (c :: (v ++ b :: Q ++ a :: u)) := by
    refine h.rot.trans ?_
    simpa only [List.cons_append, List.append_assoc] using
      (List.isRotated_append (l := a :: u) (l' := c :: (v ++ b :: Q)))
  have he := same_start (ht.nodup_iff.mp nd) (ht.symm.trans hrot)
  rw [he, List.append_assoc, red_append] at hl
  have hg := h.gap
  rw [red_append, red_cons_out hc] at hg
  simp only [join, Prod.mk.injEq] at hg hl
  omega

theorem two (h : Survivors W S a b P Q) (nd : W.Nodup)
    (h' : Survivors W S c d L R) : c = a ∨ c = b := by
  have hm := h.rot.mem_iff.mp (h'.rot.mem_iff.mpr List.mem_cons_self)
  have hn : c ∉ P := h.outside_gap nd h'.rot h'.left (by rw [h'.tail])
  have hn' : c ∉ Q := h.flip.outside_gap nd h'.rot h'.left (by rw [h'.tail])
  simpa [hn, hn'] using hm

theorem agree (h : Survivors W S a b P Q) (nd : W.Nodup)
    (h' : Survivors W S a d L R) : b = d ∧ P = L ∧ Q = R := by
  have hd := h.rot.nodup_iff.mp nd
  have he := same_start hd (h.rot.symm.trans h'.rot)
  have hb : first S a (P ++ b :: Q) = b := first_at a h.right (by rw [h.gap]) (by rw [h.other])
  have hd' : first S a (L ++ d :: R) = d := first_at a h'.right (by rw [h'.gap]) (by rw [h'.other])
  rw [he, hd'] at hb
  subst d
  exact ⟨rfl, same_cut hd.of_cons he⟩

end Survivors

end

variable [LinearOrder α] {S : Finset α}

/-- Vertex zero takes the shorter clockwise gap, breaking ties by the smaller label. -/
def orient (a b : α) (P Q : List α) : α × α :=
  if P.length < Q.length ∨ (P.length = Q.length ∧ a < b) then (a, b) else (b, a)

theorem orient_flip (hne : a ≠ b) : orient a b P Q = orient b a Q P := by
  unfold orient
  rcases lt_or_gt_of_ne hne with h | h <;> split_ifs <;> first | rfl | grind

/-- A function of the clique's colour set only. The default is irrelevant on legal views. -/
noncomputable def twins (W : List α) (fallback : α) (S : Finset α) : α × α := by
  classical
  exact if h : ∃ t, ∃ a b P Q, Survivors W S a b P Q ∧ orient a b P Q = t then
    h.choose else (fallback, fallback)

theorem Survivors.guesses (h : Survivors W S a b P Q) (nd : W.Nodup) (fallback : α) :
    twins W fallback S = orient a b P Q := by
  classical
  have hex : ∃ t, ∃ c d L R, Survivors W S c d L R ∧ orient c d L R = t :=
    ⟨_, a, b, P, Q, h, rfl⟩
  unfold twins
  rw [dite_eq_left hex]
  obtain ⟨c, d, L, R, h', e⟩ := hex.choose_spec
  rw [← e]
  rcases h.two nd h' with rfl | rfl
  · obtain ⟨rfl, rfl, rfl⟩ := h.agree nd h'
    rfl
  · obtain ⟨rfl, rfl, rfl⟩ := h.flip.agree nd h'
    apply orient_flip
    intro he
    exact (List.nodup_cons.mp (h'.rot.nodup_iff.mp nd)).1 (by simp [he])

/-- Existence also follows from reducing the linear list, then cancelling across its seam. -/
theorem survivors_exist (nd : W.Nodup) (hs : ∀ a ∈ S, a ∈ W)
    (hlen : W.length = 2 * S.card + 2) : ∃ a b P Q, Survivors W S a b P Q := by
  obtain ⟨x, u, hw⟩ : ∃ x u, red S W = (x, u) := ⟨_, _, rfl⟩
  have hc := red_count nd hs
  rw [hw] at hc
  obtain ⟨l, a, r, rfl, ha, hl, hr⟩ := split_open hw (by omega)
  obtain ⟨p, b, q, rfl, hb, hp, hq⟩ := split_open hr (by omega)
  refine ⟨a, b, p, q ++ l, ?_, ha, hb, hp, ?_⟩
  · simpa only [List.cons_append, List.append_assoc] using
      (List.isRotated_append (l := l) (l' := a :: (p ++ b :: q)))
  · rw [red_cat hq hl]
    simp only [Prod.mk.injEq]
    omega

end HatMatching

/-!
# Choosing a block for the deletion

The six natural numbers are the signatures (x,u), (y,v), (z,w) of the
three successive blocks. A move decrements one close count and increments
the corresponding open count. The inverse selects the block from these
updated signatures alone.
-/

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

/-!
# Matching the missed colour sets to clique views

The inputs to the two endpoints are just the set of clique colours. Every
clique vertex knows the ordered pair of endpoint colours and the set with
its own colour erased. The matching is built separately for each ordered pair.
-/

namespace HatMatching

open List

variable {α : Type*} [LinearOrder α]
variable {W P Q L R : List α} {a b d : α} {S : Finset α} {k x u y v z w : ℕ}

/-- The two endpoint guesses work, or an erasure can be decoded. -/
def Covered (W : List α) (d a b : α) (g : Finset α → α) (S : Finset α) : Prop :=
  (twins W d S).1 = a ∨ (twins W d S).2 = b ∨ ∃ c ∈ S, g (S.erase c) = c

/-- Enough surplus at the end of a short prefix forces an early survivor. -/
theorem early (nd : W.Nodup) (len : W.length = 2*k + 2)
    (rot : W ~r (a :: (P ++ Q))) (ha : a ∉ S)
    (hp : red S P = (0, u)) (hu : 0 < u)
    (hq : red S Q = (u-1, 0)) (hlen : P.length ≤ k) :
    (twins W d S).1 = a := by
  obtain ⟨l, c, r, rfl, hc, hl, hr⟩ := split_open hp hu
  have pair : Survivors W S a c l (r ++ Q) := by
    refine ⟨by simpa using rot, ha, hc, hl, ?_⟩
    rw [red_cat hr hq]
    simp
  have hs := pair.rot.perm.length_eq
  simp only [List.length_cons, List.length_append] at hs hlen
  have hlt : l.length < (r ++ Q).length := by rw [List.length_append]; omega
  rw [pair.guesses nd d]
  unfold orient
  rw [ite_eq_left (Or.inl hlt)]

/-- A free opening beyond a long prefix gives the other endpoint its colour. -/
theorem late (nd : W.Nodup) (len : W.length = 2*k + 2)
    (rot : W ~r (b :: (P ++ Q))) (hb : b ∉ S)
    (hp : red S P = (0, y)) (hq : red S Q = (y, 1)) (hlen : k < P.length) :
    (twins W d S).2 = b := by
  obtain ⟨l, c, r, rfl, hc, hl, hr⟩ := split_open hq (by decide)
  have pair : Survivors W S b c (P ++ l) r := by
    refine ⟨by simpa using rot, hb, hc, ?_, hr⟩
    rw [red_cat hp hl]
    simp
  have hs := pair.rot.perm.length_eq
  simp only [List.length_cons, List.length_append] at hs
  have hlt : r.length < (P ++ l).length := by rw [List.length_append]; omega
  rw [pair.guesses nd d]
  unfold orient
  rw [ite_eq_right (not_or.mpr ⟨not_lt_of_ge hlt.le, fun h => (ne_of_gt hlt) h.1⟩)]

theorem equal_case (nd : W.Nodup) (len : W.length = 2*k + 2)
    (rot : W ~r (a :: P)) (ha : a ∉ S) (card : S.card = k) (hs : ∀ c ∈ S, c ∈ W) :
    Covered W d a a (fun T => first T d P) S := by
  have np := (rot.nodup_iff.mp nd).of_cons
  have hp : ∀ c ∈ S, c ∈ P := by
    intro c hc
    exact (List.mem_cons.mp (rot.mem_iff.mp (hs c hc))).resolve_left
      (fun he => ha (he ▸ hc))
  by_cases hx : 0 < (red S P).1
  · obtain ⟨c, hc, _, hf, _⟩ := delete_close d np (show red S P = (_, _) from rfl) hx
    exact Or.inr (Or.inr ⟨c, hc, hf⟩)
  have hlen := rot.perm.length_eq
  rw [List.length_cons] at hlen
  have hcount := red_count np hp
  have he : red S P = (0, 1) := Prod.ext (by simp; omega) (by simp; omega)
  obtain ⟨l, c, r, rfl, hc, hl, hr⟩ := split_open he (by decide)
  have pair : Survivors W S a c l r := ⟨rot, ha, hc, hl, hr⟩
  unfold Covered
  rw [pair.guesses nd d]
  unfold orient
  split <;> simp

theorem near_case (nd : W.Nodup) (len : W.length = 2*k + 2)
    (rot : W ~r (a :: (P ++ b :: Q))) (ha : a ∉ S) (hb : b ∉ S)
    (np : (P ++ Q).Nodup) (hc : (red S (P ++ Q)).1 = (red S (P ++ Q)).2)
    (hnear : P.length < k ∨ (P.length = k ∧ a < b)) :
    Covered W d a b (fun T => first T d (P ++ Q)) S := by
  by_cases hx : 0 < (red S (P ++ Q)).1
  · obtain ⟨c, hs, _, hf, _⟩ := delete_close d np (show red S (P ++ Q) = (_, _) from rfl) hx
    exact Or.inr (Or.inr ⟨c, hs, hf⟩)
  obtain ⟨x, u, hp⟩ : ∃ x u, red S P = (x, u) := ⟨_, _, rfl⟩
  obtain ⟨y, v, hq⟩ : ∃ y v, red S Q = (y, v) := ⟨_, _, rfl⟩
  rw [red_cat hp hq] at hx hc
  have ex : x = 0 := by omega
  have ev : v = 0 := by omega
  have ey : y = u := by omega
  subst x v y
  left
  by_cases hu : 0 < u
  · refine early nd len rot ha hp hu ?_ (by omega)
    rw [red_cons_out hb, hq]
    simp [Nat.sub_eq_zero_of_le hu]
  have hu' : u = 0 := by omega
  subst u
  have pair : Survivors W S a b P Q := ⟨rot, ha, hb, hp, hq⟩
  have hlen := rot.perm.length_eq
  simp only [List.length_cons, List.length_append] at hlen
  have hlt : P.length < Q.length ∨ (P.length = Q.length ∧ a < b) := by
    rcases hnear with h | ⟨h, hab⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, hab⟩
  rw [pair.guesses nd d]
  simp [orient, hlt]

omit [LinearOrder α] in
/-- The long first gap admits a split with an odd-length first block.
In the one case where that block is too long to apply `early`, Q is empty. -/
theorem split_long (h : P.length + Q.length = 2*k) (hk : 0 < k) (hle : k ≤ P.length) :
    ∃ L R, P = L ++ R ∧ L.length % 2 = 1 ∧ k ≤ Q.length + L.length ∧
      (0 < Q.length → L.length ≤ k) := by
  let m := if k % 2 = 1 then k else if Q.length = 0 then k + 1 else k - 1
  refine ⟨P.take m, P.drop m, (List.take_append_drop m P).symm, ?_⟩
  rw [List.length_take]
  unfold m
  split_ifs <;> omega

theorem far_case (nd : W.Nodup) (len : W.length = 2*k + 2)
    (rot : W ~r (a :: (L ++ R ++ b :: Q))) (ha : a ∉ S) (hb : b ∉ S)
    (np : (L ++ R ++ Q).Nodup) (hc : (red S (L ++ R ++ Q)).1 = (red S (L ++ R ++ Q)).2)
    (hodd : L.length % 2 = 1) (hlong : k ≤ Q.length + L.length)
    (hshort : 0 < Q.length → L.length ≤ k) :
    Covered W d a b (readThree d L R Q) S := by
  obtain ⟨x, u, hl⟩ : ∃ x u, red S L = (x, u) := ⟨_, _, rfl⟩
  obtain ⟨y, v, hr⟩ : ∃ y v, red S R = (y, v) := ⟨_, _, rfl⟩
  obtain ⟨z, w, hq⟩ : ∃ z w, red S Q = (z, w) := ⟨_, _, rfl⟩
  have bal : x + y + z = u + v + w := by
    rw [red_cat (red_cat hl hr) hq] at hc
    omega
  have hi : 0 < x + u := by
    have hc' := red_length S L
    rw [hl] at hc'
    omega
  rcases three_cases d np hl hr hq bal hi with win | ⟨hx, hw, hlt, hz⟩ | ⟨hx, hz, hv, hy⟩
  · exact Or.inr (Or.inr win)
  · subst x w
    have hn : 0 < Q.length := by
      by_contra! h
      have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
      rw [he, red_nil, Prod.mk.injEq] at hq
      omega
    left
    rw [List.append_assoc] at rot
    refine early nd len rot ha hl (by omega) ?_ (hshort hn)
    rw [red_append, red_cons_out hb, hr, hq]
    simp only [join, Prod.mk.injEq]
    omega
  · subst x z v y
    have rot' : W ~r (b :: ((Q ++ a :: L) ++ R)) := by
      refine rot.trans ?_
      simpa only [List.cons_append, List.append_assoc] using
        (List.isRotated_append (l := a :: (L ++ R)) (l' := b :: Q))
    right
    left
    refine late nd len rot' hb ?_ hr (by simp only [List.length_append, List.length_cons]; omega)
    rw [red_append, red_cons_out ha, hl, hq]
    simp [join, Nat.add_comm]

/-- Fixing the ordered endpoint colours first ensures that the clique rule
is genuinely a function of what the player sees. -/
theorem reply_exists (d a b : α) (nd : W.Nodup) (full : ∀ c, c ∈ W)
    (len : W.length = 2*k + 2) (hk : 0 < k) :
    ∃ g : Finset α → α, ∀ S : Finset α, S.card = k → a ∉ S → b ∉ S → Covered W d a b g S := by
  obtain ⟨w, hw⟩ := rotate_to (full a)
  by_cases hab : a = b
  · subst b
    exact ⟨_, fun _ hS ha _ => equal_case nd len hw ha hS (fun c _ => full c)⟩
  have hbw := (List.mem_cons.mp (hw.mem_iff.mp (full b))).resolve_left (Ne.symm hab)
  obtain ⟨P, Q, rfl, _⟩ := List.eq_append_cons_of_mem hbw
  have hlen := hw.perm.length_eq
  simp only [List.length_cons, List.length_append] at hlen
  have hsum : P.length + Q.length = 2*k := by omega
  have np : (P ++ Q).Nodup := by
    have h := (hw.nodup_iff.mp nd).of_cons
    exact h.of_append_left.append h.of_append_right.of_cons
      (fun _ hm hn => h.disjoint hm (List.mem_cons_of_mem _ hn))
  have bal (S : Finset α) (hs : S.card = k) (ha : a ∉ S) (hb : b ∉ S) :
      (red S (P ++ Q)).1 = (red S (P ++ Q)).2 := by
    have sub : ∀ c ∈ S, c ∈ P ++ Q := by
      intro c hc
      have h := hw.mem_iff.mp (full c)
      simp only [List.mem_cons, List.mem_append] at h ⊢
      have hca : c ≠ a := fun e => ha (e ▸ hc)
      have hcb : c ≠ b := fun e => hb (e ▸ hc)
      exact (h.resolve_left hca).imp_right (fun h' => h'.resolve_left hcb)
    have h := red_count np sub
    rw [List.length_append] at h
    omega
  by_cases hnear : P.length < k ∨ (P.length = k ∧ a < b)
  · exact ⟨_, fun S hs ha hb => near_case nd len hw ha hb np (bal S hs ha hb) hnear⟩
  obtain ⟨L, R, rfl, hodd, hlong, hshort⟩ := split_long hsum hk (by omega)
  exact ⟨_, fun S hs ha hb => far_case nd len hw ha hb np (bal S hs ha hb) hodd hlong hshort⟩

/-- The complete set-based strategy. No choice depends on hidden information. -/
theorem set_strategy (d : α) (nd : W.Nodup) (full : ∀ c, c ∈ W)
    (len : W.length = 2*k + 2) (hk : 0 < k) :
    ∃ (f : Finset α → α × α) (g : α → α → Finset α → α),
      ∀ (a b : α) (S : Finset α), S.card = k → a ∉ S → b ∉ S →
        (f S).1 = a ∨ (f S).2 = b ∨ ∃ c ∈ S, g a b (S.erase c) = c := by
  let h := fun a b => reply_exists d a b nd full len hk
  exact ⟨twins W d, fun a b => (h a b).choose, fun a b => (h a b).choose_spec⟩

end HatMatching

/-!
# Realizing the set strategy on labelled vertices

Extend a local view by a default colour at invisible vertices. Only visible
entries affect the player's answer. This also defines the strategy on views
that cannot come from a proper colouring.
-/

namespace HatMatching

open Finset

variable {k q : ℕ} {G : SimpleGraph (Fin (k+2))}

/-- The clique consists of vertices 2 through k+1. -/
def core (i : Fin k) : Fin (k+2) := ⟨i.val + 2, by omega⟩

theorem core_injective : Function.Injective (@core k) := by
  intro i j h
  simp [core] at h
  exact Fin.ext h

def hats (c : Fin (k+2) → Fin q) : Finset (Fin q) :=
  univ.image (fun i => c (core i))

def otherHats (v : Fin (k+2)) (c : Fin (k+2) → Fin q) : Finset (Fin q) :=
  (univ.filter (fun i => core i ≠ v)).image (fun i => c (core i))

noncomputable def extendView (d : Fin q) (v : Fin (k+2))
    (view : G.neighborSet v → Fin q) (u : Fin (k+2)) : Fin q := by
  classical
  exact if h : G.Adj v u then view ⟨u, h⟩ else d

theorem extendView_eq (d : Fin q) (c : Fin (k+2) → Fin q) {u v : Fin (k+2)}
    (h : G.Adj v u) : extendView (G := G) d v (fun j => c j) u = c u := by
  simp [extendView, h]

variable (adj : ∀ u v, G.Adj u v ↔ u ≠ v ∧ u.val + v.val ≠ 1)

include adj in
theorem see_core (v : Fin (k+2)) (i : Fin k) (h : core i ≠ v) : G.Adj v (core i) := by
  rw [adj]
  exact ⟨Ne.symm h, by simp [core]; omega⟩

include adj in
theorem endpoints_see (d : Fin q) (c : Fin (k+2) → Fin q) (v : Fin (k+2)) (hv : v.val < 2) :
    hats (extendView (G := G) d v (fun j => c j)) = hats c := by
  apply Finset.image_congr
  intro i _
  exact extendView_eq d c (see_core adj v i (by simp [core, Fin.ext_iff]; omega))

include adj in
theorem clique_sees (d : Fin q) (c : Fin (k+2) → Fin q)
    (proper : ∀ u v, G.Adj u v → c u ≠ c v) (i : Fin k) :
    otherHats (core i) (extendView (G := G) d (core i) (fun j => c j)) =
      (hats c).erase (c (core i)) := by
  have he : otherHats (core i) (extendView (G := G) d (core i) (fun j => c j)) =
      otherHats (core i) c := by
    apply Finset.image_congr
    intro j hj
    exact extendView_eq d c (see_core adj (core i) j (mem_filter.mp hj).2)
  rw [he]
  ext a
  simp only [otherHats, hats, mem_image, mem_filter, mem_univ, true_and, mem_erase]
  constructor
  · rintro ⟨j, hji, rfl⟩
    exact ⟨proper _ _ (see_core adj _ _ (Ne.symm hji)), j, rfl⟩
  · rintro ⟨hne, j, rfl⟩
    exact ⟨j, fun heq => hne (congrArg c heq), rfl⟩

include adj in
theorem lower (hk : 0 < k) :
    ∃ s : (v : Fin (k+2)) → (G.neighborSet v → Fin (2*k+2)) → Fin (2*k+2),
      ∀ c : Fin (k+2) → Fin (2*k+2), (∀ u v, G.Adj u v → c u ≠ c v) →
        ∃ v, s v (fun j => c j) = c v := by
  let d : Fin (2*k+2) := 0
  obtain ⟨f, g, win⟩ := set_strategy d (List.nodup_finRange (2*k+2))
    (fun c => List.mem_finRange c) List.length_finRange hk
  let s := fun (v : Fin (k+2)) (view : G.neighborSet v → Fin (2*k+2)) =>
    let t := extendView (G := G) d v view
    if v = 0 then (f (hats t)).1
    else if v = 1 then (f (hats t)).2
    else g (t 0) (t 1) (otherHats v t)
  refine ⟨s, ?_⟩
  intro c proper
  have inj : Function.Injective (fun i => c (core i)) := by
    intro i j e
    by_contra hn
    exact proper _ _ (see_core adj (core i) j (fun h => hn (core_injective h.symm))) e
  have size : (hats c).card = k := by
    rw [hats, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  have avoid (v : Fin (k+2)) (hv : v.val < 2) : c v ∉ hats c := by
    intro hm
    obtain ⟨i, _, e⟩ := mem_image.mp hm
    exact proper _ _ (see_core adj v i (by simp [core, Fin.ext_iff]; omega)) e.symm
  rcases win (c 0) (c 1) (hats c) size (avoid 0 (by simp)) (avoid 1 (by simp)) with
    h | h | ⟨a, ha, h⟩
  · refine ⟨0, ?_⟩
    simpa [s, endpoints_see adj d c 0 (by simp)] using h
  · refine ⟨1, ?_⟩
    simpa [s, endpoints_see adj d c 1 (by simp)] using h
  · obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    have hz : core i ≠ 0 := by simp [core, Fin.ext_iff]
    have ho : core i ≠ 1 := by simp [core, Fin.ext_iff]
    have h0 := extendView_eq d c (show G.Adj (core i) 0 from
      (see_core adj 0 i hz).symm)
    have h1 := extendView_eq d c (show G.Adj (core i) 1 from
      (see_core adj 1 i ho).symm)
    exact ⟨core i, by simpa [s, hz, ho, h0, h1, clique_sees adj d c proper i] using h⟩

end HatMatching

/-!
# An adversary with equal endpoint colours

Use injections from k+1 slots into the palette. If q exceeds 2k+2, there
are at least k+3 replacements for the colour at any one slot. A winning
strategy would embed k+3 copies of the assignments into k+2 copies.
-/

namespace HatMatching

open Finset

variable {k q : ℕ}

/-- Slots of the adversary. Vertices 0 and 1 share slot 0. -/
def slot (v : Fin (k+2)) : Fin (k+1) := ⟨v.val - 1, by omega⟩

theorem slot_ne {u v : Fin (k+2)} (h : u ≠ v ∧ u.val + v.val ≠ 1) :
    slot u ≠ slot v := by
  simp only [slot, ne_eq, Fin.ext_iff] at *
  omega

/-- Keeping the other k slots fixed, index k+3 distinct legal assignments. -/
theorem replacements (hq : 2*k + 2 < q) (c : Fin (k+1) ↪ Fin q) (i : Fin (k+1)) :
    ∃ f : Fin (k+3) ↪ (Fin (k+1) ↪ Fin q), ∀ t j, j ≠ i → f t j = c j := by
  let allowed := ((univ.erase i).map c)ᶜ
  have hn : Fintype.card (Fin (k+3)) ≤ allowed.card := by
    unfold allowed
    rw [Fintype.card_fin, card_compl, card_map,
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨g, hg⟩ := Function.Embedding.exists_of_card_le_finset hn
  have avoid (t : Fin (k+3)) (j : Fin (k+1)) (h : j ≠ i) : g t ≠ c j := by
    intro he
    have hm : g t ∈ allowed := hg (Set.mem_range_self t)
    exact (mem_compl.mp hm) (mem_map.mpr ⟨j, mem_erase.mpr ⟨h, mem_univ j⟩, he.symm⟩)
  let f (t : Fin (k+3)) (j : Fin (k+1)) := if j = i then g t else c j
  have inj (t : Fin (k+3)) : Function.Injective (f t) := by
    intro a b he
    by_cases ha : a = i <;> by_cases hb : b = i
    · exact ha.trans hb.symm
    · exact False.elim (avoid t b hb (by simpa [f, ha, hb] using he))
    · exact False.elim (avoid t a ha (by simpa [f, ha, hb] using he.symm))
    · exact c.injective (by simpa [f, ha, hb] using he)
  let e (t : Fin (k+3)) : Fin (k+1) ↪ Fin q := ⟨f t, inj t⟩
  have ei : Function.Injective e := by
    intro t u he
    have he' : f t i = f u i := congrArg (fun m : Fin (k+1) ↪ Fin q => m i) he
    exact g.injective (by simpa [f] using he')
  refine ⟨⟨e, ei⟩, ?_⟩
  intro t j hj
  change f t j = c j
  simp [f, hj]

/-- Recover the original assignment from the winning vertex and the other slots. -/
theorem recover {G : SimpleGraph (Fin (k+2))}
    (adj : ∀ u v, G.Adj u v ↔ u ≠ v ∧ u.val + v.val ≠ 1)
    (s : (v : Fin (k+2)) → (G.neighborSet v → Fin q) → Fin q)
    {v : Fin (k+2)} {c c' : Fin (k+1) ↪ Fin q}
    (hc : s v (fun j => c (slot j)) = c (slot v))
    (hc' : s v (fun j => c' (slot j)) = c' (slot v))
    (same : ∀ j, j ≠ slot v → c j = c' j) : c = c' := by
  apply Function.Embedding.ext
  intro j
  by_cases hj : j = slot v
  · rw [hj, ← hc, ← hc']
    congr 1
    funext u
    exact same _ (Ne.symm (slot_ne ((adj _ _).mp u.property)))
  · exact same j hj

theorem upper {G : SimpleGraph (Fin (k+2))}
    (adj : ∀ u v, G.Adj u v ↔ u ≠ v ∧ u.val + v.val ≠ 1)
    (s : (v : Fin (k+2)) → (G.neighborSet v → Fin q) → Fin q)
    (win : ∀ c : Fin (k+2) → Fin q, (∀ u v, G.Adj u v → c u ≠ c v) →
      ∃ v, s v (fun j => c j) = c v) : q ≤ 2*k + 2 := by
  classical
  by_contra! hq
  let E := Fin (k+1) ↪ Fin q
  have : Nonempty E := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin, Fintype.card_fin]; omega)
  have pick (c : E) : ∃ v, s v (fun j => c (slot j)) = c (slot v) :=
    win (fun j => c (slot j)) fun u v h => c.injective.ne (slot_ne ((adj u v).mp h))
  let winner (c : E) := (pick c).choose
  let change (c : E) := (replacements hq c (slot (winner c))).choose
  have keep (c : E) (t : Fin (k+3)) (j : Fin (k+1)) (hj : j ≠ slot (winner c)) :
      change c t j = c j := (replacements hq c (slot (winner c))).choose_spec t j hj
  let send (p : E × Fin (k+3)) : E × Fin (k+2) := (change p.1 p.2, winner p.1)
  have hinj : Function.Injective send := by
    rintro ⟨c, t⟩ ⟨c', t'⟩ e
    have hwin : winner c = winner c' := congrArg Prod.snd e
    have he : change c t = change c' t' := congrArg Prod.fst e
    have hc : c = c' := by
      refine recover adj s (v := winner c) (pick c).choose_spec
        (by rw [hwin]; exact (pick c').choose_spec) ?_
      intro j hj
      rw [← keep c t j hj, ← keep c' t' j (by rw [← hwin]; exact hj), he]
    subst c'
    exact Prod.ext rfl ((change c).injective he)
  have bound := Fintype.card_le_of_injective send hinj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at bound
  have bad := Nat.le_of_mul_le_mul_left bound (Fintype.card_pos (α := E))
  omega

end HatMatching

namespace Arxiv.«2603.04909»

/-- A strategy for the `q`-colour hat guessing game on `G`: each vertex guesses its own colour from
the colours of its neighbours. -/
def Strategy {V : Type*} (G : SimpleGraph V) (q : ℕ) : Type _ :=
  (v : V) → (G.neighborSet v → Fin q) → Fin q

/-- A strategy is winning if, for every proper colouring, some vertex guesses its own colour. -/
def Strategy.IsWinning {V : Type*} {G : SimpleGraph V} {q : ℕ} (s : Strategy G q) : Prop :=
  ∀ c : V → Fin q, (∀ u v, G.Adj u v → c u ≠ c v) → ∃ v, s v (fun u => c u) = c v

/-- The proper hat guessing number of `G`: the largest `q` such that the players have a winning
strategy against an adversary who only plays proper `q`-colourings. -/
noncomputable def properHatGuessingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {q | ∃ s : Strategy G q, s.IsWinning}

/-- The complete graph on `n` vertices minus the edge between vertices $0$ and $1$. Two distinct
vertices are adjacent unless their labels add up to $1$. -/
def completeGraphMinusEdge (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun a b => a.val + b.val ≠ 1

/-- The unknown value. The paper shows that it is $2n - 3$ or $2n - 2$. -/
def properHatGuessingNumber_completeGraphMinusEdge.answer : ℕ → ℕ := fun n => 2 * n - 2

/-- **Problem 7.4.** What is the proper hat guessing number of $K_n - e$, the complete graph minus
an edge? The paper shows that it is either $2n - 3$ or $2n - 2$. -/
@[category research open, question value, AMS 5 91]
theorem properHatGuessingNumber_completeGraphMinusEdge {n : ℕ} (hn : 3 ≤ n) :
    properHatGuessingNumber (completeGraphMinusEdge n) =
      properHatGuessingNumber_completeGraphMinusEdge.answer n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have adj : ∀ u v, (completeGraphMinusEdge (k+2)).Adj u v ↔
      u ≠ v ∧ u.val + v.val ≠ 1 := by
    intro u v
    rw [completeGraphMinusEdge, SimpleGraph.fromRel_adj]
    simp only [Nat.add_comm v.val u.val, or_self]
  let W : Set ℕ := {q | ∃ s : Strategy (completeGraphMinusEdge (k+2)) q, s.IsWinning}
  have greatest : IsGreatest W (2*k + 2) := by
    constructor
    · exact HatMatching.lower adj (by omega)
    · rintro q ⟨s, win⟩
      exact HatMatching.upper adj s win
  have bounded : BddAbove W := ⟨_, greatest.2⟩
  change sSup W = 2 * (k+2) - 2
  rw [show 2 * (k+2) - 2 = 2*k + 2 by omega]
  exact le_antisymm (csSup_le ⟨_, greatest.1⟩ greatest.2) (le_csSup bounded greatest.1)

end Arxiv.«2603.04909»
