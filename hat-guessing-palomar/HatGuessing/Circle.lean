module

public import HatGuessing.Words

/-!
# The two endpoint guesses

The survivors are the two unused colours with balanced gaps between them.
Only the cyclic order matters. First prove that these gaps and their labels
are unique up to swapping, then order them by gap length and by label.
-/

@[expose] public section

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
