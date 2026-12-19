module

public import HatGuessing.Circle
public import HatGuessing.Grid

/-!
# Matching the missed colour sets to clique views

The inputs to the two endpoints are just the set of clique colours. Every
clique vertex knows the ordered pair of endpoint colours and the set with
its own colour erased. The matching is built separately for each ordered pair.
-/

@[expose] public section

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
