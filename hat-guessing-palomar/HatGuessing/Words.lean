module

public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

/-!
# Parenthesis cancellation on a list of colours

A used colour is a close. An unused one is an open. The signature counts
unmatched closes and then unmatched opens. The inverse of deleting the last
unmatched close is to use the first unmatched open.
-/

@[expose] public section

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
