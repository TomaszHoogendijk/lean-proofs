module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

-- The following definitions are from artnoage/litts-game-lean
-- 1eddaa800e0b31ff08e4342a7708b71ef774408e, Litt/Statement.lean and Litt/Laws.lean.
namespace Litt

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Number of occurrences of `w` in `s`, overlaps included: the number of suffixes of `s` that start with `w`. -/
def occ (w s : List α) : ℕ := s.tails.countP (fun t => w.isPrefixOf t)


/-- Probability of the word `w`: the product of its letter probabilities. -/
def wordProb (p : α → ℝ) (w : List α) : ℝ := (w.map p).prod

/-- Probability that `X` occurs strictly more often than `Y` in `n` independent letters with law `p`. -/
noncomputable def winProb (p : α → ℝ) (X Y : List α) (n : ℕ) : ℝ :=
  ∑ s : Fin n → α with occ Y (List.ofFn s) < occ X (List.ofFn s), ∏ i, p (s i)

/-- Weight of the self-overlap of `w` at shift `j`: the probability of the last `j` letters of `w`
if `w` shifted by `j` agrees with `w` on the common part, and `0` otherwise. Used for `1 ≤ j < ℓ`. -/
noncomputable def selfOverlap (p : α → ℝ) (w : List α) (j : ℕ) : ℝ :=
  if w.drop j = w.take (w.length - j) then wordProb p (w.drop (w.length - j)) else 0

/-- A letter law with positive probabilities. -/
structure IsLaw (p : α → ℝ) : Prop where
  pos : ∀ x, 0 < p x
  sum_eq_one : ∑ x, p x = 1


end Litt

namespace Litt
variable {α : Type*} [DecidableEq α] {w v s : List α}

def Separate (w v : List α) : Prop :=
  ∀ j < w.length, w.drop j ≠ v.take (w.length - j)

def Short (w : List α) : Prop :=
  ∀ j, 0 < j → j < w.length → w.drop j = w.take (w.length - j) → w.length ≤ 2*j

theorem seen : 0 < occ w s ↔ ∃ j, w <+: s.drop j := by
  simp only [occ, List.countP_pos_iff, List.isPrefixOf_iff_prefix, List.mem_tails]
  constructor
  · rintro ⟨t, h, h'⟩
    exact ⟨_, List.suffix_iff_eq_drop.mp h ▸ h'⟩
  · rintro ⟨j,h⟩
    exact ⟨_, List.drop_suffix j s, h⟩

omit [DecidableEq α] in
theorem shared {j : ℕ} (a : w <+: s) (b : v <+: s.drop j)
    (e : w.length = v.length) : w.drop j = v.take (w.length - j) := by
  have ha := List.prefix_iff_eq_take.mp (a.drop j)
  rw [List.length_drop] at ha
  have hb := List.prefix_iff_eq_take.mp b
  conv => rhs; rw [hb, List.take_take, min_eq_left (by omega)]
  exact ha

omit [DecidableEq α] in
theorem shifted {i j : ℕ} (a : w <+: s.drop i) (b : v <+: s.drop j)
    (e : w.length = v.length) (h : i ≤ j) :
    w.drop (j-i) = v.take (w.length - (j-i)) := by
  apply shared a _ e
  rwa [List.drop_drop, Nat.add_sub_of_le h]

theorem exclusive (e : w.length = v.length) (a : Separate w v) (b : Separate v w)
    (hs : s.length < 2 * w.length) (x : 0 < occ w s) (y : 0 < occ v s) : False := by
  obtain ⟨i,hi⟩ := seen.mp x
  obtain ⟨j,hj⟩ := seen.mp y
  have u := hi.length_le
  have t := hj.length_le
  simp only [List.length_drop] at u t
  rcases le_total i j with h|h
  · exact a _ (by omega : j-i < w.length) (shifted hi hj e h)
  · exact b _ (by omega : i-j < v.length) (shifted hj hi e.symm h)

theorem oneLater (a : Short w) (h : w <+: s) {i j : ℕ}
    (hi : 0 < i) (_hj : 0 < j) (uj : j < w.length)
    (x : w <+: s.drop i) (y : w <+: s.drop j) (lt : i < j) : False := by
  have u := a i hi (by omega) (shared h x rfl)
  have t := a (j-i) (by omega) (by omega) (shifted x y rfl lt.le)
  omega

theorem joined {j : ℕ} (hj : j < w.length)
    (h : w.drop j = w.take (w.length-j)) :
    w ++ w.drop (w.length-j) <+: s ↔ w <+: s ∧ w <+: s.drop j := by
  by_cases a : w <+: s
  · obtain ⟨t,rfl⟩ := a
    rw [List.prefix_append_right_inj, List.drop_append_of_le_length hj.le, h,
      and_iff_right (List.prefix_append w t)]
    conv => rhs; lhs; rw [← List.take_append_drop (w.length-j) w]
    rw [List.prefix_append_right_inj]
  · exact iff_of_false (fun q => a ((List.prefix_append _ _).trans q)) (fun q => a q.1)

end Litt

namespace Litt
open Finset
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : α → ℝ}
def E (p : α → ℝ) (n : ℕ) (f : List α → ℝ) : ℝ :=
  ∑ s : Fin n → α, (∏ i, p (s i)) * f (List.ofFn s)

omit [DecidableEq α] in
theorem peel (n : ℕ) (f : List α → ℝ) :
    E p (n+1) f = ∑ x, p x * E p n (fun t => f (x :: t)) := by
  unfold E
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => α)), Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [Fin.prod_univ_succ, List.ofFn_succ]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, mul_assoc]

omit [DecidableEq α] in
theorem discard (h : IsLaw p) (n : ℕ) (f : List α → ℝ) :
    E p (n+1) (fun s => f s.tail) = E p n f := by
  rw [peel]
  simp only [List.tail_cons, ← Finset.sum_mul, h.sum_eq_one, one_mul]

omit [DecidableEq α] in
theorem mass (h : IsLaw p) (n : ℕ) : E p n (fun _ => 1) = 1 := by
  induction n with
  | zero => simp [E]
  | succ n ih => rw [peel]; simp only [ih, mul_one, h.sum_eq_one]

def pre (w s : List α) : ℝ := if w <+: s then 1 else 0

theorem cylinder (h : IsLaw p) (n : ℕ) (w : List α) :
    E p n (pre w) = if w.length ≤ n then wordProb p w else 0 := by
  induction w generalizing n with
  | nil =>
    rw [show pre ([] : List α) = fun _ => 1 by funext s; simp [pre], mass h]
    simp [wordProb]
  | cons a w ih =>
    cases n with
    | zero => simp [E, pre]
    | succ n =>
      rw [peel, Finset.sum_eq_single a]
      · simp only [show (fun t => pre (a::w) (a::t)) = pre w by
          funext t; simp [pre], ih, List.length_cons, Nat.succ_le_succ_iff]
        simp [wordProb, mul_ite]
      · intro b _ hb
        simp [E, pre, Ne.symm hb]
      · simp

end
end Litt

namespace Litt
open Finset
noncomputable section
variable {α : Type*} [DecidableEq α] {w s : List α}

def shifts (w : List α) : Finset ℕ :=
  (range w.length).filter fun j => 0 < j ∧ w.drop j = w.take (w.length-j)

def duo (w : List α) (j : ℕ) := w ++ w.drop (w.length-j)
def anyHit (w s : List α) : ℝ := if 0 < occ w s then 1 else 0

theorem pairExists (hs : s.length < 2 * w.length) :
    (∃ j ∈ shifts w, duo w j <+: s) ↔ w <+: s ∧ 0 < occ w s.tail := by
  simp only [shifts, mem_filter, mem_range, duo]
  constructor
  · rintro ⟨j,⟨hj,hp,hb⟩,q⟩
    obtain ⟨a,b⟩ := (joined hj hb).mp q
    refine ⟨a,seen.mpr ⟨j-1,?_⟩⟩
    rwa [← List.drop_one, List.drop_drop, Nat.add_sub_of_le hp]
  · rintro ⟨a,b⟩
    obtain ⟨i,x⟩ := seen.mp b
    rw [← List.drop_one, List.drop_drop] at x
    have u := x.length_le
    rw [List.length_drop] at u
    have lt : 1+i < w.length := by omega
    have e := shared a x rfl
    exact ⟨_,⟨lt,by omega,e⟩,(joined lt e).mpr ⟨a,x⟩⟩

theorem correction (a : Short w) (hs : s.length < 2 * w.length) :
    (∑ j ∈ shifts w, pre (duo w j) s) =
      if w <+: s ∧ 0 < occ w s.tail then 1 else 0 := by
  split
  next h =>
    obtain ⟨i,hi,hu⟩ := (pairExists hs).mpr h
    rw [sum_eq_single_of_mem i hi, pre, ite_eq_left hu]
    intro j hj ne
    rw [pre, ite_eq_right]
    intro hv
    simp only [shifts, mem_filter, mem_range] at hi hj
    have x := ((joined hi.1 hi.2.2).mp hu).2
    have y := ((joined hj.1 hj.2.2).mp hv).2
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact oneLater a h.1 hj.2.1 hi.2.1 hi.1 y x lt
    · exact oneLater a h.1 hi.2.1 hj.2.1 hj.1 x y lt
  next h =>
    apply sum_eq_zero
    intro j hj
    exact ite_eq_right fun hv => h ((pairExists hs).mp ⟨j,hj,hv⟩)

theorem step (a : Short w) (hs : s.length < 2 * w.length) (h0 : 0 < s.length) :
    anyHit w s = anyHit w s.tail + pre w s - ∑ j ∈ shifts w, pre (duo w j) s := by
  rw [correction a hs]
  cases s with
  | nil => simp at h0
  | cons x s =>
    have e : occ w (x::s) = occ w s + if w <+: x::s then 1 else 0 := by
      simp only [occ, List.tails_cons, List.countP_cons, List.isPrefixOf_iff_prefix]
    simp only [anyHit, List.tail_cons, pre, e]
    by_cases h : w <+: x::s <;> by_cases q : 0 < occ w s <;> simp [h,q]

end
end Litt

namespace Litt
open Finset
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : α → ℝ} {w v : List α}

def weight (p : α → ℝ) (w : List α) (n : ℕ) : ℝ :=
  ((n + 1 - w.length : ℕ) : ℝ) * wordProb p w

theorem gain (h : IsLaw p) (n : ℕ) (w : List α) :
    weight p w (n+1) = weight p w n + E p (n+1) (pre w) := by
  rw [cylinder h, weight, weight]
  split
  next h' =>
    rw [show n+1+1-w.length = (n+1-w.length)+1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  next h' =>
    simp [Nat.sub_eq_zero_of_le (by omega : n+1+1 ≤ w.length),
      Nat.sub_eq_zero_of_le (by omega : n+1 ≤ w.length)]

theorem expectStep (hp : IsLaw p) (a : Short w) {n : ℕ} (hn : n+1 < 2 * w.length) :
    E p (n+1) (anyHit w) = E p n (anyHit w) + E p (n+1) (pre w)
      - ∑ j ∈ shifts w, E p (n+1) (pre (duo w j)) := by
  rw [← discard hp n (anyHit w)]
  unfold E
  rw [sum_comm (s := shifts w), ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  rw [step a (by simpa using hn : (List.ofFn s).length < 2 * w.length) (by simp)]
  rw [mul_sub, mul_add, Finset.mul_sum]

theorem firstHit (hp : IsLaw p) (a : Short w) {n : ℕ} (hn : n < 2 * w.length) :
    E p n (anyHit w) = weight p w n - ∑ j ∈ shifts w, weight p (duo w j) n := by
  induction n with
  | zero =>
    have u : 1 ≤ w.length := by omega
    have z : ¬ 0 < occ w [] := by
      rw [seen]
      rintro ⟨j,h⟩
      have := h.length_le
      simp only [List.drop_nil, List.length_nil] at this
      omega
    have d : ∀ j, weight p (duo w j) 0 = 0 := by
      intro j
      have : 1 ≤ (duo w j).length := by simp only [duo,List.length_append]; omega
      simp [weight, Nat.sub_eq_zero_of_le this]
    simp only [d, sum_const_zero, sub_zero]
    simp [E,anyHit,z,weight,Nat.sub_eq_zero_of_le u]
  | succ n ih =>
    rw [expectStep hp a hn, ih (by omega), gain hp n w]
    have d := fun j => gain hp n (duo w j)
    simp only [d, sum_add_distrib]
    ring

theorem winEarly (hp : IsLaw p) (a : Short w) (e : w.length = v.length)
    (b : Separate w v) (c : Separate v w) {n : ℕ} (hn : n < 2 * w.length) :
    winProb p w v n = weight p w n - ∑ j ∈ shifts w, weight p (duo w j) n := by
  rw [← firstHit hp a hn]
  unfold winProb E
  rw [sum_filter]
  apply sum_congr rfl
  intro s _
  have x := @exclusive α _ w v (List.ofFn s) e b c (by simpa using hn)
  rw [anyHit]
  have q : occ v (List.ofFn s) < occ w (List.ofFn s) ↔ 0 < occ w (List.ofFn s) := by
    constructor
    · omega
    · intro t
      have hz : ¬ 0 < occ v (List.ofFn s) := x t
      omega
  simp [q]

end
end Litt

namespace Litt
open Finset
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : α → ℝ} {w A B : List α}

omit [DecidableEq α] in
theorem prob_pos (h : IsLaw p) (v : List α) : 0 < wordProb p v := by
  induction v with
  | nil => simp [wordProb]
  | cons a t ih => exact mul_pos (h.pos a) ih

omit [DecidableEq α] [Fintype α] in
theorem append_prob (u v : List α) :
    wordProb p (u ++ v) = wordProb p u * wordProb p v := by
  simp [wordProb]

theorem overlap_prob (hp : IsLaw p) (w : List α) {j : ℕ} (hj : j ∈ shifts w) :
    selfOverlap p w j = wordProb p w / wordProb p (w.take (w.length-j)) := by
  have he := (mem_filter.mp hj).2.2
  rw [selfOverlap, ite_eq_left he, eq_div_iff (prob_pos hp _).ne', mul_comm, ← append_prob,
    List.take_append_drop]

theorem scaled_pair (hp : IsLaw p) (n : ℕ) {j : ℕ} (hj : j ∈ shifts w) :
    weight p (duo w j) n / (wordProb p w)^2 =
    ((n + (w.length - j) + 1 - 2*w.length : ℕ) : ℝ) *
    (1 / wordProb p (w.take (w.length - j))) := by
  have m := (mem_filter.mp hj).2.2
  have u := mem_range.mp (mem_filter.mp hj).1
  have eq : n+1-(duo w j).length = n + (w.length-j)+1-2*w.length := by
    simp only [duo, List.length_append, List.length_drop]
    omega
  have h := overlap_prob hp w hj
  rw [selfOverlap, ite_eq_left m] at h
  rw [weight, eq, duo, append_prob, h]
  have z := (prob_pos hp w).ne'
  have y := (prob_pos hp (w.take (w.length-j))).ne'
  field_simp

/-- The early-horizon identity indexed by the common proper shifts.
At shift j the border length is A.length - j. -/
theorem early_lead (hp : IsLaw p) (a : Short A) (b : Short B)
    (e : A.length = B.length) (u : Separate A B) (v : Separate B A)
    (eq : wordProb p A = wordProb p B) (same : shifts A = shifts B)
    {n : ℕ} (hn : n < 2 * A.length) :
    (winProb p B A n - winProb p A B n) / (wordProb p A)^2 =
    ∑ j ∈ shifts A, ((n + (A.length-j) + 1 - 2*A.length : ℕ) : ℝ) *
      (1 / wordProb p (A.take (A.length-j)) - 1 / wordProb p (B.take (A.length-j))) := by
  have hw : weight p A n = weight p B n := by simp only [weight,e,eq]
  rw [winEarly hp b e.symm v u (by omega : n < 2 * B.length), winEarly hp a e u v hn,
    hw, sub_sub_sub_cancel_left, ← same, ← sum_sub_distrib, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [← div_eq_mul_inv, sub_div, scaled_pair hp n hj, eq, scaled_pair hp n (same ▸ hj : j ∈ shifts B), e, mul_sub]

end
end Litt

namespace Litt
open Finset

def ramp (S : Finset ℕ) (d : ℕ → ℤ) (t : ℕ) : ℤ :=
  ∑ j ∈ S, ((t+1-j : ℕ) : ℤ) * d j

theorem affine {S : Finset ℕ} (d : ℕ → ℤ) {x t : ℕ} (u : ∀ i ∈ S, i ≤ x) (h : x ≤ t) :
    ramp S d t = ramp S d x + (↑(t-x : ℕ) : ℤ) * ∑ i ∈ S, d i := by
  rw [ramp,ramp,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have := u i hi
  rw [show t+1-i = x+1-i+(t-x) by omega, Nat.cast_add, add_mul]

theorem increment {S : Finset ℕ} (d : ℕ → ℤ) {x : ℕ} (u : ∀ i ∈ S, i ≤ x) (h : 0 < x) :
    ramp S d x = ramp S d (x-1) + ∑ i ∈ S, d i := by
  rw [ramp,ramp,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have := u i hi
  rw [show x+1-i = x-1+1-i+1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

def Alternates (S : Finset ℕ) (d : ℕ → ℤ) : Prop :=
  ∀ j ∈ S, (ramp S d j = 1 ∨ ramp S d j = -1) ∧
    ((∃ i ∈ S, i < j) → ramp S d (j-1) * ramp S d j < 0)

/-- Every positive finite set of shifts admits integer differences with
unit absolute lead at each knot and a strict adjacent change at all but the first. -/
theorem prescribe (S : Finset ℕ) (pos : ∀ i ∈ S, 0 < i) :
    ∃ d : ℕ → ℤ, Alternates S d ∧
      ∀ t, S.Nonempty → (∀ i ∈ S, i ≤ t) → 0 < ramp S d t := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, by simp [Alternates], by simp⟩
  | insert x S u ih =>
    obtain ⟨d,hd,ht⟩ := ih (fun i hi => pos i (mem_insert_of_mem hi))
    have hx := pos x (mem_insert_self _ _)
    have no : x ∉ S := fun h => (u _ h).false
    let e := fun i => if i = x then 1 + ramp S d x else -d i
    have formula (t : ℕ) : ramp (insert x S) e t =
        ((t+1-x : ℕ) : ℤ) * (1 + ramp S d x) - ramp S d t := by
      rw [ramp, sum_insert no, show e x = _ from ite_eq_left rfl, sub_eq_add_neg]
      conv => rhs; rhs; arg 1; unfold ramp
      rw [
        ← sum_neg_distrib]
      congr 1
      apply sum_congr rfl
      intro i hi
      simp [e,(u i hi).ne]
    have left (t : ℕ) (lt : t < x) : ramp (insert x S) e t = -ramp S d t := by
      rw [formula]
      simp [Nat.sub_eq_zero_of_le lt]
    have atx : ramp (insert x S) e x = 1 := by
      rw [formula, show x+1-x=1 by omega, Nat.cast_one, one_mul]
      omega
    have pre (h : S.Nonempty) : 0 < ramp S d (x-1) :=
      ht _ h fun i hi => Nat.le_sub_one_of_lt (u i hi)
    have top : ∀ i ∈ insert x S, i ≤ x := by
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact le_rfl
      · exact (u _ h).le
    refine ⟨e,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · refine ⟨Or.inl atx, ?_⟩
        rintro ⟨k,hk,hlt⟩
        have m : k ∈ S := (mem_insert.mp hk).resolve_left hlt.ne
        rw [atx, mul_one, left _ (by omega)]
        exact neg_neg_of_pos (pre ⟨k,m⟩)
      · have lt := u j h
        rw [left _ lt, left _ (by omega), neg_mul_neg]
        refine ⟨by have := (hd _ h).1; omega,?_⟩
        rintro ⟨k,hk,hlt⟩
        exact (hd _ h).2 ⟨k,(mem_insert.mp hk).resolve_left (by omega),hlt⟩
    · intro t _ ht'
      have inc := increment e top hx
      rw [atx, left _ (by omega)] at inc
      have nonneg : 0 ≤ ramp S d (x-1) := by
        rcases S.eq_empty_or_nonempty with h|h
        · simp [h,ramp]
        · exact (pre h).le
      have hs : 0 ≤ ∑ i ∈ insert x S, e i := by omega
      rw [affine e top (ht' _ (mem_insert_self _ _)), atx]
      exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Int.natCast_nonneg _) hs)
end Litt

namespace Litt
open Finset
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : α → ℝ} {A B : List α}

def lead (p : α → ℝ) (A B : List α) (n : ℕ) :=
  winProb p B A n - winProb p A B n

def changes (p : α → ℝ) (A B : List α) :=
  (range (2*A.length)).filter fun n => 0 < n ∧ lead p A B (n-1) * lead p A B n < 0

def realizes (p : α → ℝ) (A B : List α) (d : ℕ → ℤ) : Prop :=
  ∀ j ∈ shifts A, 1 / wordProb p (A.take (A.length-j)) -
    1 / wordProb p (B.take (A.length-j)) = (d j : ℝ)

theorem atShift (hp : IsLaw p) (a : Short A) (b : Short B)
    (e : A.length = B.length) (u : Separate A B) (v : Separate B A)
    (eq : wordProb p A = wordProb p B) (same : shifts A = shifts B)
    {d : ℕ → ℤ} (real : realizes p A B d) {t : ℕ} (ht : t < A.length) :
    lead p A B (A.length+t) / (wordProb p A)^2 = (ramp (shifts A) d t : ℝ) := by
  rw [lead, early_lead hp a b e u v eq same (by omega), ramp, Int.cast_sum]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp (mem_filter.mp hj).1
  rw [real j hj, Int.cast_mul, Int.cast_natCast,
    show A.length+t+(A.length-j)+1-2*A.length = t+1-j by omega]

theorem strict_count (hp : IsLaw p) (a : Short A) (b : Short B)
    (e : A.length = B.length) (u : Separate A B) (v : Separate B A)
    (eq : wordProb p A = wordProb p B) (same : shifts A = shifts B)
    {d : ℕ → ℤ} (real : realizes p A B d) (alt : Alternates (shifts A) d) :
    (shifts A).card - 1 ≤ (changes p A B).card := by
  rcases (shifts A).eq_empty_or_nonempty with z|z
  · simp [z]
  let m := (shifts A).min' z
  have hm : m ∈ shifts A := min'_mem _ _
  rw [← card_erase_of_mem hm]
  apply card_le_card_of_injOn (fun j => A.length+j)
  · intro j hj
    obtain ⟨ne,mem⟩ := mem_erase.mp hj
    have low : m < j := lt_of_le_of_ne (min'_le _ _ mem) (Ne.symm ne)
    have high := mem_range.mp (mem_filter.mp mem).1
    have f := (alt j mem).2 ⟨m,hm,low⟩
    have g : ((ramp (shifts A) d (j-1) * ramp (shifts A) d j : ℤ) : ℝ) < 0 :=
      by exact_mod_cast f
    rw [Int.cast_mul, ← atShift hp a b e u v eq same real (by omega : j-1 < A.length),
      ← atShift hp a b e u v eq same real high, div_mul_div_comm,
      show A.length + (j-1) = A.length+j-1 by omega] at g
    have pos := pow_pos (prob_pos hp A) 2
    change A.length+j ∈ changes p A B
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,?_⟩
    simpa only [zero_mul] using (div_lt_iff₀ (mul_pos pos pos)).mp g
  · intro i _ j _ h
    exact Nat.add_left_cancel h

theorem prescribe_changes (A : List α) :
    ∃ d : ℕ → ℤ, Alternates (shifts A) d ∧
      ∀ p : α → ℝ, IsLaw p → ∀ B : List α, Short A → Short B →
      A.length = B.length → Separate A B → Separate B A →
      wordProb p A = wordProb p B → shifts A = shifts B → realizes p A B d →
      (shifts A).card - 1 ≤ (changes p A B).card := by
  obtain ⟨d,h,_⟩ := prescribe (shifts A) (fun _ hj => (mem_filter.mp hj).2.1)
  exact ⟨d,h,fun _ hp _ a b e u v eq same real => strict_count hp a b e u v eq same real h⟩

end
end Litt

namespace Litt
open Finset
noncomputable section

/-- Arbitrary integer lead targets interpolate at the prescribed shifts. -/
theorem interpolate (S : Finset ℕ) (target : ℕ → ℤ) :
    ∃ d : ℕ → ℤ, ∀ j ∈ S, ramp S d j = target j := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert x S u ih =>
    obtain ⟨d,h⟩ := ih
    have no : x ∉ S := fun h => (u _ h).false
    let e := fun i => if i=x then target x - ramp S d x else d i
    have formula (t : ℕ) : ramp (insert x S) e t =
        ((t+1-x : ℕ) : ℤ) * (target x - ramp S d x) + ramp S d t := by
      rw [ramp, sum_insert no, show e x = _ from ite_eq_left rfl]
      congr 1
      apply sum_congr rfl
      intro i hi
      simp [e,(u i hi).ne]
    refine ⟨e,?_⟩
    intro i hi
    rw [formula]
    rcases mem_insert.mp hi with rfl|m
    · simp
    · simp [Nat.sub_eq_zero_of_le (u i m), h i m]

variable {α : Type*} [DecidableEq α] [Fintype α] {p : α → ℝ} {A B : List α}

theorem distinctOverlap (hp : IsLaw p) (e : A.length = B.length)
    (eq : wordProb p A = wordProb p B) (same : shifts A = shifts B)
    {d : ℕ → ℤ} (real : realizes p A B d) (alt : Alternates (shifts A) d)
    (z : (shifts A).Nonempty) :
    ∃ j, 1 ≤ j ∧ j < A.length ∧ selfOverlap p A j ≠ selfOverlap p B j := by
  by_contra bad
  have zero : ∀ j ∈ shifts A, d j = 0 := by
    intro j hj
    have h : selfOverlap p A j = selfOverlap p B j := by
      by_contra ne
      exact bad ⟨_,(mem_filter.mp hj).2.1,mem_range.mp (mem_filter.mp hj).1,ne⟩
    rw [overlap_prob hp A hj, overlap_prob hp B (same ▸ hj), ← e, ← eq,
      div_eq_mul_inv, div_eq_mul_inv] at h
    have y := mul_left_cancel₀ (prob_pos hp A).ne' h
    have r := real j hj
    rw [one_div, one_div, y, sub_self] at r
    exact_mod_cast r.symm
  obtain ⟨j,hj⟩ := z
  have t := (alt j hj).1
  have g : ramp (shifts A) d j = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [zero i hi, mul_zero]
  omega

end
end Litt

namespace Litt
variable {α : Type*} {w t : List α} {x : α}

/-- Put a marker and arbitrary padding between identical copies. -/
def grow (w : List α) (x : α) (t : List α) := w ++ x :: (t ++ w)

theorem marker_short (fresh : x ∉ t ++ w) {j : ℕ} (hj : 0 < j)
    (h : (grow w x t).drop j = (grow w x t).take ((grow w x t).length-j)) :
    (grow w x t).length-j ≤ w.length := by
  by_contra! hlong
  have hp : (grow w x t).drop j <+: grow w x t :=
    List.prefix_iff_eq_take.mpr (by rw [List.length_drop]; exact h)
  have he := hp.getElem (i := w.length) (by rwa [List.length_drop])
  rw [List.getElem_drop] at he
  unfold grow at he
  rw [List.getElem_append_right (by omega : w.length ≤ j+w.length),
      List.getElem_append_right (le_refl _)] at he
  cases j with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.sub_self, List.getElem_cons_zero, List.getElem_cons_succ] at he
    apply fresh
    rw [← he]
    exact List.getElem_mem _

def borderAt (w : List α) (k : ℕ) := 0 < k ∧ k < w.length ∧ w.drop (w.length-k) = w.take k

theorem grow_borders (fresh : x ∉ t ++ w) (k : ℕ) :
    borderAt (grow w x t) k ↔ (0 < k ∧ k = w.length) ∨ borderAt w k := by
  have l : (grow w x t).length = w.length + 1 + t.length + w.length := by
    simp only [grow,List.length_append,List.length_cons]; omega
  have same (u : k ≤ w.length) :
      (grow w x t).drop ((grow w x t).length-k) = w.drop (w.length-k) ∧
      (grow w x t).take k = w.take k := by
    constructor
    · have eq : grow w x t = (w ++ x :: t) ++ w := by simp [grow]
      rw [l,eq, List.drop_append, List.drop_eq_nil_of_le (by
        simp only [List.length_append,List.length_cons]; omega), List.nil_append]
      congr 1
      simp only [List.length_append,List.length_cons]
      omega
    · exact List.take_append_of_le_length u
  constructor
  · rintro ⟨p,q,e⟩
    have d := marker_short fresh (by omega : 0 < (grow w x t).length-k)
      (by rwa [show (grow w x t).length - ((grow w x t).length-k) = k by omega])
    have u : k ≤ w.length := by omega
    rw [(same u).1,(same u).2] at e
    rcases u.eq_or_lt with rfl|h
    · exact Or.inl ⟨p,rfl⟩
    · exact Or.inr ⟨p,h,e⟩
  · rintro (⟨p,rfl⟩|⟨p,q,e⟩)
    · refine ⟨p,by omega,?_⟩
      rw [(same le_rfl).1,(same le_rfl).2]
      simp
    · exact ⟨p,by omega,by rw [(same q.le).1,(same q.le).2,e]⟩

theorem grow_short (fresh : x ∉ t ++ w) : Short (grow w x t) := by
  intro j hj _ he
  have := marker_short fresh hj he
  simp only [grow,List.length_append,List.length_cons] at *
  omega

end Litt

namespace Litt
variable {α : Type*}

def zimin (f : ℕ → α) : ℕ → List α
  | 0 => []
  | i+1 => grow (zimin f i) (f i) []

theorem zimin_len (f : ℕ → α) (m : ℕ) :
    (zimin f m).length + 1 = 2^m := by
  induction m with
  | zero => simp [zimin]
  | succ i ih =>
    rw [pow_succ,← ih]
    simp only [zimin,grow,List.length_append,List.length_cons,List.length_nil]
    omega

theorem zimin_mem (f : ℕ → α) {m : ℕ} {a : α} (ha : a ∈ zimin f m) :
    ∃ i < m, f i = a := by
  induction m with
  | zero => simp [zimin] at ha
  | succ i ih =>
    simp only [zimin,grow,List.nil_append,List.mem_append,List.mem_cons] at ha
    rcases ha with h|h|h
    · obtain ⟨j,hj,e⟩ := ih h
      exact ⟨j,by omega,e⟩
    · exact ⟨i,by omega,h.symm⟩
    · obtain ⟨j,hj,e⟩ := ih h
      exact ⟨j,by omega,e⟩

theorem zimin_fresh {f : ℕ → α} {m : ℕ}
    (inj : ∀ i ≤ m, ∀ j < i, f j ≠ f i) :
    f m ∉ zimin f m := by
  intro h
  obtain ⟨j,hj,e⟩ := zimin_mem _ h
  exact inj m le_rfl j hj e

theorem zimin_borders {f : ℕ → α} {m : ℕ}
    (inj : ∀ i < m, ∀ j < i, f j ≠ f i) (k : ℕ) :
    borderAt (zimin f m) k ↔ ∃ i, 0 < i ∧ i < m ∧ k+1 = 2^i := by
  induction m with
  | zero => simp [zimin,borderAt]
  | succ m ih =>
    have u : ∀ i ≤ m, ∀ j < i, f j ≠ f i := fun i hi => inj i (by omega)
    rw [zimin,grow_borders (by simpa using zimin_fresh u),ih (fun i h => u i h.le)]
    have l := zimin_len f m
    have pos : 0 < (zimin f m).length ↔ 0 < m := by
      cases m with
      | zero => simp [zimin]
      | succ i => simp [zimin,grow]
    constructor
    · rintro (⟨h,e⟩|⟨i,hi,lt,v⟩)
      · exact ⟨m,pos.mp (e ▸ h),by omega,by omega⟩
      · exact ⟨i,hi,by omega,v⟩
    · rintro ⟨i,hi,lt,v⟩
      by_cases h : i=m
      · subst i
        have := pos.mpr hi
        exact Or.inl ⟨by omega,by omega⟩
      · exact Or.inr ⟨i,hi,by omega,v⟩

theorem padded_borders {f : ℕ → α} {m : ℕ} {t : List α}
    (inj : ∀ i ≤ m, ∀ j < i, f j ≠ f i) (pad : f m ∉ t) (k : ℕ) :
    borderAt (grow (zimin f m) (f m) t) k ↔ ∃ i, 0 < i ∧ i ≤ m ∧ k+1 = 2^i := by
  have a := zimin_fresh inj
  rw [grow_borders (by simp [pad,a]), ← grow_borders (t := []) (by simpa using a)]
  simpa only [zimin, Nat.lt_succ_iff] using zimin_borders (m := m+1) (f := f) (fun i h => inj i (by omega)) k

end Litt
