module

public import LittPilot

@[expose] public section

/-!
Two ternary words can be lengthened so that they acquire exactly one new
proper border each, while prescribing both independent count differences.
The two filler strings start with a guard as long as the original words.
-/
namespace Litt

abbrev TW := List (Fin 3)

def NoDouble (x : Fin 3) (w : TW) : Prop :=
  ∀ i : ℕ, w[i]? = some x → w[i+1]? ≠ some x

structure Frame (x y : Fin 3) (w : List (Fin 3)) : Prop where
  size : 2 ≤ w.length
  first : w[0]? = some x
  second : w[1]? = some x
  last : w[w.length-1]? = some x
  excludes : NoDouble y w

structure PairOK (A B : List (Fin 3)) : Prop where
  len : A.length = B.length
  min : 2 ≤ A.length
  left : Frame 0 1 A
  right : Frame 1 0 B

theorem seed_ok : PairOK [0,0] [1,1] := by
  refine ⟨rfl, le_rfl, ⟨le_rfl, rfl, rfl, rfl, ?_⟩, ⟨le_rfl, rfl, rfl, rfl, ?_⟩⟩
  all_goals
    intro i hi
    rcases i with _|_|i
    · contradiction
    · contradiction
    · simp at hi

private theorem matching_prefix {w v : TW} {j i : ℕ}
    (e : w.drop j = v.take (w.length - j)) (hi : i < w.length - j) :
    w[j+i]? = v[i]? := by
  have t := congrArg (fun z : TW => z[i]?) e
  simpa only [List.getElem?_drop, List.getElem?_take, ite_eq_left hi] using t

private theorem Frame.sep {x y : Fin 3} {w v : TW}
    (h : Frame x y w) (g : Frame y x v) (ne : x ≠ y) : Separate w v := by
  intro j hj e
  have a := matching_prefix (i := 0) e (by omega)
  rw [Nat.add_zero, g.first] at a
  by_cases hj' : j + 1 < w.length
  · have b := matching_prefix (i := 1) e (by omega)
    rw [g.second] at b
    exact h.excludes j a b
  · rw [show j = w.length - 1 by omega, h.last] at a
    exact ne (Option.some.inj a)

theorem PairOK.sep {A B : List (Fin 3)} (h : PairOK A B) : Separate A B :=
  h.left.sep h.right (by decide)

theorem PairOK.revsep {A B : List (Fin 3)} (h : PairOK A B) : Separate B A :=
  h.right.sep h.left (by decide)

def Shield (t : TW) : Prop :=
  ∀ (r : TW) (x : Fin 3), x ≠ 2 → ∀ i < t.length, (t ++ r)[i]? = some x →
    (t ++ r)[i+1]? ≠ some x

private theorem shield_join {s t : TW} (a : Shield s) (b : Shield t) : Shield (s ++ t) := by
  intro r x nx i hi
  rw [List.append_assoc]
  rw [List.length_append] at hi
  by_cases u : i < s.length
  · exact a (t ++ r) x nx i u
  · rw [List.getElem?_append_right (by omega : s.length ≤ i),
        List.getElem?_append_right (by omega : s.length ≤ i + 1),
        show i + 1 - s.length = i - s.length + 1 by omega]
    exact b r x nx _ (by omega)

private theorem guard_safe (n : ℕ) : Shield (List.replicate n 2) := by
  intro r x nx i hi a
  rw [List.getElem?_append_left hi, List.getElem?_replicate,
      ite_eq_left (by simpa using hi)] at a
  exact (nx (Option.some.inj a.symm)).elim

def pairs (c : Fin 3) : ℕ → TW
  | 0 => []
  | n + 1 => c :: 2 :: pairs c n

private theorem pairs_safe (c : Fin 3) (n : ℕ) : Shield (pairs c n) := by
  induction n with
  | zero => intro r x nx i hi; simp [pairs] at hi
  | succ n ih =>
    have two : Shield [c,2] := by
      intro r x nx i hi a b
      cases i with
      | zero => exact nx (Option.some.inj b.symm)
      | succ i =>
        have : i = 0 := by simp at hi; omega
        subst i
        exact nx (Option.some.inj a.symm)
    exact shield_join two ih


structure Guard (n : ℕ) (t : TW) : Prop where
  size : n ≤ t.length
  initial : ∀ i < n, t[i]? = some 2
  safe : Shield t

def wrap (w t : TW) := w ++ (t ++ w)

private theorem wrap_length (w t : TW) :
    (wrap w t).length = w.length + (t.length + w.length) := by
  simp [wrap]

private theorem avoid_join {w t : TW} (x : Fin 3) (a : NoDouble x w)
    (b : NoDouble x t) (h : t[0]? ≠ some x) : NoDouble x (w ++ t) := by
  intro i hi he
  by_cases u : i < w.length
  · rw [List.getElem?_append_left u] at hi
    by_cases v : i+1 < w.length
    · rw [List.getElem?_append_left v] at he
      exact a i hi he
    · rw [List.getElem?_append_right (by omega : w.length ≤ i+1),
          show i+1-w.length = 0 by omega] at he
      exact h he
  · rw [List.getElem?_append_right (by omega : w.length ≤ i)] at hi
    rw [List.getElem?_append_right (by omega : w.length ≤ i+1),
        show i+1-w.length = i-w.length+1 by omega] at he
    exact b _ hi he

private theorem Frame.wrap_ok {x y : Fin 3} {w t : TW}
    (hw : Frame x y w) (hy : y ≠ 2) (ht : Guard w.length t) :
    Frame x y (wrap w t) := by
  have min := hw.size
  have long := ht.size
  refine ⟨by rw [wrap_length]; omega, ?_, ?_, ?_, ?_⟩
  · rw [wrap, List.getElem?_append_left (by omega : 0 < w.length), hw.first]
  · rw [wrap, List.getElem?_append_left (by omega : 1 < w.length), hw.second]
  · rw [wrap_length, wrap, List.getElem?_append_right (by omega : w.length ≤ w.length + (t.length + w.length) - 1),
        List.getElem?_append_right (by omega : t.length ≤ w.length + (t.length + w.length) - 1 - w.length),
        show w.length + (t.length + w.length) - 1 - w.length - t.length = w.length - 1 by omega,
        hw.last]
  · apply avoid_join y hw.excludes
    · intro i
      by_cases u : i < t.length
      · exact ht.safe w y hy i u
      · rw [List.getElem?_append_right (by omega : t.length ≤ i),
            List.getElem?_append_right (by omega : t.length ≤ i+1),
            show i+1-t.length = i-t.length+1 by omega]
        exact hw.excludes _
    · rw [List.getElem?_append_left (by omega : 0 < t.length), ht.initial 0 (by omega)]
      exact fun he => hy (Option.some.inj he.symm)

private theorem Frame.long_excluded {x y : Fin 3} {w t : TW}
    (hw : Frame x y w) (hx : x ≠ 2) (ht : Guard w.length t)
    {j : ℕ} (hj : 0 < j) (e : (wrap w t).drop j = (wrap w t).take ((wrap w t).length - j)) :
    (wrap w t).length - j ≤ w.length := by
  by_contra! h
  have l := wrap_length w t
  have min := hw.size
  have long := ht.size
  by_cases small : j < w.length
  · have a := matching_prefix (i := w.length - 1) e (by omega)
    rw [wrap, List.getElem?_append_left (by omega : w.length - 1 < w.length), hw.last,
        List.getElem?_append_right (by omega : w.length ≤ j + (w.length - 1)),
        List.getElem?_append_left (by omega : j + (w.length - 1) - w.length < t.length),
        ht.initial _ (by omega)] at a
    exact hx (Option.some.inj a.symm)
  · have a := matching_prefix (i := 0) e (by omega)
    have b := matching_prefix (i := 1) e (by omega)
    rw [Nat.add_zero, wrap, List.getElem?_append_left (by omega : 0 < w.length), hw.first,
        List.getElem?_append_right (by omega : w.length ≤ j)] at a
    rw [wrap, List.getElem?_append_left (by omega : 1 < w.length), hw.second,
        List.getElem?_append_right (by omega : w.length ≤ j+1),
        show j+1-w.length = j-w.length+1 by omega] at b
    exact ht.safe w x hx _ (by omega) a b

private theorem Frame.wrap_short {x y : Fin 3} {w t : TW}
    (hw : Frame x y w) (hx : x ≠ 2) (ht : Guard w.length t) :
    Short (wrap w t) := by
  intro j hj _ e
  have := hw.long_excluded hx ht hj e
  have l := wrap_length w t
  omega

private theorem Frame.wrap_borders {x y : Fin 3} {w t : TW}
    (hw : Frame x y w) (hx : x ≠ 2) (ht : Guard w.length t) (k : ℕ) :
    borderAt (wrap w t) k ↔ k = w.length ∨ borderAt w k := by
  have min := hw.size
  have l := wrap_length w t
  have ends (u : k ≤ w.length) :
      (wrap w t).drop ((wrap w t).length-k) = w.drop (w.length-k) ∧
      (wrap w t).take k = w.take k := by
    constructor
    · rw [l,wrap, ← List.append_assoc,List.drop_append,
          List.drop_eq_nil_of_le (by rw [List.length_append]; omega),
          List.nil_append, List.length_append,
          show w.length + (t.length + w.length) - k - (w.length + t.length) = w.length - k by omega]
    · exact List.take_append_of_le_length u
  constructor
  · rintro ⟨p,q,e⟩
    have d := hw.long_excluded hx ht (by omega : 0 < (wrap w t).length-k)
      (by rwa [show (wrap w t).length - ((wrap w t).length-k) = k by omega])
    have u : k ≤ w.length := by omega
    rw [(ends u).1,(ends u).2] at e
    rcases u.eq_or_lt with rfl|u
    · exact Or.inl rfl
    · exact Or.inr ⟨p,u,e⟩
  · rintro (rfl|⟨p,q,e⟩)
    · refine ⟨by omega,by omega,?_⟩
      rw [(ends le_rfl).1,(ends le_rfl).2]
      simp
    · exact ⟨p,by omega,by rw [(ends q.le).1,(ends q.le).2,e]⟩


private theorem pairs_size (c : Fin 3) (n : ℕ) : (pairs c n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairs, List.length_cons, List.length_cons, ih]
    omega

private theorem pairs_count (x c : Fin 3) (hx : x ≠ 2) (n : ℕ) :
    (pairs c n).count x = if c = x then n else 0 := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    rw [pairs, List.count_cons, List.count_cons_of_ne (Ne.symm hx), ih]
    by_cases h : c = x <;> simp [h]

def filler (n a b k : ℕ) : TW :=
  List.replicate n 2 ++ (pairs 0 a ++ (pairs 1 b ++ List.replicate k 2))

private theorem filler_guard (n a b k : ℕ) : Guard n (filler n a b k) := by
  constructor
  · simp [filler]
  · intro i hi
    rw [filler, List.getElem?_append_left (by simpa using hi : i < (List.replicate n (2 : Fin 3)).length),
        List.getElem?_replicate, ite_eq_left hi]
  · exact shield_join (guard_safe n) (shield_join (pairs_safe 0 a)
      (shield_join (pairs_safe 1 b) (guard_safe k)))

private theorem filler_len (n a b k : ℕ) :
    (filler n a b k).length = n + 2 * a + 2 * b + k := by
  simp only [filler, List.length_append, List.length_replicate, pairs_size]
  omega

private theorem filler_zero (n a b k : ℕ) : (filler n a b k).count 0 = a := by
  simp only [filler, List.count_append, List.count_replicate,
    pairs_count 0 _ (by decide),beq_iff_eq]
  simp [show (2 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 0 by decide]

private theorem filler_one (n a b k : ℕ) : (filler n a b k).count 1 = b := by
  simp only [filler, List.count_append, List.count_replicate,
    pairs_count 1 _ (by decide),beq_iff_eq]
  simp [show (2 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 1 by decide]

/-- Extend two ternary words by guarded copies. The guards keep the proper
borders exact, and each filler supplies its share of the count difference. -/
theorem extend {A B : List (Fin 3)} (h : PairOK A B) (u v : ℤ) :
    ∃ X Y, PairOK X Y ∧ 2 * A.length < X.length ∧ Short X ∧ Short Y ∧
      A <+: X ∧ B <+: Y ∧
      (∀ k, borderAt X k ↔ k = A.length ∨ borderAt A k) ∧
      (∀ k, borderAt Y k ↔ k = B.length ∨ borderAt B k) ∧
      ((X.count 0 : ℤ) - Y.count 0 = u) ∧ ((X.count 1 : ℤ) - Y.count 1 = v) := by
  let c := u - 2 * ((A.count 0 : ℤ) - B.count 0)
  let d := v - 2 * ((A.count 1 : ℤ) - B.count 1)
  let s := filler A.length c.toNat d.toNat (2 * ((-c).toNat + (-d).toNat))
  let t := filler B.length (-c).toNat (-d).toNat (2 * (c.toNat + d.toNat))
  have hs : Guard A.length s := filler_guard _ _ _ _
  have ht : Guard B.length t := filler_guard _ _ _ _
  have eq : s.length = t.length := by
    dsimp only [s, t]
    rw [filler_len, filler_len, h.len]
    omega
  have min := h.min
  have big := hs.size
  refine ⟨wrap A s, wrap B t, ⟨?_, ?_, h.left.wrap_ok (by decide) hs,
    h.right.wrap_ok (by decide) ht⟩, ?_, h.left.wrap_short (by decide) hs,
    h.right.wrap_short (by decide) ht, List.prefix_append _ _, List.prefix_append _ _,
    h.left.wrap_borders (by decide) hs, h.right.wrap_borders (by decide) ht, ?_, ?_⟩
  · rw [wrap_length, wrap_length, eq, h.len]
  · rw [wrap_length]; omega
  · rw [wrap_length]; omega
  · simp only [wrap, List.count_append, s, t, filler_zero]
    have := Int.toNat_sub_toNat_neg c
    dsimp only [c] at *
    omega
  · simp only [wrap, List.count_append, s, t, filler_one]
    have := Int.toNat_sub_toNat_neg d
    dsimp only [d] at *
    omega

end Litt
