import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# An exact accounting lemma for tridiagonal elimination

The state is the correction to *subtract* from the next diagonal entry.
`some 0` means a fresh start. `none` marks the second coordinate of a
two-by-two pivot begun at a zero. All computations here are rational.
-/
namespace ThresholdDistance.Pivots

abbrev State := Option ℚ

/-- After a zero pivot consume its neighbour and restart. -/
def next : State → ℤ → State
  | none, _ => some 0
  | some δ, a => if (a : ℚ) - δ = 0 then none else some (2 / ((a : ℚ) - δ))

/-- Charge the one positive direction of a two-by-two pivot at its second entry. -/
def gain : State → ℤ → ℕ
  | none, _ => 1
  | some δ, a => if 0 < (a : ℚ) - δ then 1 else 0

def count (s : State) : List ℤ → ℕ
  | [] => 0
  | a :: l => count (next s a) l + gain s a

/-- A positive pivot d leaves 0, 1 or 2 units according as d ≤ 1,
1 < d ≤ 2 or 2 < d. A nonpositive pivot reserves four units. -/
def credit : State → ℤ
  | none => 4
  | some δ => if δ < 0 then 4 else if δ < 1 then 2 else if δ < 2 then 1 else 0

theorem credit_nonneg (s : State) : 0 ≤ credit s := by
  cases s <;> simp only [credit] <;> (try split_ifs) <;> omega

theorem credit_le (s : State) : credit s ≤ 4 := by
  cases s <;> simp only [credit] <;> (try split_ifs) <;> omega

theorem credit_pos {d : ℚ} (h : 0 < d) :
    credit (some (2 / d)) = (if 2 < d then 2 else if 1 < d then 1 else 0) := by
  simp only [credit, div_lt_iff₀ h]
  split_ifs <;> first | rfl | exfalso; linarith

private theorem positive_step {δ : ℚ} {a : ℤ} (h : 0 < (a : ℚ) - δ)
    (ha : 1 ≤ a ∨ δ = 0) :
    credit (some (2 / ((a : ℚ) - δ))) ≤ credit (some δ) + a - 3 := by
  rw [credit_pos h, credit]
  have h1 : 1 ≤ a := by
    rcases ha with ha | rfl
    · exact ha
    · have h0 : 0 < a := by exact_mod_cast (show (0:ℚ) < a by linarith)
      omega
  have aux : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a := by omega
  rcases aux with rfl | rfl | rfl | rfl | h5
  all_goals
    norm_num at h ⊢
    split_ifs <;> first | omega | exfalso; linarith

/-- The local inequality. The initial state also accepts a first entry as low as −1. -/
theorem step (s : State) (a : ℤ) (ha : 1 ≤ a ∨ (s = some 0 ∧ -1 ≤ a)) :
    credit (next s a) + 6 * (gain s a : ℤ) ≤ credit s + a + 3 := by
  cases s with
  | none => norm_num [next, gain, credit] at *; omega
  | some δ =>
    simp only [next, gain]
    by_cases h : 0 < (a : ℚ) - δ
    · rw [ite_eq_right h.ne', ite_eq_left h]
      have h' := positive_step h (ha.imp_right fun hδ => Option.some.inj hδ.1)
      omega
    · rw [ite_eq_right h]
      have hc := credit_le (if (a : ℚ) - δ = 0 then none else some (2 / ((a : ℚ) - δ)))
      rcases ha with ha | ⟨he, ha⟩
      · have := credit_nonneg (some δ)
        omega
      · have he' := Option.some.inj he
        subst δ
        have : credit (some 0) = 2 := by norm_num [credit]
        omega

/-- At the right endpoint we need no remaining credit. -/
theorem last_step (s : State) (a : ℤ) (ha : -1 ≤ a) :
    6 * (gain s a : ℤ) ≤ credit s + a + 3 := by
  by_cases h : 1 ≤ a
  · have := step s a (.inl h)
    have := credit_nonneg (next s a)
    omega
  have h0 : (a : ℚ) ≤ 0 := by exact_mod_cast (show a ≤ 0 by omega)
  cases s with
  | none => simp only [credit, gain]; omega
  | some δ =>
    simp only [gain, credit]
    split_ifs <;> first | omega | exfalso; linarith

/-- A tail of interior entries followed by one right endpoint. -/
theorem tail_bound (s : State) (l : List ℤ) (z : ℤ) (hz : -1 ≤ z)
    (hl : ∀ a ∈ l, 1 ≤ a) :
    6 * (count s (l ++ [z]) : ℤ) ≤ credit s + (l ++ [z]).sum + 3 * ((l ++ [z]).length : ℤ) := by
  induction l generalizing s with
  | nil =>
    simp only [List.nil_append, count, zero_add, List.sum_cons, List.sum_nil, add_zero,
      List.length_cons, List.length_nil]
    have := last_step s z hz
    omega
  | cons a l ih =>
    have h := step s a (.inl (hl a List.mem_cons_self))
    have ih' := ih (next s a) (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    simp only [List.cons_append, count, List.sum_cons, List.length_cons]
    omega

/-- The pivot inequality, including both endpoints. Equivalently, if
M is the length minus the count, then ∑ (aᵢ − 3) ≥ −6M − 2. -/
theorem bound (a z : ℤ) (l : List ℤ) (ha : -1 ≤ a) (hz : -1 ≤ z)
    (hl : ∀ b ∈ l, 1 ≤ b) :
    let v := a :: (l ++ [z])
    6 * (count (some 0) v : ℤ) ≤ v.sum + 3 * (v.length : ℤ) + 2 := by
  have h := step (some 0) a (.inr ⟨rfl, ha⟩)
  have hc : credit (some 0) = 2 := by norm_num [credit]
  have ht := tail_bound (next (some 0) a) l z hz hl
  simp only [count, List.sum_cons, List.length_cons]
  omega

end ThresholdDistance.Pivots
