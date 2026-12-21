module

public import LittPilot
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

namespace Litt

abbrev Letters (m : ℕ) := Option (Bool × Fin (m+1))

def symb (m : ℕ) (b : Bool) (i : ℕ) : Letters m :=
  some (b, ⟨i % (m+1), Nat.mod_lt _ (by omega)⟩)

/- At each level reserve a common positive part for both reciprocal masses.
Adding the positive and negative parts of the desired difference leaves
the new probabilities small enough that the last letter gets positive mass. -/
def denom (k : ℚ) (d : ℕ → ℤ) : ℕ → Bool → ℚ
  | 0, _ => 1
  | i+1, b =>
    k * ((denom k d i false)^2 + (denom k d i true)^2) +
      max (if b then -(d (i+1) : ℚ) else (d (i+1) : ℚ)) 0

private theorem denom_bound {k : ℚ} (hk : 0 < k) (d : ℕ → ℤ) (i : ℕ) (b : Bool) :
    (denom k d i b)^2 * k ≤ denom k d (i+1) b := by
  rw [denom, mul_comm]
  apply le_trans _ (le_add_of_nonneg_right (le_max_right _ _))
  apply mul_le_mul_of_nonneg_left _ hk.le
  cases b
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

private theorem denom_pos {k : ℚ} (hk : 0 < k) (d : ℕ → ℤ) (i : ℕ) (b : Bool) :
    0 < denom k d i b := by
  induction i with
  | zero => simp [denom]
  | succ i ih => exact lt_of_lt_of_le (mul_pos (pow_pos ih 2) hk) (denom_bound hk d i b)

private theorem denom_gap (k : ℚ) (d : ℕ → ℤ) (i : ℕ) :
    denom k d (i+1) false - denom k d (i+1) true = (d (i+1) : ℚ) := by
  rw [denom, denom, add_sub_add_left_eq_sub]
  rcases le_total (0:ℚ) (d (i+1) : ℚ) with h | h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

private theorem complete_law {β : Type} [Fintype β] {k : ℚ}
    (big : (Fintype.card β : ℚ) < k) (w : β → ℚ)
    (bounds : ∀ a, 0 < w a ∧ w a ≤ 1 / k) :
    ∃ q : Option β → ℚ, IsLaw (fun a => (q a : ℝ)) ∧ ∀ a, q (some a) = w a := by
  have hk : 0 < k := lt_of_le_of_lt (Nat.cast_nonneg _) big
  have room : ∑ a, w a < 1 := by
    calc
      ∑ a, w a ≤ ∑ _a : β, (1 : ℚ) / k := Finset.sum_le_sum (fun a _ => (bounds a).2)
      _ = (Fintype.card β : ℚ) / k := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      _ < 1 := (div_lt_one hk).mpr big
  let q : Option β → ℚ := fun a => Option.elim a (1 - ∑ b, w b) w
  refine ⟨q, ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro a
    rw [Rat.cast_pos]
    cases a with
    | none => exact sub_pos.mpr room
    | some b => exact (bounds b).1
  · rw [← Rat.cast_sum, Fintype.sum_option]
    change ((1 - ∑ b, w b + ∑ b, w b : ℚ) : ℝ) = 1
    rw [sub_add_cancel, Rat.cast_one]

private theorem zimin_mass {m : ℕ} {k : ℚ} (hk : 0 < k) (d : ℕ → ℤ)
    (q : Letters m → ℚ)
    (assigned : ∀ b i, i < m+1 →
      q (symb m b i) = (denom k d i b)^2 / denom k d (i+1) b)
    (b : Bool) (i : ℕ) (hi : i ≤ m+1) :
    wordProb (fun a => (q a : ℝ)) (zimin (symb m b) i) = 1 / (denom k d i b : ℝ) := by
  induction i with
  | zero => simp [zimin, denom, wordProb]
  | succ i ih =>
    have hv : 0 < (denom k d i b : ℝ) := Rat.cast_pos.mpr (denom_pos hk d i b)
    have hw : 0 < (denom k d (i+1) b : ℝ) := Rat.cast_pos.mpr (denom_pos hk d (i+1) b)
    rw [zimin, grow, append_prob]
    change wordProb (fun a => (q a : ℝ)) (zimin (symb m b) i) *
      ((q (symb m b i) : ℝ) * wordProb (fun a => (q a : ℝ)) (zimin (symb m b) i)) = _
    rw [ih (by omega), assigned b i (by omega), Rat.cast_div, Rat.cast_pow]
    field_simp

/-- Assign rational probabilities to the fresh letters, with a spare positive
padding mass. The prescribed zero at the last level gives equal full masses. -/
theorem zimin_law (m : ℕ) (d : ℕ → ℤ) (_last : d (m+1) = 0) :
    ∃ q : Letters m → ℚ, IsLaw (fun a => (q a : ℝ)) ∧ ∀ i, 0 < i → i ≤ m+1 →
      1 / wordProb (fun a => (q a : ℝ)) (zimin (symb m false) i) -
      1 / wordProb (fun a => (q a : ℝ)) (zimin (symb m true) i) = (d i : ℝ) := by
  let k := (Fintype.card (Bool × Fin (m+1)) : ℚ) + 1
  have big : (Fintype.card (Bool × Fin (m+1)) : ℚ) < k := lt_add_one _
  have hk : 0 < k := lt_of_le_of_lt (Nat.cast_nonneg _) big
  let w : Bool × Fin (m+1) → ℚ := fun a =>
    (denom k d a.2.val a.1)^2 / denom k d (a.2.val+1) a.1
  have bounds : ∀ a, 0 < w a ∧ w a ≤ 1 / k := by
    rintro ⟨b,i⟩
    have hu := denom_pos hk d (i.val+1) b
    refine ⟨div_pos (pow_pos (denom_pos hk d i.val b) 2) hu, (div_le_div_iff₀ hu hk).mpr ?_⟩
    rw [one_mul]
    exact denom_bound hk d i.val b
  obtain ⟨q,hq,hw⟩ := complete_law big w bounds
  have assigned : ∀ b i, i < m+1 →
      q (symb m b i) = (denom k d i b)^2 / denom k d (i+1) b := by
    intro b i hi
    simp only [symb,hw,w,Nat.mod_eq_of_lt hi]
  refine ⟨q,hq,?_⟩
  rintro (_|i) hi hm
  · omega
  · rw [zimin_mass hk d q assigned false _ hm, zimin_mass hk d q assigned true _ hm,
        one_div_one_div, one_div_one_div, ← Rat.cast_sub, denom_gap, Rat.cast_intCast]

end Litt
