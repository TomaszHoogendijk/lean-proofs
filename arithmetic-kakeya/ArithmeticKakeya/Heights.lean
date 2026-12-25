import Mathlib

/-!
# Heights of rationals and the finite time sets `𝒬(P)`

`ht x = max |num x| (den x)`; `Qset P` is the finite set of rationals of height at most `P`.
-/

namespace AK

def ht (x : ℚ) : ℕ := max x.num.natAbs x.den

/-- The rationals `a / q` with `|a| ≤ P`, `1 ≤ q ≤ P`. -/
def Qset (P : ℕ) : Finset ℚ :=
  ((Finset.Icc (-(P : ℤ)) P) ×ˢ (Finset.Icc (1 : ℕ) P)).image (fun p => (p.1 : ℚ) / p.2)

lemma ht_div_le (a : ℤ) (q : ℕ) (hq : 0 < q) : ht ((a : ℚ) / q) ≤ max a.natAbs q := by
  have e : ((a : ℚ) / q) = Rat.divInt a q := by rw [Rat.divInt_eq_div]; simp
  have h1 : ((a : ℚ) / q).num ∣ a := by
    rw [e]; exact Rat.num_dvd a (by exact_mod_cast hq.ne')
  have h2 : ((a : ℚ) / q).den ∣ q := by
    have := Rat.den_dvd a q
    rw [← e] at this
    exact_mod_cast this
  unfold ht
  apply max_le
  · rcases eq_or_ne a 0 with rfl | ha
    · simp
    exact le_max_of_le_left (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natAbs_dvd_natAbs.mpr h1))
  · exact le_max_of_le_right (Nat.le_of_dvd hq h2)

lemma mem_Qset {P : ℕ} {x : ℚ} : x ∈ Qset P ↔ ht x ≤ P := by
  constructor
  · intro hx
    simp only [Qset, Finset.mem_image, Finset.mem_product, Finset.mem_Icc] at hx
    obtain ⟨⟨a, q⟩, ⟨⟨ha1, ha2⟩, hq1, hq2⟩, rfl⟩ := hx
    refine (ht_div_le a q (by omega)).trans (max_le ?_ hq2)
    omega
  · intro hx
    simp only [Qset, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨x.num, x.den⟩, ⟨⟨?_, ?_⟩, x.den_pos, ?_⟩, ?_⟩
    · have : x.num.natAbs ≤ P := le_of_max_le_left hx
      omega
    · have : x.num.natAbs ≤ P := le_of_max_le_left hx
      omega
    · exact le_of_max_le_right hx
    · simp [Rat.num_div_den]

lemma Qset_mono {P P' : ℕ} (h : P ≤ P') : Qset P ⊆ Qset P' := fun x hx =>
  mem_Qset.2 ((mem_Qset.1 hx).trans h)

lemma natCast_mem_Qset {P : ℕ} {n : ℕ} (_h1 : 1 ≤ P) (h : n ≤ P) : (n : ℚ) ∈ Qset P := by
  rw [mem_Qset]; unfold ht
  simp only [Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
  omega

/-- `Qset P` has at least `P` elements (it contains `1, …, P`). -/
lemma card_Qset_ge (P : ℕ) : P ≤ (Qset P).card := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · simp
  have hsub : (Finset.Icc 1 P).image (fun n : ℕ => (n : ℚ)) ⊆ Qset P := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
    exact natCast_mem_Qset hP (Finset.mem_Icc.1 hn).2
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc] at this
  omega

/-- Height of an integer fraction, in the form used for all closure bounds. -/
lemma ht_le_of_eq (x : ℚ) (a : ℤ) (q : ℤ) (hq : 0 < q) (hx : x = a / q) (B : ℕ)
    (ha : a.natAbs ≤ B) (hqB : q.natAbs ≤ B) : ht x ≤ B := by
  obtain ⟨q', rfl⟩ : ∃ q' : ℕ, q = q' := ⟨q.natAbs, by omega⟩
  rw [hx]
  have := ht_div_le a q' (by exact_mod_cast hq)
  rw [Int.cast_natCast]
  exact this.trans (max_le ha (by simpa using hqB))

lemma num_natAbs_le (x : ℚ) : x.num.natAbs ≤ ht x := le_max_left _ _
lemma den_le_ht (x : ℚ) : x.den ≤ ht x := le_max_right _ _
lemma one_le_ht (x : ℚ) : 1 ≤ ht x := (x.den_pos).trans_le (den_le_ht x)

lemma ht_neg (x : ℚ) : ht (-x) = ht x := by simp [ht]
lemma ht_inv (x : ℚ) : ht x⁻¹ ≤ ht x := by
  have hx' : x = x.num / x.den := (Rat.num_div_den x).symm
  have hd : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  rcases lt_trichotomy x.num 0 with h | h | h
  · refine ht_le_of_eq x⁻¹ (-(x.den : ℤ)) (-x.num) (by omega) ?_ (ht x) ?_ ?_
    · conv_lhs => rw [hx']
      have : (x.num : ℚ) ≠ 0 := by exact_mod_cast h.ne
      push_cast; field_simp
    · simpa using den_le_ht x
    · simpa using num_natAbs_le x
  · have : x = 0 := Rat.num_eq_zero.mp h
    subst this; simp [ht]
  · refine ht_le_of_eq x⁻¹ (x.den : ℤ) x.num h ?_ (ht x) ?_ ?_
    · conv_lhs => rw [hx']
      have : (x.num : ℚ) ≠ 0 := by exact_mod_cast h.ne'
      push_cast; field_simp
    · simpa using den_le_ht x
    · exact num_natAbs_le x

lemma ht_mul (x y : ℚ) : ht (x * y) ≤ ht x * ht y := by
  refine ht_le_of_eq (x * y) (x.num * y.num) (x.den * y.den)
    (by have := x.den_pos; have := y.den_pos; positivity) ?_ _ ?_ ?_
  · have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    have hy : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast; field_simp
  · rw [Int.natAbs_mul]; exact Nat.mul_le_mul (num_natAbs_le x) (num_natAbs_le y)
  · rw [Int.natAbs_mul]; simpa using Nat.mul_le_mul (den_le_ht x) (den_le_ht y)

lemma ht_add (x y : ℚ) : ht (x + y) ≤ 2 * (ht x * ht y) := by
  refine ht_le_of_eq (x + y) (x.num * y.den + y.num * x.den) (x.den * y.den)
    (by have := x.den_pos; have := y.den_pos; positivity) ?_ _ ?_ ?_
  · have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    have hy : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast; field_simp
  · refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_mul]
    have h1 := Nat.mul_le_mul (num_natAbs_le x) (den_le_ht y)
    have h2 := Nat.mul_le_mul (num_natAbs_le y) (den_le_ht x)
    simp only [Int.natAbs_natCast]
    nlinarith
  · rw [Int.natAbs_mul]
    have := Nat.mul_le_mul (den_le_ht x) (den_le_ht y)
    simp only [Int.natAbs_natCast]
    have : 1 ≤ ht x * ht y := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by have := one_le_ht x; omega) (by have := one_le_ht y; omega))
    omega

lemma ht_sub (x y : ℚ) : ht (x - y) ≤ 2 * (ht x * ht y) := by
  rw [sub_eq_add_neg]; simpa [ht_neg] using ht_add x (-y)

lemma ht_div (x y : ℚ) : ht (x / y) ≤ ht x * ht y := by
  rw [div_eq_mul_inv]
  exact (ht_mul x y⁻¹).trans (Nat.mul_le_mul_left _ (ht_inv y))

lemma ht_intCast (n : ℤ) : ht (n : ℚ) = max n.natAbs 1 := by simp [ht]

end AK
