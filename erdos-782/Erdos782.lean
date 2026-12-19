module

public import FormalConjecturesForMathlib.Combinatorics.AP.Basic
public import Mathlib.NumberTheory.PythagoreanTriples
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Zify
public import Mathlib.Tactic.IntervalCases

/-!
# Fermat's four squares theorem (Erdős 782, variant)

The descent on two related right triangles was inspired by A. van der
Poorten, *Fermat's Four Squares Theorem*, https://arxiv.org/abs/0712.3850.
We descend on the second coordinate of a pair giving a square product.
The last theorem uses the progression predicate from formal-conjectures.
-/

@[expose] public section

namespace Erdos782

private def F (x y : ℕ) := (x ^ 2 + y ^ 2) * (x ^ 2 + 4 * y ^ 2)

private lemma cancelSquare {k a : ℕ} (hk : 0 < k) (h : IsSquare (k ^ 2 * a)) :
    IsSquare a := by
  obtain ⟨t, ht⟩ := (isSquare_iff_exists_sq _).mp h
  have hd : k ∣ t := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨a, ht.symm⟩
  obtain ⟨r, rfl⟩ := hd
  rw [mul_pow] at ht
  exact (isSquare_iff_exists_sq _).mpr ⟨r, Nat.mul_left_cancel (by positivity) ht⟩

/-- Removing the common factor cannot increase the second coordinate. -/
private lemma reducePair {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hs : IsSquare (F x y)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∣ x ∧ b ≤ y ∧ a.Coprime b ∧ IsSquare (F a b) := by
  obtain ⟨g, a, b, hg, hc, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left y hx)
  refine ⟨a, b, Nat.pos_of_mul_pos_right hx, Nat.pos_of_mul_pos_right hy,
    dvd_mul_right _ _, Nat.le_mul_of_pos_right _ hg, hc, ?_⟩
  apply cancelSquare (k := g ^ 2) (by positivity)
  rwa [show (g ^ 2) ^ 2 * F a b = F (a * g) (b * g) by unfold F; ring]

private lemma squareModThree (x : ℕ) : x ^ 2 % 3 = 0 ∨ x ^ 2 % 3 = 1 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0 < 3)
  interval_cases x % 3 <;> decide

private lemma factorsCoprime {x y : ℕ} (hc : x.Coprime y) :
    Nat.Coprime (x ^ 2 + y ^ 2) (x ^ 2 + 4 * y ^ 2) := by
  by_contra hn
  obtain ⟨p, hp, h₁, h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hd : p ∣ 3 * y ^ 2 := by
    apply (Nat.dvd_add_right h₁).mp
    rwa [show x ^ 2 + y ^ 2 + 3 * y ^ 2 = x ^ 2 + 4 * y ^ 2 by ring]
  have hy : p ∣ y ^ 2 := by
    rcases hp.dvd_mul.mp hd with h3 | h
    · have heq : p = 3 := ((Nat.dvd_prime Nat.prime_three).mp h3).resolve_left hp.ne_one
      subst p
      rw [Nat.dvd_iff_mod_eq_zero] at h₁ ⊢
      have hx3 := squareModThree x
      have hy3 := squareModThree y
      omega
    · exact h
  have hx := (Nat.dvd_add_left hy).mp h₁
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (hp.dvd_of_dvd_pow hx)
    (hp.dvd_of_dvd_pow hy) hc

private lemma squareFactor {a b : ℕ} (hc : a.Coprime b) (hs : IsSquare (a * b)) :
    IsSquare a := by
  obtain ⟨t, ht⟩ := (isSquare_iff_exists_sq _).mp hs
  exact (isSquare_iff_exists_sq _).mpr
    (exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.gcd_eq_one) ht)

/-- Use positive parameters so both are strictly smaller than the even leg. -/
private lemma parameters {x y : ℕ} (ho : Odd x) (hy : 0 < y) (hc : x.Coprime y)
    (hs : IsSquare (x ^ 2 + y ^ 2)) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ x + n ^ 2 = m ^ 2 ∧ y = 2 * m * n ∧ (Odd m ∨ Odd n) := by
  obtain ⟨z, hz⟩ := (isSquare_iff_exists_sq _).mp hs
  have hzpos : 0 < z := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    simp at hz
    omega
  have ht : PythagoreanTriple x y z := by
    unfold PythagoreanTriple
    simp only [← sq]
    exact_mod_cast hz
  have hodd := Nat.odd_iff.mp ho
  obtain ⟨m, n, h₁, h₂, _, _, hpar, hm⟩ := ht.coprime_classification'
    (by rw [Int.gcd_natCast_natCast]; exact hc) (by omega) (by omega)
  have hmn : 0 < 2 * m * n := h₂ ▸ (by exact_mod_cast hy : (0 : ℤ) < y)
  have hn : 0 < n := pos_of_mul_pos_right hmn (by omega)
  have hm' : 0 < m := by
    have := pos_of_mul_pos_left hmn hn.le
    omega
  refine ⟨m.toNat, n.toNat, by omega, by omega, ?_, ?_, ?_⟩
  · zify
    rw [Int.toNat_of_nonneg hn.le, Int.toNat_of_nonneg hm]
    omega
  · zify
    rw [Int.toNat_of_nonneg hm, Int.toNat_of_nonneg hn.le]
    exact h₂
  · rw [Nat.odd_iff, Nat.odd_iff]
    omega

/-- Eliminate one pair of parameters without factoring the common product. -/
private lemma nextPair {m n p q : ℕ} (hp : 0 < p) (h : m ^ 2 + q ^ 2 = p ^ 2 + n ^ 2)
    (hprod : p * q = 2 * m * n) : IsSquare (F p n) := by
  have heq : p ^ 2 * (p ^ 2 + n ^ 2) = m ^ 2 * (p ^ 2 + 4 * n ^ 2) := by
    calc
      _ = p ^ 2 * (m ^ 2 + q ^ 2) := by rw [h]
      _ = m ^ 2 * p ^ 2 + (p * q) ^ 2 := by ring
      _ = _ := by rw [hprod]; ring
  apply cancelSquare hp
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨m * (p ^ 2 + 4 * n ^ 2), ?_⟩
  unfold F
  rw [← mul_assoc, heq]
  ring

private lemma descend {x y : ℕ} (ho : Odd x) (hy : 0 < y) (hc : x.Coprime y)
    (hs : IsSquare (F x y)) :
    ∃ a b : ℕ, Odd a ∧ 0 < b ∧ b < y ∧ IsSquare (F a b) := by
  have hcop := factorsCoprime hc
  unfold F at hs
  have h₁ := squareFactor hcop hs
  rw [mul_comm] at hs
  have h₂ := squareFactor hcop.symm hs
  rw [show 4 * y ^ 2 = (2 * y) ^ 2 by ring] at h₂
  obtain ⟨m, n, hm, hn, hmn, hym, _⟩ := parameters ho hy hc h₁
  obtain ⟨p, q, hp, hq, hpq, hyp, hor⟩ := parameters ho (by positivity)
    ((Nat.coprime_two_right.mpr ho).mul_right hc) h₂
  have heq : m ^ 2 + q ^ 2 = p ^ 2 + n ^ 2 := by omega
  have hprod : p * q = 2 * m * n := by
    rw [mul_assoc] at hyp
    omega
  rcases hor with hop | hoq
  · refine ⟨p, n, hop, hn, ?_, nextPair hp heq hprod⟩
    rw [hym, mul_assoc]
    have := Nat.le_mul_of_pos_left n hm
    omega
  · refine ⟨q, m, hoq, hm, ?_, nextPair (m := n) (q := p) hq (by omega) ?_⟩
    · rw [hym, mul_assoc]
      have := Nat.le_mul_of_pos_right m hn
      omega
    · rw [mul_comm q p, hprod]
      ring

private lemma noOddPair (y : ℕ) : ∀ x : ℕ, Odd x → 0 < y → ¬IsSquare (F x y) := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    intro x ho hy hs
    have hx : 0 < x := by
      have := Nat.odd_iff.mp ho
      omega
    obtain ⟨a, b, _, hb, ha, hle, hc, hsq⟩ := reducePair hx hy hs
    have hoa := Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr ho).coprime_dvd_left ha)
    obtain ⟨u, v, hu, hv, hlt, hnew⟩ := descend hoa hb hc hsq
    exact ih v (hlt.trans_le hle) u hu hv hnew

private lemma noPair {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : ¬IsSquare (F x y) := by
  intro hs
  obtain ⟨a, b, ha, hb, _, _, hc, hsq⟩ := reducePair hx hy hs
  rcases Nat.even_or_odd a with hev | hod
  · obtain ⟨u, hu⟩ := even_iff_two_dvd.mp hev
    subst a
    have hob := Nat.coprime_two_left.mp (hc.coprime_dvd_left (dvd_mul_right _ _))
    apply noOddPair u b hob (by omega)
    apply cancelSquare (k := 2) (by decide)
    rwa [show 2 ^ 2 * F b u = F (2 * u) b by unfold F; ring]
  · exact noOddPair b a hod hb hsq

/-- No positive common difference works, including when the start is zero. -/
theorem no_four_squares {a h : ℕ} (hh : 0 < h) (s₀ : IsSquare a)
    (s₁ : IsSquare (a + h)) (s₂ : IsSquare (a + 2 * h)) (s₃ : IsSquare (a + 3 * h)) :
    False := by
  obtain ⟨A, hA⟩ := (isSquare_iff_exists_sq _).mp s₀
  obtain ⟨B, hB⟩ := (isSquare_iff_exists_sq _).mp s₁
  obtain ⟨C, hC⟩ := (isSquare_iff_exists_sq _).mp s₂
  obtain ⟨D, hD⟩ := (isSquare_iff_exists_sq _).mp s₃
  have hBpos : 0 < B := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    simp at hB
    omega
  have hCpos : 0 < C := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    simp at hC
    omega
  let P := B * C + A * D
  have houter : (B * C) ^ 2 = (A * D) ^ 2 + 2 * h ^ 2 := by
    rw [mul_pow, mul_pow, ← hB, ← hC, ← hD, ← hA]
    ring
  have hP : P ^ 2 + 2 * h ^ 2 = 2 * (B * C) * P := by
    unfold P
    nlinarith only [houter]
  have hmiddle : 4 * (B * C) ^ 2 + h ^ 2 = (B ^ 2 + C ^ 2) ^ 2 := by
    rw [mul_pow, ← hB, ← hC]
    ring
  apply noPair (x := P) (by unfold P; positivity) hh
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨P * (B ^ 2 + C ^ 2), ?_⟩
  calc
    F P h = (P ^ 2 + 2 * h ^ 2) ^ 2 + h ^ 2 * P ^ 2 := by unfold F; ring
    _ = P ^ 2 * (4 * (B * C) ^ 2 + h ^ 2) := by rw [hP]; ring
    _ = _ := by rw [hmiddle, mul_pow]

/-- The natural squares contain no four-term arithmetic progression. -/
theorem erdos_782.variants.no_four_term_ap :
    Set.IsAPOfLengthFree {n : ℕ | IsSquare n} 4 := by
  rintro t ht ⟨a, d, hcard, heq⟩
  have hd : 0 < d := by
    by_contra! hn
    have : d = 0 := by omega
    subst d
    have hsingle : t = {a} := by
      rw [heq]
      ext x
      simp only [smul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, by norm_num, h.symm⟩⟩
    rw [hsingle] at hcard
    norm_num at hcard
  have hs (i : ℕ) (hi : i < 4) : IsSquare (a + i * d) := by
    apply ht
    rw [heq]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  exact (no_four_squares hd (by simpa using hs 0 (by decide)) (by simpa using hs 1 (by decide))
    (hs 2 (by decide)) (hs 3 (by decide))).elim

end Erdos782

#print axioms Erdos782.erdos_782.variants.no_four_term_ap
