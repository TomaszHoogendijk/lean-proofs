module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# A finite sieve for the first n squarefree tests

All quotients below are natural-number quotients. The cutoff is Y = 2n+1.
If M is the product of the small prime squares, put B = M Y + n and X = Y B.
For each position at most 2B multipliers in [1,X] are excluded.
-/

@[expose] public section

namespace Erdos675.Sieve

open Finset

/-- Multiply only the squares of the primes up through Y. -/
def modulus (Y : ℕ) : ℕ := ∏ p ∈ (range (Y + 1)).filter Nat.Prime, p ^ 2

lemma modulus_pos (Y : ℕ) : 0 < modulus Y :=
  prod_pos fun _ hp => pow_pos (mem_filter.mp hp).2.pos _

private lemma small_dvd {p Y : ℕ} (hp : p.Prime) (hle : p ≤ Y) : p ^ 2 ∣ modulus Y :=
  dvd_prod_of_mem (fun i : ℕ => i ^ 2)
    (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩)

private lemma large_coprime {q Y : ℕ} (hq : q.Prime) (hlt : Y < q) :
    Nat.Coprime (q ^ 2) (modulus Y) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  obtain ⟨hpY, hp'⟩ := mem_filter.mp hp
  have := mem_range.mp hpY
  exact (((Nat.coprime_primes hq hp').mpr (by omega)).pow_left 2).pow_right 2

/-- A composite index excludes no multipliers. -/
private def hits (Y X a q : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun s => q.Prime ∧ q ^ 2 ∣ a + modulus Y * s

/-- All hits have the same remainder, so their quotients distinguish them. -/
private lemma card_hits {Y q : ℕ} (hlt : Y < q) (X a : ℕ) :
    (hits Y X a q).card ≤ X / q ^ 2 + 1 := by
  rw [← card_range (X / q ^ 2 + 1)]
  apply card_le_card_of_injOn (fun s => s / q ^ 2)
  · intro s hs
    have hsX := (mem_Icc.mp (mem_filter.mp hs).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hsX))
  · intro s hs t ht he
    obtain ⟨_, hq, hds⟩ := mem_filter.mp hs
    obtain ⟨_, _, hdt⟩ := mem_filter.mp ht
    have hmod : s ≡ t [MOD q ^ 2] :=
      Nat.ModEq.cancel_left_of_coprime (large_coprime hq hlt)
        (Nat.ModEq.add_left_cancel' a (hds.modEq_zero_nat.trans hdt.modEq_zero_nat.symm))
    change s / q ^ 2 = t / q ^ 2 at he
    change s % q ^ 2 = t % q ^ 2 at hmod
    calc
      s = s % q ^ 2 + q ^ 2 * (s / q ^ 2) := (Nat.mod_add_div ..).symm
      _ = t := by rw [he, hmod, Nat.mod_add_div]

/-- Integer telescoping step. Multiplication by k+1 avoids rounding issues. -/
private lemma quotient_step (X : ℕ) {k : ℕ} (hk : 0 < k) :
    X / (k + 1) ^ 2 + X / (k + 1) ≤ X / k := by
  have h : X / (k + 1) ^ 2 * k ≤ X / (k + 1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [mul_assoc]
    calc
      _ ≤ X / (k + 1) ^ 2 * ((k + 1) * (k + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ ≤ X := by rw [← sq]; exact Nat.div_mul_le_self ..
  apply (Nat.le_div_iff_mul_le hk).mpr
  rw [add_mul]
  calc
    _ ≤ X / (k + 1) + X / (k + 1) * k := Nat.add_le_add_right h _
    _ = X / (k + 1) * (k + 1) := by ring
    _ ≤ X := Nat.div_mul_le_self ..

private lemma sum_quotients (X : ℕ) {Y B : ℕ} (hY : 0 < Y) (hB : Y ≤ B) :
    (∑ k ∈ Ico Y B, X / (k + 1) ^ 2) + X / B ≤ X / Y := by
  induction B, hB using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ico_succ_top hk, add_assoc]
    exact (Nat.add_le_add_left (quotient_step X (hY.trans_le hk)) _).trans ih

/-- Index the possible large prime q by k = q-1, including q = B. -/
private def excluded (Y B a : ℕ) : Finset ℕ :=
  (Ico Y B).biUnion fun k => hits Y (Y * B) a (k + 1)

private lemma card_excluded {Y B : ℕ} (hY : 0 < Y) (hB : Y ≤ B) (a : ℕ) :
    (excluded Y B a).card ≤ 2 * B := by
  have hsum := sum_quotients (Y * B) hY hB
  rw [Nat.mul_div_cancel_left _ hY] at hsum
  calc
    _ ≤ ∑ k ∈ Ico Y B, (hits Y (Y * B) a (k + 1)).card := card_biUnion_le
    _ ≤ ∑ k ∈ Ico Y B, (Y * B / (k + 1) ^ 2 + 1) :=
      sum_le_sum fun k hk => card_hits (Nat.lt_succ_of_le (mem_Ico.mp hk).1) _ _
    _ ≤ 2 * B := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, Nat.card_Ico, two_mul]
      exact Nat.add_le_add ((Nat.le_add_right _ _).trans hsum) (Nat.sub_le B Y)

private lemma exists_survivor {n Y B : ℕ} (hn : 2 * n < Y) (hB : Y ≤ B) :
    ∃ s ∈ Icc 1 (Y * B), ∀ a ∈ Icc 1 n, s ∉ excluded Y B a := by
  have hY : 0 < Y := by omega
  have hcard : ((Icc 1 n).biUnion (excluded Y B)).card < (Icc 1 (Y * B)).card := by
    calc
      _ ≤ ∑ a ∈ Icc 1 n, (excluded Y B a).card := card_biUnion_le
      _ ≤ ∑ _a ∈ Icc 1 n, 2 * B := sum_le_sum fun a _ => card_excluded hY hB a
      _ = (2 * n) * B := by simp [Nat.card_Icc]; ring
      _ < Y * B := Nat.mul_lt_mul_of_pos_right hn (by omega)
      _ = _ := by simp [Nat.card_Icc]
  obtain ⟨s, hs, hnot⟩ := exists_mem_notMem_of_card_lt_card hcard
  exact ⟨s, hs, fun a ha h => hnot (mem_biUnion.mpr ⟨a, ha, h⟩)⟩

/-- The upper cutoff works even at the last candidate and last position. -/
private lemma large_bound {n a Y B s q : ℕ} (ha : a ∈ Icc 1 n) (hs : s ∈ Icc 1 (Y * B))
    (hB : B = modulus Y * Y + n) (hd : q ^ 2 ∣ a + modulus Y * s) : q ≤ B := by
  obtain ⟨ha₀, ha₁⟩ := mem_Icc.mp ha
  have hs₁ := (mem_Icc.mp hs).2
  have hBpos : 0 < B := by omega
  have hsq : q ^ 2 ≤ B ^ 2 := by
    calc
      _ ≤ a + modulus Y * s := Nat.le_of_dvd (by omega) hd
      _ ≤ n + modulus Y * (Y * B) := Nat.add_le_add ha₁ (Nat.mul_le_mul_left _ hs₁)
      _ ≤ n * B + modulus Y * (Y * B) :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hBpos) _
      _ = (modulus Y * Y + n) * B := by ring
      _ = B ^ 2 := by rw [← hB, sq]
  nlinarith only [hsq]

private lemma preserves {n Y B a s : ℕ} (hn : n ≤ Y) (hB : B = modulus Y * Y + n)
    (ha : a ∈ Icc 1 n) (hs : s ∈ Icc 1 (Y * B)) (hgood : s ∉ excluded Y B a) :
    Squarefree a ↔ Squarefree (a + modulus Y * s) := by
  rw [Nat.squarefree_iff_prime_squarefree, Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro h q hq hd
    rw [← sq] at hd
    rcases le_or_gt q Y with hsmall | hlarge
    · have hdiv := (small_dvd hq hsmall).mul_right s
      exact h q hq (by rw [← sq]; exact (Nat.dvd_add_left hdiv).mp hd)
    · have hqB := large_bound ha hs hB hd
      obtain _ | k := q
      · omega
      exact hgood (mem_biUnion.mpr ⟨k, mem_Ico.mpr ⟨by omega, by omega⟩,
        mem_filter.mpr ⟨hs, hq, hd⟩⟩)
  · intro h p hp hd
    obtain ⟨ha₀, ha₁⟩ := mem_Icc.mp ha
    have hpY : p ≤ Y := by
      have hpa := Nat.le_of_dvd ha₀ (dvd_trans (dvd_mul_right p p) hd)
      omega
    apply h p hp
    rw [← sq] at hd ⊢
    exact dvd_add hd ((small_dvd hp hpY).mul_right s)

/-- A finite upper bound for the multiplier s in the translation t = M s. -/
def searchLimit (n : ℕ) : ℕ :=
  let Y := 2 * n + 1
  Y * (modulus Y * Y + n)

/-- A bounded multiplier preserves every squarefree test in the prefix. -/
theorem exists_multiplier (n : ℕ) :
    ∃ s ∈ Icc 1 (searchLimit n), ∀ a : ℕ, 1 ≤ a → a ≤ n →
      (Squarefree a ↔ Squarefree (a + modulus (2 * n + 1) * s)) := by
  let Y := 2 * n + 1
  let B := modulus Y * Y + n
  have hY : 2 * n < Y := Nat.lt_succ_self _
  have hB : Y ≤ B := (Nat.le_mul_of_pos_left Y (modulus_pos Y)).trans (Nat.le_add_right ..)
  obtain ⟨s, hs, hgood⟩ := exists_survivor hY hB
  refine ⟨s, hs, fun a ha han => ?_⟩
  have hmem : a ∈ Icc 1 n := mem_Icc.mpr ⟨ha, han⟩
  exact preserves (by omega) rfl hmem hs (hgood a hmem)

end Erdos675.Sieve
