import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith

/-!
# The valuation estimate at the full list size

For q = p^e, we want vₚ(m!) < vₚ((m-j)!) + e*j for every 0 < j ≤ m.
We first lift the estimate from m to q*m+1. The crucial final step is to
lift it *once more by one* whenever q does not divide the new length.
For m = 1+q+...+q^(s-1) this works for all q > 2.
-/

namespace BatchCodesEvenQ

open Nat Finset

/-- Number of projective points in dimension s over a field of order q. -/
def N (q s : ℕ) : ℕ := (q ^ s - 1) / (q - 1)

/-- The falling factorial estimate, written without subtraction. -/
def FactorialBound (p e m : ℕ) : Prop :=
  ∀ n < m, padicValNat p m.factorial + e * n < padicValNat p n.factorial + e * m

variable {p e m : ℕ} [hp : Fact p.Prime]

/-- Iteration of Legendre's recursion, with the coefficient evaluated at 1. -/
private theorem factorial_scale (p : ℕ) [Fact p.Prime] (e n : ℕ) :
    padicValNat p (p ^ e * n).factorial =
      padicValNat p n.factorial + padicValNat p (p ^ e).factorial * n := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ', mul_assoc, padicValNat_factorial_mul, padicValNat_factorial_mul, ih]
    ring

private theorem next_factorial (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicValNat p (n+1).factorial = padicValNat p (n+1) + padicValNat p n.factorial := by
  rw [factorial_succ, padicValNat.mul (succ_ne_zero n) (factorial_ne_zero n)]

theorem FactorialBound.next (h : FactorialBound p e m) (hdiv : ¬ p ^ e ∣ m + 1) :
    FactorialBound p e (m + 1) := by
  have hv : padicValNat p (m+1) < e :=
    lt_of_not_ge (fun hle => hdiv ((padicValNat_dvd_iff_le (succ_ne_zero m)).2 hle))
  intro n hn
  rw [next_factorial, mul_add, mul_one]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl | hnm
  · omega
  · have := h n hnm
    omega

/-- Between successive multiples of q, the valuation of each new factor is
less than e. Just before a multiple q*(k+1), use the bound for k < m. -/
theorem FactorialBound.lift (h : FactorialBound p e m) (he : 0 < e) :
    FactorialBound p e (p ^ e * m + 1) := by
  let q := p ^ e
  let c := padicValNat p q.factorial
  have hq : 0 < q := pow_pos hp.out.pos e
  have hc : c + e ≤ e * q := by
    have hc' : c < q := padicValNat_factorial_lt_of_ne_zero p hq.ne'
    nlinarith
  have hv : padicValNat p (q * m + 1).factorial = padicValNat p m.factorial + c * m := by
    have hpd : p ∣ q * m := dvd_mul_of_dvd_left (dvd_pow_self p he.ne') _
    have hnd : ¬p ∣ q * m + 1 := by
      rw [← Nat.dvd_add_iff_right hpd]
      exact hp.out.not_dvd_one
    rw [next_factorial, padicValNat.eq_zero_of_not_dvd hnd, zero_add]
    exact factorial_scale p e m
  intro n hn
  rw [hv]
  refine Nat.decreasingInduction' (P := fun i =>
    padicValNat p m.factorial + c * m + e * i <
      padicValNat p i.factorial + e * (q * m + 1)) ?_ (Nat.le_of_lt_succ hn) ?_
  · intro i hi _ ih
    by_cases hd : q ∣ i + 1
    · obtain ⟨k, hk⟩ := hd
      cases k with
      | zero => simp at hk
      | succ k =>
        have hkm : k + 1 ≤ m := Nat.le_of_mul_le_mul_left (by rw [← hk]; exact hi) hq
        have hprev := h k hkm
        have hit : padicValNat p i.factorial + e = padicValNat p k.factorial + c * (k+1) := by
          have ht := factorial_scale p e (k+1)
          change padicValNat p (q * (k+1)).factorial = _ at ht
          rw [← hk, next_factorial, hk, padicValNat.mul hq.ne' (succ_ne_zero k),
            show padicValNat p q = e from padicValNat.prime_pow e, next_factorial] at ht
          simp only [Nat.succ_eq_add_one] at ht
          unfold c q
          omega
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
        linarith only [hprev, hit, Nat.mul_le_mul_right d hc,
          congrArg (fun t => e * t) hk]
    · have hsmall : padicValNat p (i+1) < e :=
        lt_of_not_ge (fun hle => hd ((padicValNat_dvd_iff_le (succ_ne_zero i)).2 hle))
      rw [next_factorial, mul_add e i, mul_one] at ih
      omega
  · rw [← show padicValNat p (q * m).factorial = padicValNat p m.factorial + c * m
            from factorial_scale p e m, mul_add, mul_one]
    unfold q
    omega

/-- The projective point count satisfies the bound (compare Lemma 3.5 of
Barouch Essayag and Lev Zabokritskiy). -/
theorem factorialBound_N (he : 0 < e) (s : ℕ) :
    FactorialBound p e (N (p ^ e) s) := by
  have hq : 2 ≤ p ^ e := Nat.one_lt_pow he.ne' hp.out.one_lt
  rw [N, ← Nat.geomSum_eq hq]
  induction s with
  | zero => simp [FactorialBound]
  | succ s ih =>
    rw [geom_sum_succ]
    exact ih.lift he

/-- The extra factor is harmless even in characteristic two. The only
excluded field order is 2, since q divides N+1 precisely when q divides 2. -/
theorem factorialBound_list (hq : 2 < p ^ e) (s : ℕ) (hs : 0 < s) :
    FactorialBound p e (N (p ^ e) s + 1) := by
  have he : 0 < e := Nat.pos_of_ne_zero (by intro h; simp [h] at hq)
  apply (factorialBound_N (p := p) he s).next
  cases s with
  | zero => omega
  | succ s =>
    rw [N, ← Nat.geomSum_eq hq.le, geom_sum_succ, add_assoc,
      ← Nat.dvd_add_iff_right (dvd_mul_right (p ^ e) _)]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hq

end BatchCodesEvenQ
