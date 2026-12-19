import BatchCodesEvenQ.Serving
import BatchCodesEvenQ.LowerBound
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# The minimum length at list size N+1

This proves the equality over every finite field with more than two
elements. The last theorem specializes it to the remaining even orders
in Open Problem 3.13.
-/

namespace BatchCodesEvenQ
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] {s : ℕ}

/-- The two vectors can be chosen distinct on each point. -/
theorem exists_doubled (hq : 2 < Fintype.card K) (s : ℕ) :
    ∃ C : Server K s → Vec K s, Doubled C ∧ Function.Injective C := by
  have hu : 1 < Fintype.card Kˣ := by rw [Fintype.card_units]; omega
  obtain ⟨u, hu1⟩ := Fintype.exists_ne_of_one_lt_card hu 1
  let C : Server K s → Vec K s :=
    Sum.elim (fun p => p.rep) (fun p => (u : K) • p.rep)
  have hc : Doubled C := by
    intro p
    exact ⟨orbit_rep p, (orbit_smul u.ne_zero _).trans (orbit_rep p)⟩
  have hne (p : Point K s) : C (.inl p) ≠ C (.inr p) := by
    intro h
    apply hu1
    apply Units.ext
    rw [Units.val_one]
    apply (smul_left_injective K p.rep_nonzero)
    exact h.symm.trans (one_smul K p.rep).symm
  refine ⟨C, hc, ?_⟩
  intro x y he
  have ho := congrArg orbit he
  cases x <;> cases y <;> simp only [fun p => (hc p).1, fun p => (hc p).2,
    Option.some.injEq] at ho <;> subst_vars
  · rfl
  · exact (hne _ he).elim
  · exact (hne _ he.symm).elim
  · rfl

/-- A matrix of length 2N with distinct, nonzero columns and locality two. -/
theorem exists_optimal_matrix (hq : 2 < Fintype.card K) (hs : 0 < s) :
    ∃ M : Matrix (Fin s) (Fin (2 * N (Fintype.card K) s)) K,
      Function.Injective M.col ∧ (∀ j, M.col j ≠ 0) ∧
      ∀ r : Fin (N (Fintype.card K) s + 1) → Vec K s,
        (∀ i, r i ≠ 0) → ServesLocally M.col r := by
  obtain ⟨C, hc, hinj⟩ := exists_doubled hq s
  have hC : ∀ j, C j ≠ 0 := by
    rintro (p | p) hj
    · have h := (hc p).1
      simp [hj] at h
    · have h := (hc p).2
      simp [hj] at h
  have hcard : Fintype.card (Server K s) = 2 * N (Fintype.card K) s := by
    rw [Fintype.card_sum, point_count, two_mul]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨Matrix.of (fun i j => C (e.symm j) i), hinj.comp e.symm.injective,
    fun j => hC (e.symm j), fun r hr => ?_⟩
  exact (doubled_serves hq hs hc (Fintype.card_fin _) r hr).reindex e

/-- Equality over any specified finite field of order greater than two. -/
theorem fb_over (K : Type*) [Field K] [Fintype K] (s : ℕ)
    (hq : 2 < Fintype.card K) (hs : 0 < s) :
    FBOver K s (N (Fintype.card K) s + 1) = 2 * N (Fintype.card K) s := by
  obtain ⟨M, _, _, hM⟩ := exists_optimal_matrix hq hs
  let lengths : Set ℕ := {n | ∃ A : Matrix (Fin s) (Fin n) K,
    IsBatch A (N (Fintype.card K) s + 1)}
  have hm : 2 * N (Fintype.card K) s ∈ lengths := ⟨M, fun r hr => (hM r hr).serves⟩
  refine Nat.le_antisymm (Nat.sInf_le hm) ?_
  obtain ⟨A, hA⟩ := Nat.sInf_mem (show lengths.Nonempty from ⟨_, hm⟩)
  exact batch_lower A hA

/-- Numerical version of the minimum. The implicit prime-power condition
is precisely the requirement that a field of order q exists. -/
def FB (s t q : ℕ) [h : Fact (IsPrimePow q)] : ℕ :=
  have : Fact q.minFac.Prime := ⟨Nat.minFac_prime h.out.ne_one⟩
  FBOver (GaloisField q.minFac (q.factorization q.minFac)) s t

/-- The unified result for prime powers q > 2. -/
theorem fb_prime_power (q s : ℕ) [h : Fact (IsPrimePow q)] (hq : 2 < q) (hs : 0 < s) :
    FB s (N q s + 1) q = 2 * N q s := by
  have : Fact q.minFac.Prime := ⟨Nat.minFac_prime h.out.ne_one⟩
  let F := GaloisField q.minFac (q.factorization q.minFac)
  let _ : Fintype F := Fintype.ofFinite F
  have he := h.out.minFac_pow_factorization_eq
  have hn : q.factorization q.minFac ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at he
    omega
  have hc : Fintype.card F = q :=
    (Nat.card_eq_fintype_card.symm.trans (GaloisField.card _ _ hn)).trans he
  have hF := fb_over F s (hq.trans_eq hc.symm) hs
  rw [hc] at hF
  exact hF

/-- The last case listed in §5 of arXiv:2611.34382. -/
theorem fb_even (q s : ℕ) [Fact (Even q)] (hq : 4 ≤ q) (hs : 3 ≤ s)
    [Fact (IsPrimePow q)] : FB s (N q s + 1) q = 2 * N q s :=
  fb_prime_power q s (by omega) (by omega)

end
end BatchCodesEvenQ
