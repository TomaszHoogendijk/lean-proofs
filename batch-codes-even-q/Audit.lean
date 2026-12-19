import BatchCodesEvenQ
import Lean.Util.CollectAxioms
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Checks from a client of the library

Here the specification uses explicit coordinate sums, arbitrary matrices,
and an actual least element. It does not mention projective points, locality,
the definition of FB, or a particular finite-field construction.
-/

open BatchCodesEvenQ
namespace Specification

variable {K : Type*} [Field K] {s n t : ℕ}

def works (M : Matrix (Fin s) (Fin n) K) (t : ℕ) : Prop :=
  ∀ r : Fin t → Fin s → K, (∀ i, r i ≠ 0) →
    ∃ R : Fin t → Finset (Fin n),
      (∀ i j, i ≠ j → ∀ a ∈ R i, a ∉ R j) ∧
      ∀ i, ∃ c : Fin n → K, ∀ k, ∑ j ∈ R i, c j * M k j = r i k

theorem works_iff (M : Matrix (Fin s) (Fin n) K) : works M t ↔ IsBatch M t := by
  unfold works IsBatch Serves
  refine forall_congr' fun r => imp_congr_right fun _ => exists_congr fun R => and_congr ?_ ?_
  · exact ⟨fun h i j hij => Finset.disjoint_left.mpr (fun a ha => h i j hij a ha),
      fun h i j hij a ha => Finset.disjoint_left.mp (h hij) ha⟩
  · refine forall_congr' fun i => ?_
    rw [Recovers, Submodule.mem_span_image_finset_iff_exists_fun']
    refine exists_congr fun c => ?_
    rw [funext_iff]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]

/-- A direct external formulation of the conclusion for all finite fields with q > 2. -/
theorem least_length (K : Type*) [Field K] [Fintype K] (q s : ℕ)
    (hk : Fintype.card K = q) (hq : 2 < q) (hs : 0 < s) :
    IsLeast {n : ℕ | ∃ M : Matrix (Fin s) (Fin n) K,
      works M ((q ^ s - 1) / (q - 1) + 1)} (2 * ((q ^ s - 1) / (q - 1))) := by
  subst q
  constructor
  · obtain ⟨M, _, _, h⟩ := exists_optimal_matrix hq hs
    exact ⟨M, (works_iff M).mpr fun r hr => (h r hr).serves⟩
  · rintro n ⟨M, hm⟩
    exact batch_lower M ((works_iff M).mp hm)

/-- The same minimum with the full generator-matrix rank explicitly imposed. -/
theorem least_generator_length (K : Type*) [Field K] [Fintype K] (q s : ℕ)
    (hk : Fintype.card K = q) (hq : 2 < q) (hs : 0 < s) :
    IsLeast {n : ℕ | ∃ M : Matrix (Fin s) (Fin n) K,
      M.rank = s ∧ works M ((q ^ s - 1) / (q - 1) + 1)}
      (2 * ((q ^ s - 1) / (q - 1))) := by
  obtain ⟨⟨M, hm⟩, hmin⟩ := least_length K q s hk hq hs
  refine ⟨⟨M, ((works_iff M).mp hm).full_rank (Nat.succ_pos _), hm⟩, ?_⟩
  rintro n ⟨A, _, ha⟩
  exact hmin ⟨A, ha⟩

local instance : Fact (IsPrimePow 4) :=
  ⟨(isPrimePow_nat_iff _).mpr ⟨2, 2, Nat.prime_two, by decide, rfl⟩⟩
local instance : Fact (IsPrimePow 8) :=
  ⟨(isPrimePow_nat_iff _).mpr ⟨2, 3, Nat.prime_two, by decide, rfl⟩⟩
local instance : Fact (Even 4) := ⟨2, rfl⟩
local instance : Fact (Even 8) := ⟨4, rfl⟩

theorem pg24 : FB 3 22 4 = 42 := fb_even 4 3 (by decide) (by decide)
theorem pg34 : FB 4 86 4 = 170 := fb_even 4 4 (by decide) (by decide)
theorem pg28 : FB 3 74 8 = 146 := fb_even 8 3 (by decide) (by decide)

end Specification

#print axioms factorialBound_list
#print axioms permanent_ne_zero
#print axioms labelled_product
#print axioms matching_of_det
#print axioms det_translation_sum
#print axioms orbit_matching
#print axioms doubled_serves
#print axioms projective_serving
#print axioms server_set
#print axioms IsBatch.full_rank
#print axioms optimal_iff
#print axioms counting_bound
#print axioms exists_optimal_matrix
#print axioms fb_over
#print axioms fb_prime_power
#print axioms fb_even
#print axioms Specification.works_iff
#print axioms Specification.least_length
#print axioms Specification.least_generator_length
#print axioms Specification.pg24
#print axioms Specification.pg34
#print axioms Specification.pg28

-- Audit the whole library, including private and generated declarations.
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`BatchCodesEvenQ).isPrefixOf mod then
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "{name} uses the nonstandard axiom {ax}"
        count := count + 1
  if count == 0 then throwError "No declarations were checked"
  logInfo m!"Checked {count} library declarations for nonstandard axioms."
