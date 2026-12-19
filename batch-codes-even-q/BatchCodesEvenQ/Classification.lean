import BatchCodesEvenQ.Serving
import BatchCodesEvenQ.LowerBound
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Server sets and the equality case

This file spells out the vector-set version and characterizes every
optimal matrix. It also checks the generator-matrix rank convention.
-/

namespace BatchCodesEvenQ
open Finset
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] {s n t : ℕ}

/-- A matrix that serves all lists of a positive length automatically
has full row rank, as required of a generator matrix. -/
theorem IsBatch.full_rank {M : Matrix (Fin s) (Fin n) K} (h : IsBatch M t)
    (ht : 0 < t) : M.rank = s := by
  have hspan : Submodule.span K (Set.range M.col) = ⊤ := by
    apply top_unique
    intro v _
    by_cases hv : v = 0
    · rw [hv]
      exact Submodule.zero_mem _
    obtain ⟨A, _, ha⟩ := h (fun _ => v) (fun _ => hv)
    exact Submodule.span_mono (Set.image_subset_range M.col (A ⟨0, ht⟩ : Set (Fin n)))
      (ha ⟨0, ht⟩)
  rw [Matrix.rank_eq_finrank_span_cols, hspan]
  simp

variable [Fintype K]

/-- It suffices that the allowed set U contain at least two column
indices on every point. Extra columns can be left unused. -/
theorem serve_within {B : Type*} (hq : 2 < Fintype.card K) (hs : 0 < s)
    (C : B → Vec K s) (U : Finset B)
    (hU : ∀ p : Point K s, 2 ≤ (U.filter (fun j => orbit (C j) = some p)).card)
    (r : Fin (N (Fintype.card K) s + 1) → Vec K s) (hr : ∀ i, r i ≠ 0) :
    ∃ R : Fin (N (Fintype.card K) s + 1) → Finset B,
      Pairwise (fun i j => Disjoint (R i) (R j)) ∧
      ∀ i, R i ⊆ U ∧ LocalRecovery C (r i) (R i) := by
  have htwo (p : Point K s) :
      ∃ x y : B, (x ∈ U ∧ orbit (C x) = some p) ∧
        (y ∈ U ∧ orbit (C y) = some p) ∧ x ≠ y := by
    simpa only [mem_filter] using one_lt_card_iff.mp (hU p)
  choose x y hxy using htwo
  let f : Server K s → B := Sum.elim x y
  have hc : Doubled (C ∘ f) := fun p => ⟨(hxy p).1.2, (hxy p).2.1.2⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have ho : orbit ((C ∘ f) a) = orbit ((C ∘ f) b) := congrArg (orbit ∘ C) hab
    cases a <;> cases b <;> simp only [fun p => (hc p).1, fun p => (hc p).2,
      Option.some.injEq] at ho <;> subst_vars
    · rfl
    · exact ((hxy _).2.2 hab).elim
    · exact ((hxy _).2.2 hab.symm).elim
    · rfl
  have hmem : ∀ a, f a ∈ U := by
    rintro (p | p)
    · exact (hxy p).1.1
    · exact (hxy p).2.1.1
  let d : Server K s ↪ B := ⟨f, hinj⟩
  obtain ⟨A, hd, ha⟩ := doubled_serves hq hs hc (Fintype.card_fin _) r hr
  refine ⟨fun i => (A i).map d, fun i j hij => (disjoint_map d).mpr (hd hij),
    fun i => ⟨?_, (ha i).map d (fun _ => rfl)⟩⟩
  intro b hb
  obtain ⟨a, _, rfl⟩ := mem_map.mp hb
  exact hmem a

/-- Literal sets of vectors, as in Definition 2.1 and Theorem 2.3.
The filter counts only nonzero vectors on the specified point. -/
theorem server_set (hq : 2 < Fintype.card K) (hs : 0 < s)
    (S : Finset (Vec K s)) (hS : ∀ p : Point K s, (S.filter
      (fun v => v ≠ 0 ∧ v ∈ p.submodule)).card = 2)
    (r : Fin (N (Fintype.card K) s + 1) → Vec K s) (hr : ∀ i, r i ≠ 0) :
    ∃ R : Fin (N (Fintype.card K) s + 1) → Finset (Vec K s),
      Pairwise (fun i j => Disjoint (R i) (R j)) ∧
      ∀ i, R i ⊆ S ∧ LocalRecovery id (r i) (R i) := by
  apply serve_within hq hs id S _ r hr
  intro p
  apply le_trans (hS p).ge
  apply card_le_card
  intro v hv
  obtain ⟨hvS, hv0, hp⟩ := mem_filter.mp hv
  rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hp
  obtain ⟨a, ha⟩ := hp
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, zero_smul] at ha
    exact hv0 ha.symm
  exact mem_filter.mpr ⟨hvS, by rw [id, ← ha, orbit_smul ha0, orbit_rep]⟩

/-- Equality case of the counting bound at t = N+1. Repetitions of a
column are counted with their multiplicity. -/
theorem optimal_iff (hq : 2 < Fintype.card K) (hs : 0 < s)
    (M : Matrix (Fin s) (Fin (2 * N (Fintype.card K) s)) K) :
    IsBatch M (N (Fintype.card K) s + 1) ↔
      ∀ p : Point K s, (onPoint M.col p).card = 2 := by
  constructor
  · intro hm
    have hmin (p : Point K s) : 2 ≤ (onPoint M.col p).card := by
      have hb := constant_list_bound M.col p (hm (fun _ => p.rep) (fun _ => p.rep_nonzero))
      rw [Fintype.card_fin] at hb
      omega
    intro p
    by_contra ht
    have hlt : ∑ _p : Point K s, 2 < ∑ p, (onPoint M.col p).card :=
      sum_lt_sum (fun p _ => hmin p) ⟨p, mem_univ p, lt_of_le_of_ne (hmin p) (Ne.symm ht)⟩
    have hle := sum_onPoint_le M.col
    rw [sum_const, card_univ, point_count, smul_eq_mul, mul_comm] at hlt
    rw [Fintype.card_fin] at hle
    exact (not_lt_of_ge hle) hlt
  · intro h r hr
    obtain ⟨A, hd, ha⟩ := serve_within hq hs M.col univ (fun p => (h p).ge) r hr
    exact ⟨A, hd, fun i => (ha i).2.recovers⟩

end
end BatchCodesEvenQ
