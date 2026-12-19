import BatchCodesEvenQ.Permanent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Extracting a matching from a determinant

The alternating sum over omitted request labels extracts the squarefree
coefficient, using only integer arithmetic. This is the inclusion-exclusion
formula for a permanent. Applying it on both sides of the determinant
factorization gives a matching in which every label occurs exactly once.
-/

namespace BatchCodesEvenQ
open Equiv Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The contribution of a single choice of a label in every row. -/
private theorem cancel_missing (f : ι → ι) (v : ι → ℤ) :
    (∑ s : Finset ι, (-1 : ℤ) ^ s.card * ∏ i, if f i ∈ s then 0 else v i) =
      if Function.Surjective f then ∏ i, v i else 0 := by
  classical
  let U := univ.filter (fun j => ∀ i, f i ≠ j)
  have he (s : Finset ι) : (∏ i, if f i ∈ s then 0 else v i) =
      if s ⊆ U then ∏ i, v i else 0 := by
    by_cases h : s ⊆ U
    · rw [ite_eq_left h]
      exact prod_ite_of_false (fun i _ hi => (mem_filter.mp (h hi)).2 i rfl) _ _
    · rw [ite_eq_right h]
      obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp h
      simp only [U, mem_filter, mem_univ, true_and, not_forall, not_not] at hj'
      obtain ⟨i, rfl⟩ := hj'
      exact prod_eq_zero (mem_univ i) (ite_eq_left hj)
  have hsub : univ.filter (fun s : Finset ι => s ⊆ U) = U.powerset := by
    ext; simp
  simp_rw [he, mul_ite, mul_zero]
  rw [← sum_filter, hsub, ← sum_mul]
  have hsign : (∑ s ∈ U.powerset, (-1 : ℤ) ^ s.card) = ∏ _i ∈ U, ((-1 : ℤ) + 1) := by
    rw [prod_add_one]; simp only [prod_const]
  rw [hsign]
  split
  · rename_i h
    have hu : U = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨i, hi⟩ := h j
      exact (mem_filter.mp hj).2 i hi
    simp [hu]
  · rename_i h
    unfold Function.Surjective at h
    push Not at h
    obtain ⟨j, hj⟩ := h
    have hjU : j ∈ U := mem_filter.mpr ⟨mem_univ j, hj⟩
    rw [prod_eq_zero hjU (by decide), zero_mul]

/-- Inclusion-exclusion over labels. Here s is the set of omitted labels. -/
theorem labelled_product (A : ι → ι → ℤ) :
    (∑ s : Finset ι, (-1 : ℤ) ^ s.card * ∏ i, ∑ j ∈ sᶜ, A i j) =
      ∑ σ : Perm ι, ∏ i, A i (σ i) := by
  classical
  have rearrange (s : Finset ι) (i : ι) :
      ∑ j ∈ sᶜ, A i j = ∑ j, if j ∈ s then 0 else A i j := by
    rw [show sᶜ = univ.filter (fun j => j ∉ s) by ext; simp, sum_filter]
    simp only [ite_not]
  simp_rw [rearrange, Fintype.prod_sum, mul_sum]
  rw [sum_comm]
  simp_rw [cancel_missing]
  symm
  apply Fintype.sum_of_injective (fun σ : Perm ι => ⇑σ) Equiv.coe_fn_injective
  · intro f hf
    exact ite_eq_right fun hs => hf ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hs), rfl⟩
  · intro σ
    exact (ite_eq_left σ.surjective).symm

/-- If every partial sum of the matrices has the indicated determinant
and the associated permanent is nonzero, assign one distinct row and one
distinct column to every request with a nonzero entry there. -/
theorem matching_of_det (B : ι → Matrix ι ι ℤ) (L : ι → ι → ℤ)
    (hdet : ∀ t : Finset ι, (∑ j ∈ t, B j).det = ∏ i, ∑ j ∈ t, L i j)
    (hper : (∑ σ : Perm ι, ∏ i, L i (σ i)) ≠ 0) :
    ∃ row col : Perm ι, ∀ j, B j (row j) (col j) ≠ 0 := by
  rw [← labelled_product] at hper
  simp_rw [← hdet] at hper
  simp_rw [Matrix.det_apply', Matrix.sum_apply, Finset.mul_sum] at hper
  rw [Finset.sum_comm] at hper
  obtain ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero hper
  let A (i j : ι) := B j (σ i) i
  have hn : (∑ τ : Perm ι, ∏ i, A i (τ i)) ≠ 0 := by
    rw [← labelled_product]
    intro h
    apply hσ
    simp only [Int.cast_id]
    calc
      _ = (Perm.sign σ : ℤ) *
          ∑ s : Finset ι, (-1 : ℤ) ^ s.card * ∏ i, ∑ j ∈ sᶜ, A i j := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ = 0 := by rw [h, mul_zero]
  obtain ⟨τ, _, ht⟩ := exists_ne_zero_of_sum_ne_zero hn
  refine ⟨τ.symm.trans σ, τ.symm, fun j => ?_⟩
  have h := prod_ne_zero_iff.mp ht (τ.symm j) (mem_univ _)
  simpa only [A, Equiv.trans_apply, Equiv.apply_symm_apply] using h

end BatchCodesEvenQ
