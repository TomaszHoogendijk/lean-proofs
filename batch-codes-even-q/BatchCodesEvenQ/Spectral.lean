import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Simultaneous eigenvectors over the integers

We only need a nonzero determinant for the matrix of eigenvectors, not an
inverse over the integers. Joint eigenvalues separating the columns suffice.
-/

namespace BatchCodesEvenQ
open Finset Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]
    (T : R → Matrix ι ι ℤ) (C : Matrix ι ι ℤ) (L : ι → R → ℤ)
    (eig : ∀ r, T r * C = C * diagonal (fun i => L i r))

include eig

/-- Eliminate one possible column at a time from a dependence, preserving
a nonzero coefficient at i if there was one. -/
theorem det_ne_zero_of_separating
    (nonzero : ∀ i, ∃ k, C k i ≠ 0)
    (sep : ∀ i j, i ≠ j → ∃ r, L i r ≠ L j r) : C.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hCv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hv
  funext i
  suffices aux : ∀ s : Finset ι, i ∉ s → ∀ w : ι → ℤ,
      C *ᵥ w = 0 → (∀ j, j ≠ i → j ∉ s → w j = 0) → w i = 0 by
    exact aux (univ.erase i) (notMem_erase i _) v hCv
      (fun j hji h => (h (mem_erase.mpr ⟨hji, mem_univ j⟩)).elim)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ w hw hs
    obtain ⟨k, hk⟩ := nonzero i
    have hc : ∑ j, C k j * w j = 0 := congrFun hw k
    rw [sum_eq_single i (fun j _ hji => by rw [hs j hji (notMem_empty _), mul_zero])
        (by simp)] at hc
    exact (mul_eq_zero.mp hc).resolve_left hk
  | @insert a s _ ih =>
    intro hi w hw hs
    obtain ⟨r, hr⟩ := sep i a (by intro h; exact hi (mem_insert.mpr (.inl h)))
    let z := diagonal (fun j => L j r) *ᵥ w - L a r • w
    have hcz : C *ᵥ z = 0 := by
      unfold z
      rw [mulVec_sub, mulVec_smul, mulVec_mulVec, ← eig r, ← mulVec_mulVec,
        hw, mulVec_zero, smul_zero, sub_zero]
    have hz (j : ι) : z j = (L j r - L a r) * w j := by
      simp only [z, Pi.sub_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, sub_mul]
    have hz0 : z i = 0 := by
      apply ih (fun h => hi (mem_insert_of_mem h)) z hcz
      intro j hji hjs
      rw [hz]
      by_cases h : j = a
      · simp [h]
      · rw [hs j hji (by simp [h, hjs]), mul_zero]
    rw [hz] at hz0
    exact (mul_eq_zero.mp hz0).resolve_left (sub_ne_zero.mpr hr)

/-- Determinant factorization for any list of the operators, including repetitions. -/
theorem det_sum_of_diagonalization (hc : C.det ≠ 0) {J : Type*} (r : J → R)
    (t : Finset J) :
    (∑ j ∈ t, T (r j)).det = ∏ i, ∑ j ∈ t, L i (r j) := by
  have he : (∑ j ∈ t, T (r j)) * C =
      C * diagonal (fun i => ∑ j ∈ t, L i (r j)) := by
    ext x y
    simp_rw [Matrix.sum_mul, Matrix.sum_apply, eig, Matrix.mul_diagonal, Finset.mul_sum]
  have h := congrArg Matrix.det he
  rw [det_mul, det_mul, det_diagonal, mul_comm C.det] at h
  exact mul_right_cancel₀ hc h

end BatchCodesEvenQ
