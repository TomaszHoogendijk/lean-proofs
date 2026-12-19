import BatchCodesEvenQ.Geometry
import BatchCodesEvenQ.Spectral
import BatchCodesEvenQ.Polarization

/-!
# An integral diagonalization of the orbit matrices

Use the negatives of the translation-count matrices of §3.1 of
arXiv:2611.34382. This makes all eigenvalues congruent to 1 modulo q.
Summing the function x ↦ 1 - q [x = 0] over an affine line computes the
eigenvalues directly, including the trivial one.
-/

namespace BatchCodesEvenQ
open scoped Classical
open Finset Matrix Equiv
noncomputable section

variable {K : Type*} [Field K] [Fintype K] {s : ℕ}

/-- An integral function with sum zero on K. -/
def weight (b : K) : ℤ := 1 - if b = 0 then (Fintype.card K : ℤ) else 0

private theorem sum_weight : (∑ b : K, weight b) = 0 := by
  simp [weight, sum_sub_distrib]

/-- Sum over all the nonzero scalars. If d is nonzero, a ↦ b+a*d
permutes K. If d vanishes, the summand is constant. -/
theorem sum_weight_translate (b d : K) :
    -(∑ a ∈ univ.erase (0 : K), weight (b + a * d)) = weight b * weight d := by
  have hadd := sum_erase_add univ (fun a : K => weight (b + a * d)) (mem_univ 0)
  rw [zero_mul, add_zero] at hadd
  by_cases hd : d = 0
  · subst d
    simp only [mul_zero, add_zero, sum_const, card_univ, nsmul_eq_mul] at hadd ⊢
    rw [show weight (0 : K) = 1 - (Fintype.card K : ℤ) by simp [weight]]
    linarith
  · have hs : (∑ a : K, weight (b + a * d)) = 0 := by
      exact (Equiv.sum_comp ((Equiv.mulRight₀ d hd).trans (Equiv.addLeft b)) weight).trans
        sum_weight
    rw [hs] at hadd
    rw [show weight d = 1 by simp [weight, hd], mul_one]
    omega

/-- Minus the number of nonzero translations of row i by multiples of r
landing in orbit j. -/
def translation (r : Vec K s) : Matrix (Index K s) (Index K s) ℤ :=
  Matrix.of fun i j =>
    -(∑ a ∈ univ.erase (0 : K), if orbit (vec i + a • r) = j then (1 : ℤ) else 0)

def spectrum (j : Index K s) (r : Vec K s) : ℤ := weight (vec j ⬝ᵥ r)

def characters (K : Type*) [Field K] [Fintype K] (s : ℕ) :
    Matrix (Index K s) (Index K s) ℤ :=
  Matrix.of fun i j => spectrum j (vec i)

private theorem spectrum_orbit (j : Index K s) (x : Vec K s) :
    spectrum j (vec (orbit x)) = spectrum j x := by
  obtain ⟨a, ha, h⟩ := vec_orbit x
  simp [spectrum, h, dotProduct_smul, weight, mul_eq_zero, ha]

/-- Matrix form of the simultaneous eigenvector identity. -/
theorem translation_eigen (r : Vec K s) :
    translation r * characters K s =
      characters K s * diagonal (fun j => spectrum j r) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simp only [translation, characters, Matrix.of_apply, neg_mul, Finset.sum_mul,
    ite_mul, one_mul, zero_mul, sum_neg_distrib]
  rw [Finset.sum_comm]
  simp_rw [Fintype.sum_ite_eq, spectrum_orbit]
  simp only [spectrum, dotProduct_add, dotProduct_smul, smul_eq_mul]
  exact sum_weight_translate _ _

theorem characters_det_ne (K : Type*) [Field K] [Fintype K] (s : ℕ) :
    (characters K s).det ≠ 0 := by
  have hK : 1 < Fintype.card K := Fintype.one_lt_card
  apply det_ne_zero_of_separating translation _ spectrum translation_eigen
  · intro j
    refine ⟨none, ?_⟩
    simp only [characters, Matrix.of_apply, spectrum, vec_none, dotProduct_zero,
      weight, ite_true]
    omega
  · intro i j hij
    by_contra! he
    apply hij
    suffices orbit (vec i) = orbit (vec j) by simpa using this
    apply orbit_eq_of_orthogonal
    intro r
    specialize he r
    simp only [spectrum, weight] at he
    split_ifs at he <;> first | tauto | omega

/-- The factorization on every subset of labelled requests. -/
theorem det_translation_sum {J : Type*} (r : J → Vec K s) (t : Finset J) :
    (∑ j ∈ t, translation (r j)).det = ∏ i : Index K s, ∑ j ∈ t, spectrum i (r j) :=
  det_sum_of_diagonalization translation _ spectrum translation_eigen (characters_det_ne K s) r t

/-- Each request receives its own row and column. The zero row and column
act as the two potential singletons. -/
theorem orbit_matching {p e : ℕ} [Fact p.Prime] (hq : Fintype.card K = p ^ e)
    (hsize : 2 < p ^ e) (hs : 0 < s) (r : Index K s → Vec K s) :
    ∃ row col : Perm (Index K s), ∀ j, ∃ a : K, a ≠ 0 ∧
      orbit (vec (row j) + a • r j) = col j := by
  have hbound : FactorialBound p e (Fintype.card (Index K s)) := by
    rw [index_count, hq]
    exact factorialBound_list hsize s hs
  have hper : (∑ σ : Perm (Index K s), ∏ i, spectrum i (r (σ i))) ≠ 0 := by
    let A (i j : Index K s) : ℤ := if vec i ⬝ᵥ r j = 0 then -1 else 0
    have hform (i j : Index K s) :
        spectrum i (r j) = ((p ^ e : ℕ) : ℤ) * A i j + 1 := by
      unfold spectrum weight A
      rw [hq]
      split <;> ring
    simp_rw [hform]
    exact permanent_ne_zero hbound A
  obtain ⟨row, col, h⟩ := matching_of_det (fun j => translation (r j))
    (fun i j => spectrum i (r j)) (det_translation_sum r) hper
  refine ⟨row, col, fun j => ?_⟩
  specialize h j
  simp only [translation, Matrix.of_apply, neg_ne_zero] at h
  obtain ⟨a, ha, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨a, (mem_erase.mp ha).1, by simpa using hne⟩

end
end BatchCodesEvenQ
