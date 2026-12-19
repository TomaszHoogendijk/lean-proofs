import ThresholdDistance.Elimination
import ThresholdDistance.Prefix

/-! # From rational pivots to eigenvalues of the actual tridiagonal matrix -/

noncomputable section
namespace ThresholdDistance
open Matrix Finset
variable {m : ℕ}

/-- Next coordinate, extended by zero at the right boundary. -/
def following (x : Vec m) (i : Fin m) : ℝ :=
  if h : i.val + 1 < m then x ⟨i.val + 1, h⟩ else 0

def upperEdge (m : ℕ) (r : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if i.val + 1 = j.val then r else 0

/-- Symmetric tridiagonal with integer diagonal and constant off-diagonal. -/
def tridiagonal (a : Fin m → ℤ) (r : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  diagonal (fun i => (a i : ℝ)) + (upperEdge m r + (upperEdge m r)ᵀ)

theorem tridiagonal_hermitian (a : Fin m → ℤ) (r : ℝ) :
    (tridiagonal a r).IsHermitian := by
  apply Matrix.IsHermitian.add
  · exact isHermitian_diagonal_of_self_adjoint _ (by simp [IsSelfAdjoint])
  · apply Matrix.IsHermitian.ext
    intro i j
    simp [add_comm]

theorem upperEdge_apply (r : ℝ) (x : Vec m) (i : Fin m) :
    (upperEdge m r *ᵥ x) i = r * following x i := by
  simp only [upperEdge, Matrix.mulVec, of_apply, dotProduct, following]
  split
  next h =>
    rw [sum_eq_single_of_mem (⟨i.val+1, h⟩ : Fin m) (mem_univ _) ?_]
    · simp
    · intro j _ hj
      have hne : i.val+1 ≠ j.val := fun he => hj (Fin.ext he.symm)
      simp [hne]
  next h =>
    rw [mul_zero]
    apply sum_eq_zero
    intro j _
    have hne : i.val + 1 ≠ j.val := by omega
    simp [hne]

theorem tridiagonal_qf (a : Fin m → ℤ) (r : ℝ) (x : Vec m) :
    qf (tridiagonal a r) x =
      ∑ i, ((a i : ℝ) * x i^2 + 2*r*x i*following x i) := by
  have ht : x ⬝ᵥ (upperEdge m r)ᵀ *ᵥ x = x ⬝ᵥ upperEdge m r *ᵥ x := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  unfold qf tridiagonal
  rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, ht]
  simp only [dotProduct, ← sum_add_distrib, mulVec_diagonal, upperEdge_apply]
  apply sum_congr rfl
  intro i _
  ring

namespace Path

def restrict (m : ℕ) : Seq →ₗ[ℝ] Vec m := LinearMap.funLeft ℝ ℝ Fin.val

private theorem front_ofFn (a : Fin (m+1) → ℤ) (x : Seq) :
    front (List.ofFn fun i : Fin m => a i.succ) (tail x) =
      following (restrict (m+1) x) 0 := by
  cases m with
  | zero => simp [List.ofFn_zero, front, following]
  | succ m => simp [List.ofFn_succ, front, following, restrict, tail]

private theorem following_succ (x : Seq) (i : Fin m) :
    following (restrict m (tail x)) i = following (restrict (m+1) x) i.succ := by
  by_cases h : i.val+1 < m
  · have h' : i.succ.val + 1 < m+1 := Nat.succ_lt_succ h
    rw [following, following, dite_eq_left h, dite_eq_left h']
    rfl
  · have h' : ¬ i.succ.val + 1 < m+1 := mt Nat.succ_lt_succ_iff.mp h
    rw [following, following, dite_eq_right h, dite_eq_right h']

theorem form_ofFn (a : Fin m → ℤ) (r : ℝ) (x : Seq) :
    form r (List.ofFn a) x = qf (tridiagonal a r) (restrict m x) := by
  rw [tridiagonal_qf]
  induction m generalizing x with
  | zero => simp [form]
  | succ m ih =>
    rw [List.ofFn_succ, form, Fin.sum_univ_succ, ih, front_ofFn]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [following_succ]
    rfl

end Path

/-- Exact inertia identity for all lengths, with no restriction on the pivots. -/
theorem tridiagonal_count (a : Fin m → ℤ) {r : ℝ} (hr : r^2 = 2) :
    iPlus (tridiagonal a r) (tridiagonal_hermitian a r) =
      Pivots.count (some 0) (List.ofFn a) := by
  apply (spectral_index _ _).unique
  apply (Path.index hr (List.ofFn a)).transfer (Prefix.readVec (Equiv.refl _))
    (Path.restrict m) _ (Path.form_ofFn a r)
  intro x
  rw [Path.form_ofFn]
  congr 1
  ext i
  simp [Path.restrict]

theorem pivot_bound_fin (a : Fin m → ℤ) (hm : 2 ≤ m)
    (ha : ∀ i, -1 ≤ a i) (hi : ∀ i, 0 < i.val → i.val + 1 < m → 1 ≤ a i) :
    6 * (Pivots.count (some 0) (List.ofFn a) : ℤ) ≤ ∑ i, a i + 3 * (m : ℤ) + 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hlen : ((List.ofFn a).length : ℤ) = ((k + 2 : ℕ) : ℤ) := by rw [List.length_ofFn]
  rw [← List.sum_ofFn, ← hlen, List.ofFn_succ]
  rw [List.ofFn_succ', List.concat_eq_append]
  apply Pivots.bound _ _ _ (ha _) (ha _)
  intro b hb
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
  exact hi _ (Nat.succ_pos _) (by simp)

/-- The eigenvalue bound for the paper's tridiagonal, before converting
the diagonal sum to the vertex count. -/
theorem tridiagonal_bound (a : Fin m → ℤ) (hm : 2 ≤ m) (ha : ∀ i, -1 ≤ a i)
    (hi : ∀ i, 0 < i.val → i.val + 1 < m → 1 ≤ a i) {r : ℝ} (hr : r^2 = 2) :
    6 * (iPlus (tridiagonal a r) (tridiagonal_hermitian a r) : ℤ) ≤
      ∑ i, a i + 3 * (m : ℤ) + 2 := by
  rw [tridiagonal_count a hr]
  exact pivot_bound_fin a hm ha hi

end ThresholdDistance
