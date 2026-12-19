import ThresholdDistance.Signature

/-!
# Consecutive differences and the distance form

Write P for the map taking cumulative sums over cells, and Δ for the
forward difference with right endpoint zero. The suffix sum map inverts
Δ. The cell signs are σ = Δc, where c alternates between 2 and 1.
-/

noncomputable section
namespace ThresholdDistance

open Finset Matrix

namespace Reduction
variable {m : ℕ} {V : Type*} [Fintype V]

def diff (m : ℕ) : Vec m →ₗ[ℝ] Vec m where
  toFun x i := x i - following x i
  map_add' x y := by
    ext i
    by_cases h : i.val + 1 < m <;> simp [following, h]
    ring
  map_smul' c x := by
    ext i
    by_cases h : i.val + 1 < m <;> simp [following, h]
    ring

def suffixSum (m : ℕ) : Vec m →ₗ[ℝ] Vec m where
  toFun y i := ∑ j, if i ≤ j then y j else 0
  map_add' y z := by
    ext i
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    split <;> simp
  map_smul' c y := by
    ext i
    simp [mul_sum, mul_ite]

def cumulative (cell : V → Fin m) : (V → ℝ) →ₗ[ℝ] Vec m where
  toFun x i := ∑ v, if cell v ≤ i then x v else 0
  map_add' y z := by
    ext i
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    split <;> simp
  map_smul' c y := by
    ext i
    simp [mul_sum, mul_ite]

theorem diff_apply (z : Vec m) (i : Fin m) :
    diff m z i = z i - following z i := rfl

theorem suffix_apply (z : Vec m) (i : Fin m) :
    suffixSum m z i = ∑ j, if i ≤ j then z j else 0 := rfl

theorem cumulative_apply (cell : V → Fin m) (x : V → ℝ) (i : Fin m) :
    cumulative cell x i = ∑ v, if cell v ≤ i then x v else 0 := rfl

@[simp] theorem diff_suffix (z : Vec m) : diff m (suffixSum m z) = z := by
  ext i
  have hn : following (suffixSum m z) i = ∑ j, if i < j then z j else 0 := by
    unfold following
    split
    next hi =>
      rw [suffix_apply]
      apply sum_congr rfl
      intro j _
      rfl
    next hi =>
      symm
      exact sum_eq_zero fun j _ => ite_eq_right (by omega)
  rw [diff_apply, hn, suffix_apply, ← sum_sub_distrib]
  rw [sum_eq_single_of_mem i (mem_univ _) ?_]
  · simp
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · simp [h.not_ge, h.not_gt]
    · simp [h, h.le]

@[simp] theorem suffix_diff (z : Vec m) : suffixSum m (diff m z) = z := by
  have hinj : Function.Injective (diff m) := LinearMap.injective_iff_surjective.mpr
    (fun y => ⟨suffixSum m y, diff_suffix y⟩)
  exact hinj (diff_suffix _)

theorem exchange (cell : V → Fin m) (x : V → ℝ) (y : Vec m) :
    ∑ i, cumulative cell x i * y i = ∑ v, x v * suffixSum m y (cell v) := by
  simp only [cumulative_apply, suffix_apply, sum_mul, mul_sum, ite_mul, mul_ite, zero_mul,
    mul_zero]
  rw [sum_comm]

/-- Entrywise version of the factorization of the matrix
with entries c(max(cell u, cell v)), including the diagonal. -/
theorem kernel (cell : V → Fin m) (x : V → ℝ) (w : Vec m) (i : Fin m) :
    suffixSum m (diff m w * cumulative cell x) i = ∑ v, w (max i (cell v)) * x v := by
  have he (y : Vec m) : suffixSum m (y * cumulative cell x) i =
      ∑ v, suffixSum m y (max i (cell v)) * x v := by
    simp only [suffix_apply, Pi.mul_apply, cumulative_apply, mul_sum, sum_mul, max_le_iff]
    conv_lhs =>
      arg 2
      ext j
      rw [← sum_const_zero (s := (univ : Finset V)), ← sum_ite_irrel]
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro j _
    by_cases hi : i ≤ j <;> by_cases hv : cell v ≤ j <;> simp [hi, hv]
  rw [he, suffix_diff]

/-- Moving a weighted square one index to the right. -/
def previous (w : Vec m) (i : Fin m) : ℝ :=
  if h : 0 < i.val then w ⟨i.val-1, by omega⟩ else 0

theorem sum_following (w z : Vec m) :
    ∑ i, w i * following z i ^ 2 = ∑ i, previous w i * z i ^ 2 := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun i => previous w i * z i ^ 2)]
    have hl : following z (Fin.last m) = 0 := by simp [following]
    have h0 : previous w 0 = 0 := by simp [previous]
    rw [hl, h0, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero, zero_add]
    apply sum_congr rfl
    intro i _
    have hf : following z i.castSucc = z i.succ := by
      exact dite_eq_left (Nat.succ_lt_succ i.isLt)
    have hp : previous w i.succ = w i.castSucc := by
      exact dite_eq_left (Nat.succ_pos i.val)
    rw [hf, hp]

end Reduction

namespace Signature
open Reduction
variable (s : Signature)

/-- Signs of the cumulative sum squares. -/
def signs : Vec (2*s.h) := diff _ cellWeight

theorem signs_eq (i : s.Cell) :
    s.signs i = if i.val % 2 = 1 ∧ i.val + 1 < 2*s.h then -1 else 1 := by
  rw [signs, diff_apply]
  unfold following
  split
  next h =>
    by_cases ho : i.val % 2 = 1
    · have hn : (i.val+1) % 2 ≠ 1 := by omega
      norm_num [cellWeight, h, ho, hn]
    · have hn : (i.val+1) % 2 = 1 := by omega
      norm_num [cellWeight, ho, hn]
  next h =>
    have ho : i.val % 2 = 1 := by omega
    norm_num [cellWeight, ho, h]

theorem signs_sq (i : s.Cell) : s.signs i ^ 2 = 1 := by
  rw [signs_eq]
  split <;> norm_num

theorem signs_positive (i : s.Cell) :
    0 < (-s.signs) i ↔ i.val % 2 = 1 ∧ i.val + 1 < 2*s.h := by
  rw [Pi.neg_apply, signs_eq]
  by_cases h : i.val % 2 = 1 ∧ i.val + 1 < 2*s.h
  · rw [ite_eq_left h]
    exact iff_of_true (by norm_num) h
  · rw [ite_eq_right h]
    exact iff_of_false (by norm_num) h

theorem minus_signs_index : HasIndex (diagForm (-s.signs)) (s.h - 1) := by
  let e : Fin (s.h - 1) ≃ {i : s.Cell // 0 < (-s.signs) i} :=
    { toFun := fun j => ⟨⟨2*j.val + 1, by omega⟩, (s.signs_positive _).mpr (by
        change (2*j.val+1)%2 = 1 ∧ 2*j.val+1+1 < 2*s.h
        omega)⟩
      invFun := fun i => ⟨i.val.val/2, by have := (s.signs_positive _).mp i.property; omega⟩
      left_inv := by
        intro j
        apply Fin.ext
        change (2*j.val+1)/2 = j.val
        omega
      right_inv := by
        intro i
        have := (s.signs_positive _).mp i.property
        apply Subtype.ext
        apply Fin.ext
        change 2*(i.val.val/2)+1 = i.val.val
        omega }
  have he := Fintype.card_congr e
  rw [Fintype.card_fin] at he
  rw [he]
  exact diag_index _

variable {V : Type*} [Fintype V] [DecidableEq V] {s}
    {G : SimpleGraph V} {cell : V → s.Cell}

theorem Realizes.mul_distance (h : s.Realizes G cell) (x : V → ℝ) (u : V) :
    (distanceMatrix G *ᵥ x) u =
      suffixSum _ (s.signs * cumulative cell x) (cell u) - cellWeight (cell u) * x u := by
  rw [signs, kernel]
  have hz : (∑ v, if u = v then cellWeight (cell u) * x v else 0) = cellWeight (cell u) * x u :=
    Fintype.sum_ite_eq _ _
  rw [← hz, ← sum_sub_distrib]
  simp only [Matrix.mulVec, dotProduct]
  apply sum_congr rfl
  intro v _
  rw [h.distance]
  by_cases hu : u = v
  · subst v; simp
  · simp [hu]

/-- Distance form as a signed sum of cumulative squares minus a positive diagonal. -/
theorem Realizes.distance_qf (h : s.Realizes G cell) (x : V → ℝ) :
    qf (distanceMatrix G) x = diagForm s.signs (cumulative cell x) -
      diagForm (cellWeight ∘ cell) x := by
  have ha : diagForm s.signs (cumulative cell x) =
      ∑ i, cumulative cell x i * (s.signs * cumulative cell x) i := by
    unfold diagForm
    apply sum_congr rfl
    intro i _
    rw [Pi.mul_apply]
    ring
  rw [ha, exchange]
  unfold qf dotProduct diagForm
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  rw [h.mul_distance]
  simp only [Function.comp_apply]
  ring

end Signature
end ThresholdDistance
