import ThresholdDistance.Differences
import Mathlib.Tactic.LinearCombination

/-! # The unscaled dual form and its diagonal change of coordinates -/

noncomputable section
namespace ThresholdDistance
open Finset Reduction

namespace Signature
variable (s : Signature)

/-- The form of Γ⁻¹ − EᵀΣE at zero, before scaling. -/
def dualForm (z : Vec (2*s.h)) : ℝ :=
  (∑ i, (s.size i : ℝ) / cellWeight i * z i ^ 2) - diagForm s.signs (diff _ z)

theorem signs_form (z : Vec (2*s.h)) :
    diagForm s.signs (diff _ z) =
      ∑ i, ((s.signs i + previous s.signs i) * z i ^ 2 -
        2*s.signs i*z i*following z i) := by
  have he (i : s.Cell) : s.signs i * diff _ z i ^ 2 =
      s.signs i * z i ^ 2 + s.signs i * following z i ^ 2 -
        2*s.signs i*z i*following z i := by
    rw [diff_apply]
    ring
  simp only [diagForm, he, add_mul, sum_add_distrib, sum_sub_distrib, sum_following]

/-- Neighboring signs cancel except at the two ends. -/
theorem entry_real (i : s.Cell) :
    (s.entry i : ℝ) = (s.size i : ℝ) -
      (s.signs i + previous s.signs i) * cellWeight i := by
  have hh := s.levels
  by_cases hf : i = s.first
  · have h0 : i.val = 0 := by rw [hf]; rfl
    have hl : i ≠ s.last := hf ▸ s.first_ne_last
    have hn : 1 < 2*s.h := by omega
    rw [entry, ite_eq_left hf, ite_eq_right hl]
    simp [signs_eq, previous, cellWeight, h0, hn]
  have hp : 0 < i.val := by
    by_contra! h
    exact hf (Fin.ext (Nat.eq_zero_of_le_zero h))
  have he : (i.val-1)+1 < 2*s.h := by omega
  have hprev : previous s.signs i = if (i.val-1)%2 = 1 then -1 else 1 := by
    rw [previous, dite_eq_left hp, signs_eq]
    simp [he]
  rw [hprev, signs_eq]
  by_cases hl : i = s.last
  · have ho : i.val%2 = 1 := hl.symm ▸ s.last_odd
    have hn : ¬ i.val + 1 < 2*s.h := by
      rw [hl]
      change ¬ 2*s.h-1+1 < 2*s.h
      omega
    have hp' : (i.val-1)%2 ≠ 1 := by omega
    rw [entry, ite_eq_right hf, ite_eq_left hl]
    simp [hn, ho, hp', cellWeight]
    ring
  have hn : i.val + 1 < 2*s.h := by
    by_contra! h
    apply hl
    apply Fin.ext
    change i.val = 2*s.h-1
    omega
  by_cases ho : i.val%2 = 1
  · have hp' : (i.val-1)%2 ≠ 1 := by omega
    simp [entry, hf, hl, hn, ho, hp']
  · have hp' : (i.val-1)%2 = 1 := by omega
    simp [entry, hf, hl, ho, hp']

/-- Successive multipliers have the prescribed relative sign. -/
def phase : ℕ → ℝ
  | 0 => 1
  | k+1 => if k%2 = 1 then -phase k else phase k

theorem phase_sq (k : ℕ) : phase k ^ 2 = 1 := by
  induction k with
  | zero => simp [phase]
  | succ k ih => rw [phase]; split <;> simp [ih]

def scale (i : s.Cell) : ℝ :=
  phase i.val * if i.val%2 = 1 then 1 else Real.sqrt 2

theorem scale_sq (i : s.Cell) : s.scale i ^ 2 = cellWeight i := by
  rw [scale, mul_pow, phase_sq, one_mul, cellWeight]
  split <;> norm_num

theorem scale_ne (i : s.Cell) : s.scale i ≠ 0 := by
  intro hi
  have h := s.scale_sq i
  rw [hi, zero_pow (by decide : 2 ≠ 0)] at h
  exact (cellWeight_pos i).ne h

theorem scale_edge (i : s.Cell) (hi : i.val+1 < 2*s.h) :
    s.signs i * s.scale i * s.scale ⟨i.val+1, hi⟩ = Real.sqrt 2 := by
  have he : phase i.val * phase i.val = 1 := by rw [← sq, phase_sq]
  by_cases ho : i.val%2 = 1
  · have hn : (i.val+1)%2 ≠ 1 := by omega
    simp only [signs_eq, hi, ho, and_self, ite_true, scale, phase, hn, ite_false]
    linear_combination Real.sqrt 2 * he
  · have hn : (i.val+1)%2 = 1 := by omega
    simp only [signs_eq, ho, false_and, ite_false, scale, phase, hn, ite_true]
    linear_combination Real.sqrt 2 * he

theorem scale_cross (x : Vec (2*s.h)) (i : s.Cell) :
    s.signs i * (s.scale * x) i * following (s.scale * x) i =
      Real.sqrt 2 * x i * following x i := by
  unfold following
  split
  next hi =>
    rw [← s.scale_edge i hi, Pi.mul_apply, Pi.mul_apply]
    ring
  next => simp

theorem dual_scaled (x : Vec (2*s.h)) :
    s.dualForm (s.scale * x) = qf s.S₀ x := by
  rw [dualForm, signs_form, ← sum_sub_distrib, S₀, tridiagonal_qf]
  apply sum_congr rfl
  intro i _
  rw [show 2*s.signs i*(s.scale*x) i*following (s.scale*x) i =
      2*(s.signs i*(s.scale*x) i*following (s.scale*x) i) by ring,
    scale_cross, entry_real, Pi.mul_apply, mul_pow, scale_sq]
  have hw := (cellWeight_pos i).ne'
  field_simp
  ring

theorem dual_index : HasIndex s.dualForm s.dualIndex := by
  apply (spectral_index _ s.hermitian).transfer
    (LinearMap.mulLeft ℝ s.scale⁻¹) (LinearMap.mulLeft ℝ s.scale)
  · intro x
    rw [LinearMap.mulLeft_apply, ← dual_scaled]
    have he : s.scale * (s.scale⁻¹ * x) = x := by
      ext i
      exact mul_inv_cancel_left₀ (s.scale_ne i) _
    rw [he]
  · intro x
    exact (s.dual_scaled x).symm

end Signature
end ThresholdDistance
