import Mathlib

/-!
# Random linear maps over a prime field: collision probability

For `v ≠ 0` in `𝔽_p^N`, exactly a `p^{-r}` fraction of the `r × N` matrices `Φ` have `Φ v = 0`.
-/

open Finset

namespace AK

variable {p : ℕ} [Fact p.Prime] {r N : ℕ}

lemma card_mulVec_zero (v : Fin N → ZMod p) (hv : v ≠ 0) :
    ((Finset.univ.filter (fun Φ : Matrix (Fin r) (Fin N) (ZMod p) => Φ.mulVec v = 0)).card : ℝ) *
      (p : ℝ) ^ r = (Fintype.card (Matrix (Fin r) (Fin N) (ZMod p)) : ℝ) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra h; push_neg at h; exact hv (funext h)
  -- translate the zero fibre onto every fibre
  set E : (Fin r → ZMod p) → Matrix (Fin r) (Fin N) (ZMod p) :=
    fun y i l => if l = k then y i / v k else 0 with hE
  have hEv : ∀ y, (E y).mulVec v = y := by
    intro y; funext i
    simp only [Matrix.mulVec, dotProduct, hE]
    rw [Finset.sum_eq_single k]
    · simp [div_mul_cancel₀ _ hk]
    · intro l _ hl; simp [hl]
    · simp
  have fib : ∀ y, (Finset.univ.filter (fun Φ : Matrix (Fin r) (Fin N) (ZMod p) =>
      Φ.mulVec v = y)).card =
      (Finset.univ.filter (fun Φ : Matrix (Fin r) (Fin N) (ZMod p) => Φ.mulVec v = 0)).card := by
    intro y
    refine Finset.card_bij (fun Φ _ => Φ - E y) ?_ ?_ ?_
    · intro Φ hΦ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hΦ ⊢
      rw [Matrix.sub_mulVec, hΦ, hEv, sub_self]
    · intro Φ _ Ψ _ h; exact sub_left_injective h
    · intro Ψ hΨ
      refine ⟨Ψ + E y, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hΨ ⊢
      rw [Matrix.add_mulVec, hΨ, hEv, zero_add]
  have total : Fintype.card (Matrix (Fin r) (Fin N) (ZMod p)) =
      ∑ y : Fin r → ZMod p, (Finset.univ.filter (fun Φ : Matrix (Fin r) (Fin N) (ZMod p) =>
        Φ.mulVec v = y)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [total]
  simp_rw [fib]
  rw [Finset.sum_const, Finset.card_univ]
  simp [Fintype.card_fun, ZMod.card, mul_comm]

/-- The average over all matrices of the indicator of `Φ v = Φ v'`. -/
lemma avg_collide (v v' : Fin N → ZMod p) :
    (∑ Φ : Matrix (Fin r) (Fin N) (ZMod p), if Φ.mulVec v = Φ.mulVec v' then (1 : ℝ) else 0) =
      (Fintype.card (Matrix (Fin r) (Fin N) (ZMod p)) : ℝ) *
        (if v = v' then 1 else ((p : ℝ) ^ r)⁻¹) := by
  classical
  by_cases h : v = v'
  · subst h; simp
  · have hv : v - v' ≠ 0 := sub_ne_zero.2 h
    have e : ∀ Φ : Matrix (Fin r) (Fin N) (ZMod p),
        (Φ.mulVec v = Φ.mulVec v') ↔ Φ.mulVec (v - v') = 0 := by
      intro Φ; rw [Matrix.mulVec_sub, sub_eq_zero]
    simp_rw [e]
    rw [Finset.sum_boole, if_neg h]
    have := card_mulVec_zero (r := r) (v - v') hv
    have hp : (0 : ℝ) < (p : ℝ) ^ r := by
      have := (Fact.out : p.Prime).pos; positivity
    rw [← this]
    field_simp

end AK
