import ArithmeticKakeya.Defs2

/-!
# The shifted selected point (Part I §7, (F) and (G))

Abstract setting: a condition `V₀`, a direction `X`, a point `C` that is a function of `X`
and `V₀`, and a noise `N` with `H(N | V₀) = u`.  We write `Q_r = N + C + rX`, `T_r = I(X; Q_r)`.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

section shift
variable {β ω : Type*} [DecidableEq ω] (ν : FinDist β) (V0 : β → ω) (X N C : β → ℝ)

def Qr (r : ℝ) : β → ℝ := fun y => N y + C y + r * X y
def Tr (r : ℝ) : ℝ := ν.Ic X (Qr X N C r) V0

variable {ψ : ℝ × ω → ℝ} (hgr : ∀ y ∈ ν.s, C y = ψ (X y, V0 y)) {u : ℝ}
  (hN : ν.Hc N V0 = u)
include hgr hN

/-- `H(Q_r) = u - q + T_r`. -/
lemma shift_H (r : ℝ) : ν.Hc (Qr X N C r) V0 = u - ν.Ic X N V0 + Tr ν V0 X N C r := by
  have e1 := ν.Ic_eq (Qr X N C r) X V0
  have e2 : ν.Hc (Qr X N C r) (fun y => (V0 y, X y)) = ν.Hc N (fun y => (V0 y, X y)) :=
    ν.Hc_congr_of_det _ (fun p => p.1 + ψ (p.2.2, p.2.1) + r * p.2.2)
      (fun p => p.1 - ψ (p.2.2, p.2.1) - r * p.2.2)
      (fun y hy => by simp only [Qr, hgr y hy]) (fun y hy => by simp only [Qr, hgr y hy]; ring)
  have e3 := ν.Ic_eq N X V0
  have e4 := ν.Ic_comm (Qr X N C r) X V0
  have e5 := ν.Ic_comm N X V0
  unfold Tr
  linarith

variable {K : ℕ} {S m : ℝ}
  (hCb : ∀ al ∈ Qset (2 * K ^ 2), al ≠ 0 →
    ν.Hc (fun y => N y + (al : ℝ) * C y) V0 ≤ u + S - m - 6 * ν.Ic X N V0)
include hCb

/-- (F): `T* ≤ S - m - 5q`. -/
lemma shift_F (hK : 1 ≤ K) : Tr ν V0 X N C 0 ≤ S - m - 5 * ν.Ic X N V0 := by
  have h1 := hCb 1 (mem_Qset.2 (by simp [ht]; nlinarith)) one_ne_zero
  have e : ν.Hc (fun y => N y + ((1 : ℚ) : ℝ) * C y) V0 = ν.Hc (Qr X N C 0) V0 :=
    ν.Hc_congr_of_det _ (fun p => p.1) (fun p => p.1) (fun y _ => by simp [Qr])
      (fun y _ => by simp [Qr])
  have := shift_H ν V0 X N C hgr hN 0
  linarith

/-- (G) at `t ≠ r`: `H(C + tX | Q_r) ≤ S - 5q - T_r`. -/
lemma shift_Gt (r t : ℚ) (ht0 : t ≠ 0) (htr : t ≠ r) (hal : 1 - r / t ∈ Qset (2 * K ^ 2))
    (hct : ν.Hc (fun y => C y + (t : ℝ) * X y) V0 ≤ m) :
    ν.Hc (fun y => C y + (t : ℝ) * X y) (fun y => (V0 y, Qr X N C r y)) ≤
      S - 5 * ν.Ic X N V0 - Tr ν V0 X N C r := by
  have hal0 : (1 - r / t : ℚ) ≠ 0 := by
    intro h
    apply htr
    have : r / t = 1 := by linarith
    field_simp at this; linarith
  have h1 := hCb _ hal hal0
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht0
  have e1 := ν.Hc_chain (Qr X N C r) (fun y => C y + (t : ℝ) * X y) V0
  have e2 : ν.Hc (fun y => (Qr X N C r y, C y + (t : ℝ) * X y)) V0 =
      ν.Hc (fun y => (N y + (((1 - r / t : ℚ)) : ℝ) * C y, C y + (t : ℝ) * X y)) V0 :=
    ν.Hc_congr_of_det _ (fun p => (p.1.1 + (r : ℝ) / t * p.1.2, p.1.2))
      (fun p => (p.1.1 - (r : ℝ) / t * p.1.2, p.1.2))
      (fun y _ => by simp only [Qr, Prod.mk.injEq, and_true]; push_cast; field_simp; ring)
      (fun y _ => by simp only [Qr, Prod.mk.injEq, and_true]; push_cast; field_simp; ring)
  have e3 := ν.Hc_pair_le (fun y => N y + (((1 - r / t : ℚ)) : ℝ) * C y)
    (fun y => C y + (t : ℝ) * X y) V0
  have e4 := shift_H ν V0 X N C hgr hN r
  linarith

/-- (G) at `r`: `H(C + rX | Q_r) ≤ m - T_r + q`. -/
lemma shift_Gr (r : ℚ) (hcr : ν.Hc (fun y => C y + (r : ℝ) * X y) V0 ≤ m) :
    ν.Hc (fun y => C y + (r : ℝ) * X y) (fun y => (V0 y, Qr X N C r y)) ≤
      m - Tr ν V0 X N C r + ν.Ic X N V0 := by
  have e1 := ν.Hc_chain (Qr X N C r) (fun y => C y + (r : ℝ) * X y) V0
  have e2 : ν.Hc (fun y => (Qr X N C r y, C y + (r : ℝ) * X y)) V0 =
      ν.Hc (fun y => (N y, C y + (r : ℝ) * X y)) V0 :=
    ν.Hc_congr_of_det _ (fun p => (p.1.1 + p.1.2, p.1.2)) (fun p => (p.1.1 - p.1.2, p.1.2))
      (fun y _ => by simp only [Qr, Prod.mk.injEq, and_true]; ring)
      (fun y _ => by simp only [Qr, Prod.mk.injEq, and_true]; ring)
  have e3 := ν.Hc_pair_le N (fun y => C y + (r : ℝ) * X y) V0
  have e4 := shift_H ν V0 X N C hgr hN r
  linarith

end shift

/-- (G): the direction entropy given `Q_r`. -/
lemma shift_Gd {β ω : Type*} [DecidableEq ω] (ν : FinDist β) (V0 : β → ω) (X N C : β → ℝ)
    (r : ℝ) : ν.Hc X (fun y => (V0 y, Qr X N C r y)) = ν.Hc X V0 - Tr ν V0 X N C r := by
  have := ν.Ic_eq X (Qr X N C r) V0
  unfold Tr; linarith

end AK
