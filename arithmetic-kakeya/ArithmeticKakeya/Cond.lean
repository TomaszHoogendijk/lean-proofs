import ArithmeticKakeya.Samples

/-!
# Conditional entropy toolkit

`Hc μ X W = H(X,W) - H(W)` and basic facts used throughout Part A.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace KT.FinDist
open AK

section cond
variable {α β γ δ ε ω : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
  [DecidableEq ε] [DecidableEq ω] (μ : FinDist α)

/-- Conditional entropy `H(X | W)`. -/
def Hc (X : α → β) (W : α → ω) : ℝ := μ.H (fun x => (X x, W x)) - μ.H W

/-- Conditional mutual information `I(X ; Y | W)`. -/
def Ic (X : α → β) (Y : α → γ) (W : α → ω) : ℝ :=
  μ.Hc X W + μ.Hc Y W - μ.Hc (fun x => (X x, Y x)) W

lemma H_le_of_det {X : α → β} {Y : α → γ} (F : γ → β) (hF : ∀ x ∈ μ.s, X x = F (Y x)) :
    μ.H X ≤ μ.H Y := AK.H_mono μ F hF

lemma H_pair_det {X : α → β} {Y : α → γ} (F : γ → β) (hF : ∀ x ∈ μ.s, X x = F (Y x)) :
    μ.H (fun x => (X x, Y x)) = μ.H Y :=
  μ.H_eq_of_det (X := fun x => (X x, Y x)) (Y := Y) (fun p => p.2) (fun y => (F y, y))
    (fun _ _ => rfl) (fun x hx => by rw [hF x hx])

lemma H_le_pair_left (X : α → β) (Y : α → γ) : μ.H X ≤ μ.H (fun x => (X x, Y x)) :=
  μ.H_le_of_det (X := X) (Y := fun x => (X x, Y x)) Prod.fst (fun _ _ => rfl)

lemma H_le_pair_right (X : α → β) (Y : α → γ) : μ.H Y ≤ μ.H (fun x => (X x, Y x)) :=
  μ.H_le_of_det (X := Y) (Y := fun x => (X x, Y x)) Prod.snd (fun _ _ => rfl)

lemma H_swap (X : α → β) (Y : α → γ) : μ.H (fun x => (X x, Y x)) = μ.H (fun x => (Y x, X x)) :=
  μ.H_eq_of_det (X := fun x => (X x, Y x)) (Y := fun x => (Y x, X x)) Prod.swap Prod.swap
    (fun _ _ => rfl) (fun _ _ => rfl)

lemma Hc_nonneg (X : α → β) (W : α → ω) : 0 ≤ μ.Hc X W := by
  unfold Hc; linarith [μ.H_le_pair_right X W]

lemma Hc_le_H (X : α → β) (W : α → ω) : μ.Hc X W ≤ μ.H X := by
  unfold Hc; linarith [AK.H_pair_le μ X W]

/-- Adding to the condition does not increase conditional entropy. -/
lemma Hc_le_Hc (X : α → β) (W : α → ω) (Z : α → γ) :
    μ.Hc X (fun x => (W x, Z x)) ≤ μ.Hc X W := by
  unfold Hc
  have h := μ.H_submod X Z W
  have e1 : μ.H (fun x => (X x, Z x, W x)) = μ.H (fun x => (X x, W x, Z x)) :=
    μ.H_eq_of_det (X := fun x => (X x, Z x, W x)) (Y := fun x => (X x, W x, Z x))
      (fun p => (p.1, p.2.2, p.2.1)) (fun p => (p.1, p.2.2, p.2.1)) (fun _ _ => rfl) (fun _ _ => rfl)
  have e2 : μ.H (fun x => (Z x, W x)) = μ.H (fun x => (W x, Z x)) := μ.H_swap Z W
  linarith

/-- Generic monotonicity of conditional entropy in the condition. -/
lemma Hc_anti {X : α → β} {W : α → ω} {W' : α → γ} (F : γ → ω)
    (hF : ∀ x ∈ μ.s, W x = F (W' x)) : μ.Hc X W' ≤ μ.Hc X W := by
  have h := μ.Hc_le_Hc X W W'
  have e1 : μ.Hc X (fun x => (W x, W' x)) = μ.Hc X W' := by
    unfold Hc
    rw [μ.H_eq_of_det (X := fun x => (X x, W x, W' x)) (Y := fun x => (X x, W' x))
      (fun p => (p.1, p.2.2)) (fun p => (p.1, F p.2, p.2)) (fun _ _ => rfl)
      (fun x hx => by rw [hF x hx]),
      μ.H_eq_of_det (X := fun x => (W x, W' x)) (Y := W') (fun p => p.2) (fun p => (F p, p))
      (fun _ _ => rfl) (fun x hx => by rw [hF x hx])]
  linarith

lemma Hc_le_of_det {X : α → β} {Y : α → γ} (W : α → ω) (F : γ × ω → β)
    (hF : ∀ x ∈ μ.s, X x = F (Y x, W x)) : μ.Hc X W ≤ μ.Hc Y W := by
  unfold Hc
  have := μ.H_le_of_det (X := fun x => (X x, W x)) (Y := fun x => (Y x, W x))
    (fun p => (F p, p.2)) (fun x hx => by rw [hF x hx])
  linarith

lemma Hc_congr_of_det {X : α → β} {Y : α → γ} (W : α → ω) (F : γ × ω → β) (G : β × ω → γ)
    (hF : ∀ x ∈ μ.s, X x = F (Y x, W x)) (hG : ∀ x ∈ μ.s, Y x = G (X x, W x)) :
    μ.Hc X W = μ.Hc Y W :=
  le_antisymm (μ.Hc_le_of_det W F hF) (μ.Hc_le_of_det W G hG)

lemma Hc_of_det (X : α → β) (W : α → ω) (F : ω → β) (hF : ∀ x ∈ μ.s, X x = F (W x)) :
    μ.Hc X W = 0 := by
  unfold Hc
  rw [μ.H_pair_det (X := X) (Y := W) F hF]; ring

/-- Conditioning on a variable that is a function of the existing condition changes nothing. -/
lemma Hc_cond_congr {X : α → β} {W : α → ω} {W' : α → γ} (F : γ → ω) (G : ω → γ)
    (hF : ∀ x ∈ μ.s, W x = F (W' x)) (hG : ∀ x ∈ μ.s, W' x = G (W x)) :
    μ.Hc X W = μ.Hc X W' :=
  le_antisymm (μ.Hc_anti G hG) (μ.Hc_anti F hF)

lemma Hc_pair_le (X : α → β) (Y : α → γ) (W : α → ω) :
    μ.Hc (fun x => (X x, Y x)) W ≤ μ.Hc X W + μ.Hc Y W := by
  unfold Hc
  have h := μ.H_submod X Y W
  have e : μ.H (fun x => ((X x, Y x), W x)) = μ.H (fun x => (X x, Y x, W x)) :=
    μ.H_eq_of_det (X := fun x => ((X x, Y x), W x)) (Y := fun x => (X x, Y x, W x))
      (fun p => (p.1.1, p.1.2, p.2)) (fun p => ((p.1, p.2.1), p.2.2)) (fun _ _ => rfl)
      (fun _ _ => rfl)
  simp only at e ⊢
  linarith

/-- Chain rule: `H(X,Y | W) = H(X | W) + H(Y | X, W)`. -/
lemma Hc_chain (X : α → β) (Y : α → γ) (W : α → ω) :
    μ.Hc (fun x => (X x, Y x)) W = μ.Hc X W + μ.Hc Y (fun x => (W x, X x)) := by
  unfold Hc
  rw [μ.H_eq_of_det (X := fun x => ((X x, Y x), W x)) (Y := fun x => (Y x, W x, X x))
      (fun p => (p.1.2, p.2, p.1.1)) (fun p => ((p.2.2, p.1), p.2.1)) (fun _ _ => rfl)
      (fun _ _ => rfl),
    μ.H_swap (fun x => W x) (fun x => X x)]
  ring

lemma Ic_nonneg (X : α → β) (Y : α → γ) (W : α → ω) : 0 ≤ μ.Ic X Y W := by
  unfold Ic; linarith [μ.Hc_pair_le X Y W]

lemma Ic_comm (X : α → β) (Y : α → γ) (W : α → ω) : μ.Ic X Y W = μ.Ic Y X W := by
  unfold Ic
  have : μ.Hc (fun x => (X x, Y x)) W = μ.Hc (fun x => (Y x, X x)) W :=
    μ.Hc_congr_of_det W (fun p => p.1.swap) (fun p => p.1.swap) (fun _ _ => rfl) (fun _ _ => rfl)
  rw [this]; ring

/-- `I(X;Y|W) = H(X|W) - H(X|Y,W)`. -/
lemma Ic_eq (X : α → β) (Y : α → γ) (W : α → ω) :
    μ.Ic X Y W = μ.Hc X W - μ.Hc X (fun x => (W x, Y x)) := by
  unfold Ic
  have h := μ.Hc_chain Y X W
  have e : μ.Hc (fun x => (X x, Y x)) W = μ.Hc (fun x => (Y x, X x)) W :=
    μ.Hc_congr_of_det W (fun p => p.1.swap) (fun p => p.1.swap) (fun _ _ => rfl) (fun _ _ => rfl)
  linarith

lemma Ic_le_Hc (X : α → β) (Y : α → γ) (W : α → ω) : μ.Ic X Y W ≤ μ.Hc X W := by
  rw [Ic_eq]; linarith [μ.Hc_nonneg X (fun x => (W x, Y x))]

/-- Data processing in the second slot. -/
lemma Ic_le_of_det {X : α → β} {Y : α → γ} {Y' : α → δ} (W : α → ω) (F : δ × ω → γ)
    (hF : ∀ x ∈ μ.s, Y x = F (Y' x, W x)) : μ.Ic X Y W ≤ μ.Ic X Y' W := by
  rw [Ic_eq, Ic_eq]
  have := μ.Hc_anti (X := X) (W := fun x => (W x, Y x)) (W' := fun x => (W x, Y' x))
    (fun p => (p.1, F (p.2, p.1))) (fun x hx => by rw [hF x hx])
  linarith

lemma Ic_le_of_det_left {X : α → β} {X' : α → δ} {Y : α → γ} (W : α → ω) (F : δ × ω → β)
    (hF : ∀ x ∈ μ.s, X x = F (X' x, W x)) : μ.Ic X Y W ≤ μ.Ic X' Y W := by
  rw [Ic_comm, Ic_comm (X := X')]; exact μ.Ic_le_of_det W F hF

end cond
end KT.FinDist
