import ArithmeticKakeya.Three

/-!
# Entropy facts (6) of the corner
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace KT.FinDist
section gen
variable {α β γ δ ω : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq δ] [DecidableEq ω]
  (μ : FinDist α)

/-- `H(Y | W, Z) = H(Z, Y | W) - H(Z | W)`. -/
lemma Hc_cond_pair (Y : α → β) (W : α → ω) (Z : α → γ) :
    μ.Hc Y (fun x => (W x, Z x)) = μ.Hc (fun x => (Z x, Y x)) W - μ.Hc Z W := by
  rw [μ.Hc_chain Z Y W]; ring

/-- If `Z` is a function of `(X, Y)` and the condition, then
`H(Y | W, Z) ≤ H(X, Y | W) - H(Z | W)`. -/
lemma Hc_cond_le {X : α → δ} (Y : α → β) (W : α → ω) {Z : α → γ} (F : (δ × β) × ω → γ)
    (hF : ∀ x ∈ μ.s, Z x = F ((X x, Y x), W x)) :
    μ.Hc Y (fun x => (W x, Z x)) ≤ μ.Hc (fun x => (X x, Y x)) W - μ.Hc Z W := by
  rw [μ.Hc_cond_pair]
  have := μ.Hc_le_of_det (X := fun x => (Z x, Y x)) (Y := fun x => (X x, Y x)) W
    (fun p => (F p, p.1.2)) (fun x hx => by rw [hF x hx])
  linarith

/-- If `L` is a function of `(X, Z)` and the condition, then
`H(X | W, L) ≤ H(X | W) + H(Z | W) - H(L | W)`. -/
lemma Hc_cond_le' {Z : α → δ} (X : α → β) (W : α → ω) {L : α → γ} (F : (β × δ) × ω → γ)
    (hF : ∀ x ∈ μ.s, L x = F ((X x, Z x), W x)) :
    μ.Hc X (fun x => (W x, L x)) ≤ μ.Hc X W + μ.Hc Z W - μ.Hc L W := by
  rw [μ.Hc_cond_pair]
  have := μ.Hc_le_of_det (X := fun x => (L x, X x)) (Y := fun x => (X x, Z x)) W
    (fun p => (F p, p.1.1)) (fun x hx => by rw [hF x hx])
  linarith [μ.Hc_pair_le X Z W]

end gen
end KT.FinDist

namespace AK
open KT KT.FinDist

section facts
variable {α ω : Type*} [DecidableEq ω] {μ : FinDist α} {W : α → ω} {A D : α → ℝ}
  {φ : ℝ × ω → ℝ} (hφ : ∀ x ∈ μ.s, A x = φ (D x, W x))
include hφ

lemma pt_eq {x : α} (hx : x ∈ μ.s) (t : ℚ) : Pt A D t x = φ (D x, W x) + (t : ℝ) * D x := by
  simp only [Pt, hφ x hx]

/-- Facts about `Z = P_{w2} + λ D_3`. -/
theorem fact_Z (w b : ℚ) (hwb : w ≠ b) (lam : ℝ) (hlam : lam ≠ 0) :
    let ν := three μ W A D w b
    let W2 := fun ζ : (α × α) × α => W ζ.1.2
    let Zs := fun ζ : (α × α) × α => Pt A D w ζ.1.2 + lam * D ζ.2
    ν.Hc (fun ζ => D ζ.2) (fun ζ => (W2 ζ, Zs ζ)) =
        2 * μ.Hc D W - μ.Hc (Pt A D b) W - ν.Hc Zs W2 ∧
    ν.Ic (fun ζ => Pt A D w ζ.1.2) Zs W2 =
        μ.Hc (Pt A D w) W - ν.Hc (fun ζ => D ζ.2) (fun ζ => (W2 ζ, Zs ζ)) := by
  intro ν W2 Zs
  obtain ⟨m2, m3, ell⟩ := three_facts hφ w b
  have hwb' : ((w : ℝ) - b) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hwb)
  have mem := fun ζ (hζ : ζ ∈ ν.s) => three_mem hζ
  have e1 : ν.Hc (fun ζ => (Zs ζ, D ζ.2)) W2 = ν.Hc (fun ζ => (D ζ.1.2, D ζ.2)) W2 :=
    ν.Hc_congr_of_det W2
      (fun p => (φ (p.1.1, p.2) + (w : ℝ) * p.1.1 + lam * p.1.2, p.1.2))
      (fun p => (((p.1.1 - lam * p.1.2) - (φ (p.1.2, p.2) + (b : ℝ) * p.1.2)) / ((w : ℝ) - b), p.1.2))
      (fun ζ hζ => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem ζ hζ
        simp only [Zs, W2, pt_eq hφ h2])
      (fun ζ hζ => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem ζ hζ
        have h7' := h7
        rw [pt_eq hφ h3, pt_eq hφ h2, h5] at h7'
        simp only [Zs, W2, pt_eq hφ h2, Prod.mk.injEq, and_true]
        rw [h7']
        field_simp
        ring)
  have e2 := ν.Hc_cond_pair (fun ζ => D ζ.2) W2 Zs
  have e3 : ν.Hc (fun ζ => Pt A D w ζ.1.2) (fun ζ => (W2 ζ, Zs ζ)) =
      ν.Hc (fun ζ => D ζ.2) (fun ζ => (W2 ζ, Zs ζ)) :=
    ν.Hc_congr_of_det _ (fun p => p.2.2 - lam * p.1) (fun p => (p.2.2 - p.1) / lam)
      (fun ζ _ => by simp only [Zs]; ring) (fun ζ _ => by simp only [Zs]; field_simp; ring)
  have e4 : ν.Hc (fun ζ => Pt A D w ζ.1.2) W2 = μ.Hc (Pt A D w) W :=
    Hc_of_sameLaw (law_s2 μ W A D (fun x => (Pt A D w x, W x)))
  refine ⟨by linarith, ?_⟩
  rw [Ic_eq, e3, e4]

/-- Facts about `L = P_{c1} + l D_3`. -/
theorem fact_L (w b c : ℚ) (hwb : w ≠ b) (l : ℝ) (hl : l ≠ 0) :
    let ν := three μ W A D w b
    let W2 := fun ζ : (α × α) × α => W ζ.1.2
    let L := fun ζ : (α × α) × α => Pt A D c ζ.1.1 + l * D ζ.2
    ν.Hc (fun ζ => D ζ.1.1) (fun ζ => (W2 ζ, L ζ)) =
        3 * μ.Hc D W - μ.Hc (Pt A D w) W - μ.Hc (Pt A D b) W - ν.Hc L W2 ∧
    ν.Ic (fun ζ => Pt A D c ζ.1.1) L W2 =
        ν.Hc L W2 - μ.Hc D W + ν.Ic (fun ζ => Pt A D c ζ.1.1) (fun ζ => D ζ.2) W2 := by
  intro ν W2 L
  obtain ⟨m2, m3, ell⟩ := three_facts hφ w b
  have hwb' : ((w : ℝ) - b) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hwb)
  have mem := fun ζ (hζ : ζ ∈ ν.s) => three_mem hζ
  have e1 : ν.Hc (fun ζ => (L ζ, D ζ.1.1)) W2 = ν.Hc (fun ζ => (D ζ.1.1, D ζ.1.2, D ζ.2)) W2 :=
    ν.Hc_congr_of_det W2
      (fun p => (φ (p.1.1, p.2) + (c : ℝ) * p.1.1 + l * p.1.2.2, p.1.1))
      (fun p =>
        let d3 := (p.1.1 - (φ (p.1.2, p.2) + (c : ℝ) * p.1.2)) / l
        (p.1.2, ((φ (p.1.2, p.2) + (w : ℝ) * p.1.2) - (φ (d3, p.2) + (b : ℝ) * d3)) / ((w : ℝ) - b),
          d3))
      (fun ζ hζ => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem ζ hζ
        simp only [L, W2, pt_eq hφ h1, h4])
      (fun ζ hζ => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem ζ hζ
        have h7' := h7
        rw [pt_eq hφ h3, pt_eq hφ h2, h5] at h7'
        have h6' := h6
        rw [pt_eq hφ h1, pt_eq hφ h2, h4] at h6'
        have hd3 : (Pt A D c ζ.1.1 + l * D ζ.2 - (φ (D ζ.1.1, W ζ.1.2) + (c : ℝ) * D ζ.1.1)) / l
            = D ζ.2 := by rw [pt_eq hφ h1, h4]; field_simp; ring
        simp only [L, W2, Prod.mk.injEq, true_and]
        rw [hd3, h6', h7']
        refine ⟨?_, rfl⟩
        field_simp
        ring)
  have e2 := ν.Hc_cond_pair (fun ζ => D ζ.1.1) W2 L
  have e3 : ν.Hc L (fun ζ => (W2 ζ, Pt A D c ζ.1.1)) =
      ν.Hc (fun ζ => D ζ.2) (fun ζ => (W2 ζ, Pt A D c ζ.1.1)) :=
    ν.Hc_congr_of_det _ (fun p => p.2.2 + l * p.1) (fun p => (p.1 - p.2.2) / l)
      (fun ζ _ => rfl) (fun ζ _ => by simp only [L]; field_simp; ring)
  have e4 : ν.Ic (fun ζ => D ζ.2) (fun ζ => Pt A D c ζ.1.1) W2 =
      ν.Hc (fun ζ => D ζ.2) W2 - ν.Hc (fun ζ => D ζ.2) (fun ζ => (W2 ζ, Pt A D c ζ.1.1)) :=
    Ic_eq _ _ _ _
  have e5 : ν.Hc (fun ζ => D ζ.2) W2 = μ.Hc D W := by
    rw [← Hc_of_sameLaw (law_s3 μ W A D (w := w) (b := b) (fun x => (D x, W x)))]
    exact ν.Hc_cond_congr (W := W2) (W' := fun ζ => W ζ.2) id id
      (fun ζ hζ => (mem ζ hζ).2.2.2.2.1.symm) (fun ζ hζ => (mem ζ hζ).2.2.2.2.1)
  refine ⟨by linarith, ?_⟩
  rw [Ic_comm, Ic_eq, e3]
  have e6 := ν.Ic_comm (fun ζ => Pt A D c ζ.1.1) (fun ζ => D ζ.2) W2
  linarith

end facts
end AK
