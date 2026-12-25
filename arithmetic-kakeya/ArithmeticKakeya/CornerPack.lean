import ArithmeticKakeya.CornerG
import ArithmeticKakeya.CornerChoice

/-!
# The minimising corner with an abstract bound on `z` (Part I §8, second paragraph)

For a graph with caps up to `Hmax`, choose the corner `(w; c, b)` minimising the pair deficit
`ρ` (before any multiplier), and combine any bound `z ≤ Z₁ m - Z₂ h - τ ρ` with row 1.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

section pack
variable {α ω : Type} [DecidableEq ω] {μ : FinDist α} {W : α → ω} {A D : α → ℝ}
  {φ : ℝ × ω → ℝ} (hφ : ∀ x ∈ μ.s, A x = φ (D x, W x))
  {n j : ℕ} {m : ℝ} {J0 : Finset ℚ} (hJ0 : J0.card ≤ j + 1)
  {P Hmax C0 Lh : ℕ} (hPQ : Q n (2 * j + 6) ≤ P)
  (hH1 : 2 * P * P ≤ Hmax) (hH2 : 3 * P ^ 3 * (2 * Lh * P) ≤ C0)
  (hH3 : 3 * C0 * P ^ 2 ≤ Hmax) (hH4 : P ≤ Hmax) (hPC : P ≤ C0) (hjP : j + 3 ≤ P)
  (hadm : ∀ t : ℚ, ht t ≤ Hmax → t ∉ J0 → μ.Hc (Pt A D t) W ≤ m)

/-- The provider of the bound on `z_s = H(P_{w2} + l(1+1/s) D_3)` for a corner. -/
def ZProv (μ : FinDist α) (W : α → ω) (A D : α → ℝ) (J0 : Finset ℚ) (m : ℝ) (P C0 Lh : ℕ)
    (Z1 Z2 τ : ℝ) : Prop :=
  ∀ (w c b : ℚ) (ρ : ℝ), ht w ≤ P → ht b ≤ P → ht c ≤ C0 → w ∉ J0 → b ∉ J0 → c ∉ J0 →
    w ≠ b → w ≠ c →
    (∀ t g : ℚ, ht t ≤ C0 → ht g ≤ P → t ∉ J0 → g ∉ J0 → b ≠ g → b ≠ t →
      ρ ≤ 2 * m - (two μ W A D b).Hc (fun z => (Pt A D t z.1, Pt A D g z.2)) (fun z => W z.2)) →
    ∀ l : ℚ, l ≠ 0 → ht l ≤ Lh → ∀ s : ℚ, ht s ≤ P → s ≠ 0 → s ≠ -1 →
      (three μ W A D w b).Hc (fun ζ => Pt A D w ζ.1.2 + ((l * (1 + 1 / s) : ℚ) : ℝ) * D ζ.2)
        (fun ζ => W ζ.1.2) ≤ Z1 * m - Z2 * μ.Hc D W - τ * ρ

include hφ hJ0 hPQ hH1 hH2 hH3 hH4 hPC hjP hadm in
theorem corner_pack {Ds E Z1 Z2 τ : ℝ} (h1 : Row1 n Ds E) (hE : 0 ≤ E)
    (hZP : ZProv μ W A D J0 m P C0 Lh Z1 Z2 τ) :
    ∃ (w c b : ℚ) (ρ : ℝ), ht c ≤ C0 ∧ c ∉ J0 ∧
      (three μ W A D w b).Ic (fun ζ => Pt A D c ζ.1.1) (fun ζ => D ζ.2) (fun ζ => W ζ.1.2) ≤ ρ ∧
      ∀ l : ℚ, l ≠ 0 → ht l ≤ Lh →
        (Ds - E - 1) * (three μ W A D w b).Hc (fun ζ => Pt A D c ζ.1.1 + (l : ℝ) * D ζ.2)
            (fun ζ => W ζ.1.2) ≤
          (1 + Ds + 2 * E + Ds * Z1) * m - (Ds * Z2 + 3 * E + 2) * μ.Hc D W - Ds * τ * ρ +
            (three μ W A D w b).Ic (fun ζ => Pt A D c ζ.1.1) (fun ζ => D ζ.2) (fun ζ => W ζ.1.2) ∧
        μ.Hc D W ≤ (three μ W A D w b).Hc (fun ζ => Pt A D c ζ.1.1 + (l : ℝ) * D ζ.2)
            (fun ζ => W ζ.1.2) +
          (three μ W A D w b).Ic (fun ζ => Pt A D c ζ.1.1) (fun ζ => D ζ.2) (fun ζ => W ζ.1.2) := by
  have hCH : C0 ≤ Hmax := by
    have : 1 ≤ P ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  obtain ⟨w, c, b, ρ, hw, hb, hc, hwJ, hbJ, hcJ, hwb, hwc, hmin, hℓρ⟩ :=
    exists_corner hφ (P := P) (C0 := C0) (J0 := J0) (by omega) hPC
      (fun t ht htJ => hadm t (ht.trans hCH) htJ)
  refine ⟨w, c, b, ρ, hc, hcJ, hℓρ, fun l hl0 hlh => ?_⟩
  obtain ⟨S1, S2⟩ := corner_yG hφ hJ0 hPQ hH1 hH2 hH3 hH4 hadm hw hb hc hwJ hbJ hcJ hwb hwc hmin
    h1 hE l hl0 hlh (Z1 * m - Z2 * μ.Hc D W - τ * ρ)
    (fun s hs hs0 hs1 => hZP w c b ρ hw hb hc hwJ hbJ hcJ hwb hwc hmin l hl0 hlh s hs hs0 hs1)
  refine ⟨?_, S2⟩
  linarith

end pack
end AK
