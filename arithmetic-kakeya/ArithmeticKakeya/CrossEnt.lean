import ArithmeticKakeya.Marked

/-!
# Entropy of three lines sharing `P_w` (lines 1, 2) and the mark `P_0` (lines 2, 3)
Part V (R4): `H(D₁, D₂, D₃) = 3h − x − b₀`, and `(D₁, P_{w2} + D₃)` recovers all three
directions when `w ≠ 0`.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace AK
open KT KT.FinDist

section
variable {α ω : Type} [DecidableEq α] [DecidableEq ω] {μ : FinDist α} {W : α → ω} {A D : α → ℝ}
  {φ : ℝ × ω → ℝ} (hφ : ∀ x ∈ μ.s, A x = φ (D x, W x))
include hφ

/-- `H(D | W, P_t) = h − H(P_t | W)`. -/
lemma Hc_D_Pt (t : ℚ) :
    μ.Hc D (fun x => (W x, Pt A D t x)) = μ.Hc D W - μ.Hc (Pt A D t) W := by
  have := μ.Hc_chain (Pt A D t) D W
  have e : μ.Hc (fun x => (Pt A D t x, D x)) W = μ.Hc D W :=
    μ.Hc_congr_of_det _ (fun p => (φ (p.1, p.2) + (t : ℝ) * p.1, p.1)) (fun p => p.1.2)
      (fun x hx => by rw [pt_eq hφ hx]) (fun _ _ => rfl)
  linarith

/-- (R4): the three directions have entropy `3h − x_w − x_b` given the condition. -/
lemma three_H3b (w b : ℚ) :
    (three μ W A D w b).Hc (fun ζ => ((D ζ.1.1, D ζ.1.2), D ζ.2)) (fun ζ => W ζ.1.2) =
      3 * μ.Hc D W - μ.Hc (Pt A D w) W - μ.Hc (Pt A D b) W := by
  set ν := three μ W A D w b with hν
  set τ := two μ W A D w with hτ
  have c1 := ν.Hc_chain (fun ζ => (D ζ.1.1, D ζ.1.2)) (fun ζ => D ζ.2) (fun ζ => W ζ.1.2)
  have p1 : ν.Hc (fun ζ => (D ζ.1.1, D ζ.1.2)) (fun ζ => W ζ.1.2) =
      τ.Hc (fun z => (D z.1, D z.2)) (fun z => W z.2) :=
    Hc_of_sameLaw (law_12 μ W A D (w := w) (b := b) (fun z => ((D z.1, D z.2), W z.2)))
  have p2 : τ.Hc (fun z => (D z.1, D z.2)) (fun z => W z.2) =
      τ.Hc (fun z => (D z.2, D z.1)) (fun z => W z.2) :=
    τ.Hc_congr_of_det _ (fun p => p.1.swap) (fun p => p.1.swap) (fun _ _ => rfl) (fun _ _ => rfl)
  have p3 := τ.Hc_chain (fun z => D z.2) (fun z => D z.1) (fun z => W z.2)
  have p4 : τ.Hc (fun z => D z.2) (fun z => W z.2) = μ.Hc D W :=
    Hc_of_sameLaw (sameLaw_glue_snd (fun x => (D x, W x)))
  have p5 : τ.Hc (fun z => D z.1) (fun z => (W z.2, D z.2)) =
      τ.Hc (fun z => D z.1) (fun z => ((W z.1, Pt A D w z.1), D z.2)) :=
    τ.Hc_cond_congr (fun p => (p.1.1, p.2)) (fun p => ((p.1, φ (p.2, p.1) + (w : ℝ) * p.2), p.2))
      (fun z hz => by
        obtain ⟨-, -, h3, -⟩ := two_mem μ W A D hz
        simp only [h3])
      (fun z hz => by
        obtain ⟨-, h2, h3, h4⟩ := two_mem μ W A D hz
        simp only [h3, h4, pt_eq hφ h2])
  have p6 : τ.Hc (fun z => D z.1) (fun z => ((W z.1, Pt A D w z.1), D z.2)) =
      τ.Hc (fun z => D z.1) (fun z => (W z.1, Pt A D w z.1)) :=
    glue_markov1 (hfg := fun _ => rfl) D D
  have p7 : τ.Hc (fun z => D z.1) (fun z => (W z.1, Pt A D w z.1)) =
      μ.Hc D (fun x => (W x, Pt A D w x)) :=
    Hc_of_sameLaw (sameLaw_glue_fst (fun x => (D x, (W x, Pt A D w x))))
  have q1 : ν.Hc (fun ζ => D ζ.2) (fun ζ => (W ζ.1.2, (D ζ.1.1, D ζ.1.2))) =
      ν.Hc (fun ζ => D ζ.2) (fun ζ => ((W ζ.1.2, Pt A D b ζ.1.2), (D ζ.1.1, D ζ.1.2))) :=
    ν.Hc_cond_congr (fun p => (p.1.1, p.2))
      (fun p => ((p.1, φ (p.2.2, p.1) + (b : ℝ) * p.2.2), p.2))
      (fun _ _ => rfl)
      (fun ζ hζ => by
        obtain ⟨-, h2, -⟩ := three_mem hζ
        simp only [pt_eq hφ h2])
  have q2 : ν.Hc (fun ζ => D ζ.2) (fun ζ => ((W ζ.1.2, Pt A D b ζ.1.2), (D ζ.1.1, D ζ.1.2))) =
      ν.Hc (fun ζ => D ζ.2) (fun ζ => (W ζ.1.2, Pt A D b ζ.1.2)) :=
    glue_markov2 (hfg := fun c => sameLaw_glue_snd (fun x => (W x, Pt A D b x)) c)
      (fun z : α × α => (D z.1, D z.2)) D
  have q3 : ν.Hc (fun ζ => D ζ.2) (fun ζ => (W ζ.1.2, Pt A D b ζ.1.2)) =
      ν.Hc (fun ζ => D ζ.2) (fun ζ => (W ζ.2, Pt A D b ζ.2)) :=
    ν.Hc_congr (fun _ _ => rfl) (fun ζ hζ => by
      obtain ⟨-, -, -, -, h5, -, h7⟩ := three_mem hζ
      rw [h5, h7])
  have q4 : ν.Hc (fun ζ => D ζ.2) (fun ζ => (W ζ.2, Pt A D b ζ.2)) =
      μ.Hc D (fun x => (W x, Pt A D b x)) :=
    Hc_of_sameLaw (law_s3 μ W A D (fun x => (D x, (W x, Pt A D b x))))
  have r1 := Hc_D_Pt hφ w
  have r2 := Hc_D_Pt hφ b
  rw [c1, p1, p2, p3, p4, p5, p6, p7, q1, q2, q3, q4, r1, r2]
  ring

lemma three_H3 (w : ℚ) :
    (three μ W A D w 0).Hc (fun ζ => ((D ζ.1.1, D ζ.1.2), D ζ.2)) (fun ζ => W ζ.1.2) =
      3 * μ.Hc D W - μ.Hc (Pt A D w) W - μ.Hc (Pt A D 0) W := three_H3b hφ w 0

/-- `(D₁, P_{w2} + λ D₃)` and the condition recover the three directions (`w ≠ b`, `λ ≠ 0`). -/
lemma three_Jb (w b lam : ℚ) (hwb : w ≠ b) (hl : lam ≠ 0) :
    (three μ W A D w b).Hc (fun ζ => (D ζ.1.1, Pt A D w ζ.1.2 + (lam : ℝ) * D ζ.2))
      (fun ζ => W ζ.1.2) =
      3 * μ.Hc D W - μ.Hc (Pt A D w) W - μ.Hc (Pt A D b) W := by
  rw [← three_H3b hφ w b]
  have hw' : (w : ℝ) - b ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hwb)
  have hl' : (lam : ℝ) ≠ 0 := by exact_mod_cast hl
  refine (three μ W A D w b).Hc_congr_of_det _
    (fun p : ((ℝ × ℝ) × ℝ) × ω =>
      (p.1.1.1, φ (p.1.1.2, p.2) + (w : ℝ) * p.1.1.2 + (lam : ℝ) * p.1.2))
    (fun p : (ℝ × ℝ) × ω => let V := φ (p.1.1, p.2) + (w : ℝ) * p.1.1
      let d3 := (p.1.2 - V) / (lam : ℝ)
      ((p.1.1, (V - (φ (d3, p.2) + (b : ℝ) * d3)) / ((w : ℝ) - b)), d3)) ?_ ?_
  · intro ζ hζ
    obtain ⟨-, h2, -⟩ := three_mem hζ
    simp only [pt_eq hφ h2]
  · intro ζ hζ
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := three_mem hζ
    have e1 : φ (D ζ.1.1, W ζ.1.2) + (w : ℝ) * D ζ.1.1 = Pt A D w ζ.1.2 := by
      rw [← h6, pt_eq hφ h1, h4]
    have e2 : (Pt A D w ζ.1.2 + (lam : ℝ) * D ζ.2 - Pt A D w ζ.1.2) / (lam : ℝ) = D ζ.2 := by
      field_simp; ring
    have e3 : φ (D ζ.2, W ζ.1.2) + (b : ℝ) * D ζ.2 = Pt A D b ζ.1.2 := by
      rw [← h5, ← h7, pt_eq hφ h3]
    simp only [e1, e2, e3]
    refine Prod.ext (Prod.ext rfl ?_) rfl
    simp only [Pt]; field_simp; ring

/-- `(D₁, P_{w2} + D₃)` and the condition recover the three directions. -/
lemma three_J (w : ℚ) (hw : w ≠ 0) :
    (three μ W A D w 0).Hc (fun ζ => (D ζ.1.1, Pt A D w ζ.1.2 + D ζ.2)) (fun ζ => W ζ.1.2) =
      3 * μ.Hc D W - μ.Hc (Pt A D w) W - μ.Hc (Pt A D 0) W := by
  have := three_Jb hφ w 0 1 hw one_ne_zero
  simpa using this

end

end AK
