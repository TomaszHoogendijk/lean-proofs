import ArithmeticKakeya.Double1

/-!
# Part VI §4: the midpoint bound (D6)–(D7).
Lines 2, 3 (here `z.1`, `z.2`) share the point at `b`; `Z = P_{w,2} + λ D₃`.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace AK
open KT KT.FinDist

/-- The time on line 2 paired with time `g` on line 3 in formula (3). -/
def tf (w b lam g : ℚ) : ℚ := (w * (g - b) - lam * b) / (g - b - lam)

section
variable {α ω : Type} [DecidableEq α] [DecidableEq ω] {μ : FinDist α} {W : α → ω} {A D : α → ℝ}
  {φ : ℝ × ω → ℝ} (hφ : ∀ x ∈ μ.s, A x = φ (D x, W x))
include hφ

/-- `H(D₁, D₂) = 2h − x_b` for two lines sharing the point at `b`. -/
lemma two_HDD (b : ℚ) :
    (two μ W A D b).Hc (fun z => (D z.1, D z.2)) (fun z => W z.1) =
      2 * μ.Hc D W - μ.Hc (Pt A D b) W := by
  set τ := two μ W A D b with hτ
  have p0 : τ.Hc (fun z => (D z.1, D z.2)) (fun z => W z.1) =
      τ.Hc (fun z => (D z.1, D z.2)) (fun z => W z.2) :=
    τ.Hc_cond_congr (fun p => p) (fun p => p)
      (fun z hz => (two_mem μ W A D hz).2.2.1) (fun z hz => ((two_mem μ W A D hz).2.2.1).symm)
  have p2 : τ.Hc (fun z => (D z.1, D z.2)) (fun z => W z.2) =
      τ.Hc (fun z => (D z.2, D z.1)) (fun z => W z.2) :=
    τ.Hc_congr_of_det _ (fun p => p.1.swap) (fun p => p.1.swap) (fun _ _ => rfl) (fun _ _ => rfl)
  have p3 := τ.Hc_chain (fun z => D z.2) (fun z => D z.1) (fun z => W z.2)
  have p4 : τ.Hc (fun z => D z.2) (fun z => W z.2) = μ.Hc D W :=
    Hc_of_sameLaw (sameLaw_glue_snd (fun x => (D x, W x)))
  have p5 : τ.Hc (fun z => D z.1) (fun z => (W z.2, D z.2)) =
      τ.Hc (fun z => D z.1) (fun z => ((W z.1, Pt A D b z.1), D z.2)) :=
    τ.Hc_cond_congr (fun p => (p.1.1, p.2)) (fun p => ((p.1, φ (p.2, p.1) + (b : ℝ) * p.2), p.2))
      (fun z hz => by
        obtain ⟨-, -, h3, -⟩ := two_mem μ W A D hz
        simp only [h3])
      (fun z hz => by
        obtain ⟨-, h2, h3, h4⟩ := two_mem μ W A D hz
        simp only [h3, h4, pt_eq hφ h2])
  have p6 : τ.Hc (fun z => D z.1) (fun z => ((W z.1, Pt A D b z.1), D z.2)) =
      τ.Hc (fun z => D z.1) (fun z => (W z.1, Pt A D b z.1)) :=
    glue_markov1 (hfg := fun _ => rfl) D D
  have p7 : τ.Hc (fun z => D z.1) (fun z => (W z.1, Pt A D b z.1)) =
      μ.Hc D (fun x => (W x, Pt A D b x)) :=
    Hc_of_sameLaw (sameLaw_glue_fst (fun x => (D x, (W x, Pt A D b x))))
  have r1 := Hc_D_Pt hφ b
  rw [p0, p2, p3, p4, p5, p6, p7, r1]
  ring

/-- Given `Z`, the reading at `g` on line 3 costs `H(P_{t(g),2}, P_{g,3}) − z`. -/
lemma cond_g (w b lam g : ℚ) (hg1 : g - b ≠ 0) (hg2 : g - b - lam ≠ 0) :
    (two μ W A D b).Hc (fun z => Pt A D g z.2)
        (fun z => (W z.1, Pt A D w z.1 + (lam : ℝ) * D z.2)) =
      (two μ W A D b).Hc (fun z => (Pt A D (tf w b lam g) z.1, Pt A D g z.2)) (fun z => W z.1) -
      (two μ W A D b).Hc (fun z => Pt A D w z.1 + (lam : ℝ) * D z.2) (fun z => W z.1) := by
  set τ := two μ W A D b with hτ
  set Z : α × α → ℝ := fun z => Pt A D w z.1 + (lam : ℝ) * D z.2 with hZ
  have h1' : (g : ℝ) - b ≠ 0 := by exact_mod_cast hg1
  have h2' : (g : ℝ) - b - lam ≠ 0 := by exact_mod_cast hg2
  set be : ℝ := (lam : ℝ) / ((g : ℝ) - b) with hbe
  set al : ℝ := ((g : ℝ) - b - lam) / ((g : ℝ) - b) with hal
  have hal0 : al ≠ 0 := div_ne_zero h2' h1'
  have key : ∀ z ∈ τ.s, Z z = al * Pt A D (tf w b lam g) z.1 + be * Pt A D g z.2 := by
    intro z hz
    obtain ⟨-, -, -, h4⟩ := two_mem μ W A D hz
    simp only [Pt] at h4
    have eA : A z.2 = A z.1 + (b : ℝ) * D z.1 - (b : ℝ) * D z.2 := by linarith
    simp only [hZ, Pt, tf, hal, hbe]
    rw [eA]; push_cast
    field_simp
    ring
  have c1 := τ.Hc_chain Z (fun z => Pt A D g z.2) (fun z => W z.1)
  have c2 : τ.Hc (fun z => (Z z, Pt A D g z.2)) (fun z => W z.1) =
      τ.Hc (fun z => (Pt A D (tf w b lam g) z.1, Pt A D g z.2)) (fun z => W z.1) :=
    τ.Hc_congr_of_det _ (fun p => (al * p.1.1 + be * p.1.2, p.1.2))
      (fun p => ((p.1.1 - be * p.1.2) / al, p.1.2))
      (fun z hz => by simp only [key z hz])
      (fun z hz => by
        simp only [key z hz]; refine Prod.ext ?_ rfl
        field_simp; ring)
  linarith

/-- (D7): from the three readings of line 3 under the same condition `(W, Z)`. -/
theorem mid_core (w b lam : ℚ) (hwb : w ≠ b) (hb0 : b ≠ 0) (hw0 : w ≠ 0) (hl0 : lam ≠ 0)
    (hlw : w + lam ≠ 0) (hlb : b + lam ≠ 0)
    (hm1 : b * (w + lam) / w / 2 - b ≠ 0) (hm2 : b * (w + lam) / w / 2 - b - lam ≠ 0)
    {X0 X1 Xm : ℝ}
    (h1 : (two μ W A D b).Hc (fun z => (Pt A D (tf w b lam 0) z.1, Pt A D 0 z.2))
      (fun z => W z.1) ≤ X0)
    (h2 : (two μ W A D b).Hc (fun z => (Pt A D (tf w b lam (b * (w + lam) / w)) z.1,
      Pt A D (b * (w + lam) / w) z.2)) (fun z => W z.1) ≤ X1)
    (h3 : (two μ W A D b).Hc (fun z => (Pt A D (tf w b lam (b * (w + lam) / w / 2)) z.1,
      Pt A D (b * (w + lam) / w / 2) z.2)) (fun z => W z.1) ≤ Xm) :
    2 * μ.Hc D W - μ.Hc (Pt A D b) W -
        (two μ W A D b).Hc (fun z => Pt A D w z.1 + (lam : ℝ) * D z.2) (fun z => W z.1) ≤
      (X0 - (two μ W A D b).Hc (fun z => Pt A D w z.1 + (lam : ℝ) * D z.2) (fun z => W z.1)) +
      (X1 - (two μ W A D b).Hc (fun z => Pt A D w z.1 + (lam : ℝ) * D z.2) (fun z => W z.1)) ∧
    12 * (2 * μ.Hc D W - μ.Hc (Pt A D b) W -
        (two μ W A D b).Hc (fun z => Pt A D w z.1 + (lam : ℝ) * D z.2) (fun z => W z.1)) ≤
      9 * ((X0 - (two μ W A D b).Hc (fun z => Pt A D w z.1 + (lam : ℝ) * D z.2) (fun z => W z.1)) +
        (X1 - (two μ W A D b).Hc (fun z => Pt A D w z.1 + (lam : ℝ) * D z.2) (fun z => W z.1))) +
      4 * (Xm - (two μ W A D b).Hc (fun z => Pt A D w z.1 + (lam : ℝ) * D z.2) (fun z => W z.1)) := by
  classical
  set τ := two μ W A D b with hτ
  set Z : α × α → ℝ := fun z => Pt A D w z.1 + (lam : ℝ) * D z.2 with hZ
  set z := τ.Hc Z (fun z => W z.1) with hzd
  set V : α × α → ω × ℝ := fun z => (W z.1, Z z) with hV
  set gs : ℚ := b * (w + lam) / w with hgs
  have hgs0 : gs ≠ 0 := by rw [hgs]; exact div_ne_zero (mul_ne_zero hb0 hlw) hw0
  have hg1 : gs - b ≠ 0 := by
    rw [hgs]; intro h; apply hl0
    have : b * (w + lam) / w - b = b * lam / w := by field_simp; ring
    rw [this] at h
    rcases mul_eq_zero.1 ((div_eq_zero_iff.1 h).resolve_right hw0) with h | h
    · exact absurd h hb0
    · exact h
  have hg2 : gs - b - lam ≠ 0 := by
    rw [hgs]; intro h
    have : b * (w + lam) / w - b - lam = lam * (b - w) / w := by field_simp; ring
    rw [this] at h
    rcases mul_eq_zero.1 ((div_eq_zero_iff.1 h).resolve_right hw0) with h | h
    · exact hl0 h
    · exact hwb (sub_eq_zero.1 h).symm
  have e0 := cond_g hφ w b lam 0 (by simpa using hb0) (by
    intro h; apply hlb; linarith)
  have e1 := cond_g hφ w b lam gs hg1 hg2
  have em := cond_g hφ w b lam (gs / 2) hm1 hm2
  set a : α × α → ℝ := fun z => Pt A D 0 z.2 with ha
  set bb : α × α → ℝ := fun z => Pt A D gs z.2 with hbb
  have hgs' : (gs : ℝ) ≠ 0 := by exact_mod_cast hgs0
  -- the joint price of the two readings
  have hab : τ.Hc (fun z => (a z, bb z)) V = 2 * μ.Hc D W - μ.Hc (Pt A D b) W - z := by
    have c1 := τ.Hc_chain Z (fun z => (a z, bb z)) (fun z => W z.1)
    have hwb' : (w : ℝ) - b ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hwb)
    have c2 : τ.Hc (fun z => (Z z, (a z, bb z))) (fun z => W z.1) =
        τ.Hc (fun z => (D z.1, D z.2)) (fun z => W z.1) :=
      τ.Hc_congr_of_det _
        (fun p => (φ (p.1.1, p.2) + (w : ℝ) * p.1.1 + (lam : ℝ) * p.1.2,
          (φ (p.1.2, p.2) + ((0 : ℚ) : ℝ) * p.1.2, φ (p.1.2, p.2) + (gs : ℝ) * p.1.2)))
        (fun p => let d2 := (p.1.2.2 - p.1.2.1) / (gs : ℝ)
          let Pb := p.1.2.1 + (b : ℝ) * d2
          let Pw := p.1.1 - (lam : ℝ) * d2
          ((Pw - Pb) / ((w : ℝ) - b), d2))
        (fun z hz => by
          obtain ⟨h1, h2, h3, -⟩ := two_mem μ W A D hz
          simp only [hZ, ha, hbb, pt_eq hφ h1, pt_eq hφ h2, h3])
        (fun z hz => by
          obtain ⟨-, -, -, h4⟩ := two_mem μ W A D hz
          simp only [Pt] at h4
          simp only [hZ, ha, hbb, Pt]
          have e2 : (A z.2 + (gs : ℝ) * D z.2 - (A z.2 + ((0 : ℚ) : ℝ) * D z.2)) / (gs : ℝ) =
              D z.2 := by field_simp; ring
          rw [e2]
          refine Prod.ext ?_ rfl
          simp only [Rat.cast_zero, zero_mul, add_zero] at *
          field_simp
          linarith)
    have c3 := two_HDD hφ (μ := μ) (W := W) b
    rw [← hτ] at c3
    have : τ.Hc (fun z => (a z, bb z)) V =
        τ.Hc (fun z => (a z, bb z)) (fun z => (W z.1, Z z)) := rfl
    linarith
  have hA : τ.Hc a V ≤ X0 - z := by
    have : τ.Hc a V = τ.Hc (fun z => Pt A D 0 z.2)
        (fun z => (W z.1, Pt A D w z.1 + (lam : ℝ) * D z.2)) := rfl
    rw [this]
    linarith [e0, h1]
  have hB : τ.Hc bb V ≤ X1 - z := by
    have : τ.Hc bb V = τ.Hc (fun z => Pt A D gs z.2)
        (fun z => (W z.1, Pt A D w z.1 + (lam : ℝ) * D z.2)) := rfl
    rw [this]; linarith
  have hS : τ.Hc (fun z => a z + bb z) V ≤ Xm - z := by
    have s1 : τ.Hc (fun z => a z + bb z) V = τ.Hc (fun z => Pt A D (gs / 2) z.2)
        (fun z => (W z.1, Pt A D w z.1 + (lam : ℝ) * D z.2)) :=
      τ.Hc_congr_of_det _ (fun p => 2 * p.1) (fun p => p.1 / 2)
        (fun z _ => by simp only [ha, hbb, Pt]; push_cast; ring)
        (fun z _ => by simp only [ha, hbb, Pt]; push_cast; ring)
    rw [s1]; linarith
  have hsub := τ.Hc_pair_le a bb V
  have hW2 := weighted_W2c τ V a bb
    (fun p => (φ (-p.1 / (gs : ℝ), p.2.1),
      φ (-p.1 / (gs : ℝ), p.2.1) + (gs : ℝ) * (-p.1 / (gs : ℝ))))
    (fun z hz => by
      obtain ⟨-, h2, h3, -⟩ := two_mem μ W A D hz
      have e : -(a z - bb z) / (gs : ℝ) = D z.2 := by
        simp only [ha, hbb, Pt]; push_cast; field_simp; ring
      simp only [hV]
      rw [e, h3, ← hφ _ h2]
      simp only [ha, hbb, Pt]; push_cast; ring_nf)
  constructor <;> linarith

end

end AK
