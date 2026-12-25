import ArithmeticKakeya.RowMono
import ArithmeticKakeya.DoubleMain
import ArithmeticKakeya.Cross
import ArithmeticKakeya.PartD
import ArithmeticKakeya.Renew0
import ArithmeticKakeya.Renew2

/-!
# The certificate's instructions in its own coordinates

Rows are stored normalized: row 0 as `(l, c) = ((1+g)/f, 1/f)`, row 1 as `(j, i)`, row 2 as
`(t, f, r) = ((1+g)/f, 1/f, r/f)`. Each lemma below derives the output of one instruction from
the proved rule, with all numeric side conditions stated over `ℚ` (they are checked by `decide`).
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace AK
open KT KT.FinDist

attribute [local irreducible] Q

lemma ql {x y : ℚ} (h : x ≤ y) : (x : ℝ) ≤ y := by exact_mod_cast h
lemma qlt {x y : ℚ} (h : x < y) : (x : ℝ) < y := by exact_mod_cast h

/-- `Out` in the form `p h ≤ m`. -/
lemma Out.toP {n : ℕ} {a d p : ℝ} (h : Out n a d) (ha : 0 < a - 1) (hp : p * (a - 1) ≤ d) :
    Out n 2 p := by
  intro α ω _ μ W A D j m hg hc
  have h1 := h μ W A D j m hg hc
  have h0 := μ.Hc_nonneg D W
  have : p * μ.Hc D W * (a - 1) ≤ 1 * m * (a - 1) := by nlinarith
  have := le_of_mul_le_mul_right this ha
  linarith

/-! ### renew0 -/

def r0F (a d lam gam l c : ℚ) : ℚ :=
  (1 / c / (1 + 1 / c) * (1 / gam * a) + (1 / gam - (lam / gam - 1) - 1) * 0) /
    (1 / c / (1 + 1 / c) + (1 / gam - (lam / gam - 1) - 1))
def r0G (a d lam gam l c : ℚ) : ℚ :=
  (1 / c / (1 + 1 / c) * (1 / gam * d + (lam / gam - 1)) +
      (1 / gam - (lam / gam - 1) - 1) * (-(1 / c - (l / c - 1)) / (1 + 1 / c))) /
    (1 / c / (1 + 1 / c) + (1 / gam - (lam / gam - 1) - 1))

def okR0 (a d lam gam l c l' c' : ℚ) : Prop :=
  0 < 1 / gam - (lam / gam - 1) - 1 ∧ 0 ≤ 1 / gam ∧ 0 < 1 / c - (l / c - 1) - 1 ∧ 0 ≤ 1 / c ∧
    0 < r0F a d lam gam l c ∧ 0 < c' ∧ l' ≤ (1 + r0G a d lam gam l c) / r0F a d lam gam l c ∧
    1 / r0F a d lam gam l c ≤ c'
instance (a d lam gam l c l' c' : ℚ) : Decidable (okR0 a d lam gam l c l' c') := by
  unfold okR0; infer_instance

/-- Normalized row 0 from any row 0 with the right normalized values. -/
lemma Row0.norm {n : ℕ} {F G : ℝ} (h : Row0 n F G) (hF : 0 < F) {l' c' : ℚ} (hc' : (0 : ℝ) < c')
    (hl : (l' : ℝ) ≤ (1 + G) / F) (hc : 1 / F ≤ c') :
    Row0 n (1 / (c' : ℝ)) ((l' : ℝ) / c' - 1) := by
  refine h.lc hF (by positivity) ?_ ?_
  · rw [show (1 + ((l' : ℝ) / c' - 1)) / (1 / (c' : ℝ)) = l' by field_simp; ring]; exact hl
  · rw [one_div_one_div]; exact hc

lemma sound_renew0 {n : ℕ} {a d lam gam l c l' c' : ℚ} (hO : Obs n (a : ℝ) d)
    (hR : Row0 n (1 / (gam : ℝ)) ((lam : ℝ) / gam - 1)) (hRR : Row0 n (1 / (c : ℝ)) ((l : ℝ) / c - 1))
    (hok : okR0 a d lam gam l c l' c') : Row0 (n + 1) (1 / (c' : ℝ)) ((l' : ℝ) / c' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hok
  have r1 := qlt h1; have r2 := ql h2; have r3 := qlt h3; have r4 := ql h4
  push_cast at r1 r2 r3 r4
  have eF : ((r0F a d lam gam l c : ℚ) : ℝ) =
      ((1 / (c : ℝ)) / (1 + 1 / (c : ℝ)) * ((1 / (gam : ℝ)) * a) +
        (1 / (gam : ℝ) - ((lam : ℝ) / gam - 1) - 1) * 0) /
      ((1 / (c : ℝ)) / (1 + 1 / (c : ℝ)) + (1 / (gam : ℝ) - ((lam : ℝ) / gam - 1) - 1)) := by
    simp only [r0F]; push_cast; ring
  have eG : ((r0G a d lam gam l c : ℚ) : ℝ) =
      ((1 / (c : ℝ)) / (1 + 1 / (c : ℝ)) * ((1 / (gam : ℝ)) * d + ((lam : ℝ) / gam - 1)) +
        (1 / (gam : ℝ) - ((lam : ℝ) / gam - 1) - 1) *
          (-(1 / (c : ℝ) - ((l : ℝ) / c - 1)) / (1 + 1 / (c : ℝ)))) /
      ((1 / (c : ℝ)) / (1 + 1 / (c : ℝ)) + (1 / (gam : ℝ) - ((lam : ℝ) / gam - 1) - 1)) := by
    simp only [r0G]; push_cast; ring
  have hS : Row0 (n + 1) ((r0F a d lam gam l c : ℚ) : ℝ) ((r0G a d lam gam l c : ℚ) : ℝ) := by
    refine row0_stepG (fR := 1 / (c : ℝ)) (gR := (l : ℝ) / c - 1) hO hR hRR r1 r2 r3 r4 ?_ ?_
    · exact le_of_eq eF.symm
    · exact le_of_eq eG
  have r5 := qlt h5; have r6 := qlt h6; have r7 := ql h7; have r8 := ql h8
  push_cast at r6
  have g7 : (l' : ℝ) ≤ (1 + (r0G a d lam gam l c : ℝ)) / (r0F a d lam gam l c : ℝ) := by
    have : (((1 + r0G a d lam gam l c) / r0F a d lam gam l c : ℚ) : ℝ) =
        (1 + (r0G a d lam gam l c : ℝ)) / (r0F a d lam gam l c : ℝ) := by push_cast; ring
    rw [this] at r7; exact r7
  have g8 : 1 / (r0F a d lam gam l c : ℝ) ≤ c' := by
    have : ((1 / r0F a d lam gam l c : ℚ) : ℝ) = 1 / (r0F a d lam gam l c : ℝ) := by push_cast; ring
    rw [this] at r8; exact r8
  have g5 : (0 : ℝ) < (r0F a d lam gam l c : ℝ) := by exact_mod_cast h5
  exact @Row0.norm (n + 1) (r0F a d lam gam l c : ℝ) (r0G a d lam gam l c : ℝ) hS g5 l' c' r6 g7 g8


/-! ### normalizing rows 1 and 2 -/

lemma Row1.norm {n : ℕ} {F G : ℝ} (h : Row1 n F G) (hF : 0 < F) {j' i' : ℚ} (hi' : (0 : ℝ) < i')
    (hl : (j' : ℝ) ≤ (1 + G) / F) (hc : 1 / F ≤ i') :
    Row1 n (1 / (i' : ℝ)) ((j' : ℝ) / i' - 1) := by
  refine h.lc hF (by positivity) ?_ ?_
  · rw [show (1 + ((j' : ℝ) / i' - 1)) / (1 / (i' : ℝ)) = j' by field_simp; ring]; exact hl
  · rw [one_div_one_div]; exact hc

lemma Row2.norm {n : ℕ} {F G R : ℝ} (h : Row2 n F G R) (hF : 0 < F) {t' f' r' : ℚ}
    (hf' : (0 : ℝ) < f') (hl : (t' : ℝ) ≤ (1 + G) / F) (hc : 1 / F ≤ f') (hr : R / F ≤ r') :
    Row2 n (1 / (f' : ℝ)) ((t' : ℝ) / f' - 1) ((r' : ℝ) / f') := by
  refine h.lc hF (by positivity) ?_ ?_ ?_
  · rw [show (1 + ((t' : ℝ) / f' - 1)) / (1 / (f' : ℝ)) = t' by field_simp; ring]; exact hl
  · rw [one_div_one_div]; exact hc
  · rw [show ((r' : ℝ) / f') / (1 / (f' : ℝ)) = r' by field_simp]; exact hr

/-! ### renew1 -/

def r1F (a d f g f2 g2 r2 : ℚ) : ℚ :=
  (f2 / (1 + f2) * (f * a) + (f - g - 1) * (r2 / (1 + f2))) / (f2 / (1 + f2) + (f - g - 1))
def r1G (a d f g f2 g2 r2 : ℚ) : ℚ :=
  (f2 / (1 + f2) * (f * d + g) + (f - g - 1) * (-(f2 - g2) / (1 + f2))) /
    (f2 / (1 + f2) + (f - g - 1))

def okR1 (a d f g f2 g2 r2 j' i' : ℚ) : Prop :=
  0 < f - g - 1 ∧ 0 < f2 - g2 - 1 ∧ 0 ≤ f2 ∧ 0 < r1F a d f g f2 g2 r2 ∧ 0 < i' ∧
    j' ≤ (1 + r1G a d f g f2 g2 r2) / r1F a d f g f2 g2 r2 ∧ 1 / r1F a d f g f2 g2 r2 ≤ i'
instance (a d f g f2 g2 r2 j' i' : ℚ) : Decidable (okR1 a d f g f2 g2 r2 j' i') := by
  unfold okR1; infer_instance

lemma sound_renew1 {n : ℕ} {a d f g f2 g2 r2 j' i' : ℚ} (hO : Obs n (a : ℝ) d)
    (hR1 : Row1 n (f : ℝ) g) (hR2 : Row2 n (f2 : ℝ) g2 r2) (hok : okR1 a d f g f2 g2 r2 j' i') :
    Row1 (n + 1) (1 / (i' : ℝ)) ((j' : ℝ) / i' - 1) := by
  obtain ⟨h1, h2, h3, h5, h6, h7, h8⟩ := hok
  have r1 := qlt h1; have r2' := qlt h2; have r3 := ql h3
  push_cast at r1 r2' r3
  have eF : ((r1F a d f g f2 g2 r2 : ℚ) : ℝ) =
      ((f2 : ℝ) / (1 + f2) * (f * a) + (f - g - 1) * ((r2 : ℝ) / (1 + f2))) /
        ((f2 : ℝ) / (1 + f2) + (f - g - 1)) := by
    simp only [r1F]; push_cast; ring
  have eG : ((r1G a d f g f2 g2 r2 : ℚ) : ℝ) =
      ((f2 : ℝ) / (1 + f2) * (f * d + g) + (f - g - 1) * (-((f2 : ℝ) - g2) / (1 + f2))) /
        ((f2 : ℝ) / (1 + f2) + (f - g - 1)) := by
    simp only [r1G]; push_cast; ring
  have hS : Row1 (n + 1) ((r1F a d f g f2 g2 r2 : ℚ) : ℝ) ((r1G a d f g f2 g2 r2 : ℚ) : ℝ) := by
    refine row1_step (f2 := (f2 : ℝ)) (g2 := (g2 : ℝ)) (r2 := (r2 : ℝ)) hO hR1 hR2 r1 r2' r3 ?_ ?_
    · exact le_of_eq eF.symm
    · exact le_of_eq eG
  have r6 := qlt h6; have r7 := ql h7; have r8 := ql h8
  have g5 : (0 : ℝ) < (r1F a d f g f2 g2 r2 : ℝ) := by exact_mod_cast h5
  have g7 : (j' : ℝ) ≤ (1 + (r1G a d f g f2 g2 r2 : ℝ)) / (r1F a d f g f2 g2 r2 : ℝ) := by
    push_cast at r7; exact r7
  have g8 : 1 / (r1F a d f g f2 g2 r2 : ℝ) ≤ i' := by push_cast at r8; exact r8
  exact @Row1.norm (n + 1) _ _ hS g5 j' i' r6 g7 g8

/-! ### renew2 -/

def r2c1 (Ds E fR : ℚ) : ℚ := Ds * (fR / (1 + fR)) / ((Ds - E - 1) + fR / (1 + fR))
def r2F (a d Ds E f g r fR gR rR : ℚ) : ℚ :=
  (r2c1 Ds E fR * (f * a) + (f - g - 1) * 0) / (r2c1 Ds E fR + (f - g - 1))
def r2G (a d Ds E f g r fR gR rR : ℚ) : ℚ :=
  (r2c1 Ds E fR * (f * d + g) + (f - g - 1) * (((Ds - E - 1) * (-(fR - gR) / (1 + fR)) +
    fR / (1 + fR) * E) / ((Ds - E - 1) + fR / (1 + fR)))) / (r2c1 Ds E fR + (f - g - 1))
def r2R (a d Ds E f g r fR gR rR : ℚ) : ℚ :=
  (r2c1 Ds E fR * r + (f - g - 1) * (((Ds - E - 1) * (rR / (1 + fR)) + fR / (1 + fR) * Ds) /
    ((Ds - E - 1) + fR / (1 + fR)))) / (r2c1 Ds E fR + (f - g - 1))

def okR2 (a d Ds E f g r fR gR rR t' f' r' : ℚ) : Prop :=
  0 < f - g - 1 ∧ 0 < fR - gR - 1 ∧ 0 < Ds - E - 1 ∧ 0 ≤ f ∧ 0 ≤ fR ∧ 0 ≤ Ds ∧
    0 < r2F a d Ds E f g r fR gR rR ∧ 0 < f' ∧
    t' ≤ (1 + r2G a d Ds E f g r fR gR rR) / r2F a d Ds E f g r fR gR rR ∧
    1 / r2F a d Ds E f g r fR gR rR ≤ f' ∧
    r2R a d Ds E f g r fR gR rR / r2F a d Ds E f g r fR gR rR ≤ r'
instance (a d Ds E f g r fR gR rR t' f' r' : ℚ) :
    Decidable (okR2 a d Ds E f g r fR gR rR t' f' r') := by
  unfold okR2; infer_instance

lemma sound_renew2 {n : ℕ} {a d Ds E f g r fR gR rR t' f' r' : ℚ} (hO : Obs n (a : ℝ) d)
    (hR1 : Row1 n (Ds : ℝ) E) (hR2 : Row2 n (f : ℝ) g r) (hR2R : Row2 n (fR : ℝ) gR rR)
    (hok : okR2 a d Ds E f g r fR gR rR t' f' r') :
    Row2 (n + 1) (1 / (f' : ℝ)) ((t' : ℝ) / f' - 1) ((r' : ℝ) / f') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hok
  have r1 := qlt h1; have r2' := qlt h2; have r3 := qlt h3; have r4 := ql h4
  have r5 := ql h5; have r6 := ql h6
  push_cast at r1 r2' r3 r4 r5 r6
  have ec : ((r2c1 Ds E fR : ℚ) : ℝ) = (Ds : ℝ) * ((fR : ℝ) / (1 + fR)) /
      (((Ds : ℝ) - E - 1) + (fR : ℝ) / (1 + fR)) := by simp only [r2c1]; push_cast; ring
  have eF : ((r2F a d Ds E f g r fR gR rR : ℚ) : ℝ) =
      ((Ds : ℝ) * ((fR : ℝ) / (1 + fR)) / (((Ds : ℝ) - E - 1) + (fR : ℝ) / (1 + fR)) * (f * a) +
        ((f : ℝ) - g - 1) * 0) /
      ((Ds : ℝ) * ((fR : ℝ) / (1 + fR)) / (((Ds : ℝ) - E - 1) + (fR : ℝ) / (1 + fR)) +
        ((f : ℝ) - g - 1)) := by
    simp only [r2F]; push_cast; rw [ec]
  have eG : ((r2G a d Ds E f g r fR gR rR : ℚ) : ℝ) =
      ((Ds : ℝ) * ((fR : ℝ) / (1 + fR)) / (((Ds : ℝ) - E - 1) + (fR : ℝ) / (1 + fR)) *
          (f * d + g) + ((f : ℝ) - g - 1) * ((((Ds : ℝ) - E - 1) * (-((fR : ℝ) - gR) / (1 + fR)) +
            (fR : ℝ) / (1 + fR) * E) / (((Ds : ℝ) - E - 1) + (fR : ℝ) / (1 + fR)))) /
      ((Ds : ℝ) * ((fR : ℝ) / (1 + fR)) / (((Ds : ℝ) - E - 1) + (fR : ℝ) / (1 + fR)) +
        ((f : ℝ) - g - 1)) := by
    simp only [r2G]; push_cast; rw [ec]
  have eR : ((r2R a d Ds E f g r fR gR rR : ℚ) : ℝ) =
      ((Ds : ℝ) * ((fR : ℝ) / (1 + fR)) / (((Ds : ℝ) - E - 1) + (fR : ℝ) / (1 + fR)) * r +
          ((f : ℝ) - g - 1) * ((((Ds : ℝ) - E - 1) * ((rR : ℝ) / (1 + fR)) +
            (fR : ℝ) / (1 + fR) * Ds) / (((Ds : ℝ) - E - 1) + (fR : ℝ) / (1 + fR)))) /
      ((Ds : ℝ) * ((fR : ℝ) / (1 + fR)) / (((Ds : ℝ) - E - 1) + (fR : ℝ) / (1 + fR)) +
        ((f : ℝ) - g - 1)) := by
    simp only [r2R]; push_cast; rw [ec]
  have hS : Row2 (n + 1) ((r2F a d Ds E f g r fR gR rR : ℚ) : ℝ)
      ((r2G a d Ds E f g r fR gR rR : ℚ) : ℝ) ((r2R a d Ds E f g r fR gR rR : ℚ) : ℝ) := by
    refine row2_stepG (fR := (fR : ℝ)) (gR := (gR : ℝ)) (rR := (rR : ℝ)) hO hR1 hR2 hR2R
      r1 r2' r3 r4 r5 r6 ?_ ?_ ?_
    · exact le_of_eq eF.symm
    · exact le_of_eq eG
    · exact le_of_eq eR.symm
  have g7 : (0 : ℝ) < (r2F a d Ds E f g r fR gR rR : ℝ) := by exact_mod_cast h7
  have g8 := qlt h8
  have g9 : (t' : ℝ) ≤ (1 + (r2G a d Ds E f g r fR gR rR : ℝ)) / (r2F a d Ds E f g r fR gR rR : ℝ) := by
    have := ql h9; push_cast at this; exact this
  have g10 : 1 / (r2F a d Ds E f g r fR gR rR : ℝ) ≤ f' := by
    have := ql h10; push_cast at this; exact this
  have g11 : (r2R a d Ds E f g r fR gR rR : ℝ) / (r2F a d Ds E f g r fR gR rR : ℝ) ≤ r' := by
    have := ql h11; push_cast at this; exact this
  exact @Row2.norm (n + 1) _ _ _ hS g7 t' f' r' g8 g9 g10 g11


/-! ### sample rules by count -/

def KC (k : ℕ) : ℚ := if k = 16 then d16.Ks else if k = 6 then d6.Ks else KB k
def LC (k : ℕ) : ℚ := if k = 16 then d16.Ls else if k = 6 then d6.Ls else LB k

def okC (k : ℕ) : Prop :=
  k = 16 ∨ k = 6 ∨ (k ≠ 16 ∧ k ≠ 6 ∧ 2 ≤ k ∧ k ≤ 268 ∧ 1 ≤ KB k ∧ 2 * KB k ≤ LB k)
instance (k : ℕ) : Decidable (okC k) := by unfold okC; infer_instance

lemma sr_cast {A B : ℚ} {H : ℕ}
    (h : SampleRule ((A / B : ℚ) : ℝ) ((1 / B : ℚ) : ℝ) ((1 / B : ℚ) : ℝ) H) :
    SampleRule ((A : ℝ) / (B : ℝ)) (1 / (B : ℝ)) (1 / (B : ℝ)) H := by
  have e1 : ((A / B : ℚ) : ℝ) = (A : ℝ) / B := by push_cast; ring
  have e2 : ((1 / B : ℚ) : ℝ) = 1 / (B : ℝ) := by push_cast; ring
  rw [e1, e2] at h; assumption

lemma srC {k n : ℕ} (hk : okC k) (hn : 48 ≤ n) :
    SampleRule ((KC k : ℝ) / (LC k : ℝ)) (1 / (LC k : ℝ)) (1 / (LC k : ℝ)) (HsN n) := by
  rcases hk with h | h | ⟨hk16, hk6, h1, h2, h3, h4⟩
  · subst h
    have e1 : KC 16 = d16.Ks := by simp [KC]
    have e2 : LC 16 = d16.Ls := by simp [LC]
    rw [e1, e2]
    exact @sr_cast _ _ _ (@srN4 n hn)
  · subst h
    have e1 : KC 6 = d6.Ks := by simp [KC]
    have e2 : LC 6 = d6.Ls := by simp [LC]
    rw [e1, e2]
    exact @sr_cast _ _ _ (@srK4 n hn)
  · have e1 : KC k = KB k := by simp [KC, hk16, hk6]
    have e2 : LC k = LB k := by simp [LC, hk16, hk6]
    rw [e1, e2]
    exact @sr_cast _ _ _ (@srBasic n k hn h1 h2 h3 h4)

lemma KC_LC_pos {k : ℕ} (hk : okC k) : 0 < LC k := by
  rcases hk with h | h | ⟨hk16, hk6, h1, h2, h3, h4⟩
  · subst h
    have e2 : LC 16 = d16.Ls := by simp [LC]
    rw [e2]; decide +kernel
  · subst h
    have e2 : LC 6 = d6.Ls := by simp [LC]
    rw [e2]; decide +kernel
  · have e2 : LC k = LB k := by simp [LC, hk16, hk6]
    rw [e2]; linarith

/-! ### obs, beta -/

def okObs (z1 z2 j i a' d' : ℚ) : Prop :=
  0 ≤ j / i - 1 ∧ 0 < 1 / i - (j / i - 1) - 1 ∧
    1 + 1 / i + 2 * (j / i - 1) + 1 / i * z1 ≤ (a' - 1) * (1 / i - (j / i - 1) - 1) ∧
    d' * (1 / i - (j / i - 1) - 1) ≤ (1 / i - (j / i - 1) - 1) + (1 / i * z2 + 3 * (j / i - 1) + 2) ∧
    1 / i - (j / i - 1) ≤ 1 / i * (5 / 2) ∧ 6 * (1 / i - (j / i - 1) - 1) + 1 ≤ 1 / i * (5 / 2)
instance (z1 z2 j i a' d' : ℚ) : Decidable (okObs z1 z2 j i a' d') := by unfold okObs; infer_instance

lemma sound_obs {n : ℕ} {z1 z2 zb j i a' d' : ℚ} (hZ : ZC n (z1 : ℝ) z2 zb) (hzb : (0 : ℝ) ≤ zb)
    (hJ : Row1 n (1 / (i : ℝ)) ((j : ℝ) / i - 1)) (hok : okObs z1 z2 j i a' d') :
    (Obs (n + 4) (a' : ℝ) d' ∧ ClaimC (n + 4) (a' : ℝ) d') ∧ Out (n + 4) (a' : ℝ) d' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hok
  have r1 := ql h1; have r2 := qlt h2; have r3 := ql h3; have r4 := ql h4; have r5 := ql h5
  have r6 := ql h6
  push_cast at r1 r2 r3 r4 r5 r6
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact @obs_obsI n n (le_refl n) _ _ _ _ _ _ _ hZ hzb hJ r1 r2 r3 r4 r5
  · exact @claimC_obsI n n (le_refl n) _ _ _ _ _ _ _ hZ hzb hJ r1 r2 r3 r4 r6
  · exact @out_obsI n n (le_refl n) _ _ _ _ _ _ _ hZ hzb hJ r1 r2 r3 r4 r5

def bA (z1 j i : ℚ) : ℚ :=
  1 + (1 + 1 / i + 2 * (j / i - 1) + 1 / i * z1) / (1 / i - (j / i - 1) - 1)
def bD (z2 j i : ℚ) : ℚ :=
  1 + (1 / i * z2 + 3 * (j / i - 1) + 2) / (1 / i - (j / i - 1) - 1)

def okBeta (z1 z2 j i p : ℚ) : Prop :=
  okObs z1 z2 j i (bA z1 j i) (bD z2 j i) ∧ 0 < bA z1 j i - 1 ∧ p * (bA z1 j i - 1) ≤ bD z2 j i
instance (z1 z2 j i p : ℚ) : Decidable (okBeta z1 z2 j i p) := by unfold okBeta; infer_instance

lemma sound_beta {n : ℕ} {z1 z2 zb j i p : ℚ} (hZ : ZC n (z1 : ℝ) z2 zb) (hzb : (0 : ℝ) ≤ zb)
    (hJ : Row1 n (1 / (i : ℝ)) ((j : ℝ) / i - 1)) (hok : okBeta z1 z2 j i p) :
    Out (n + 4) 2 (p : ℝ) := by
  obtain ⟨h0, h1, h2⟩ := hok
  have hO : Out (n + 4) ((bA z1 j i : ℚ) : ℝ) ((bD z2 j i : ℚ) : ℝ) :=
    (@sound_obs n _ _ _ _ _ _ _ hZ hzb hJ h0).2
  have r1 := qlt h1; have r2 := ql h2
  push_cast at r1 r2
  exact @Out.toP (n + 4) _ _ _ hO r1 r2

/-! ### cross -/

def CrEq (a f z1 z2 zb an bn cn m h d : ℚ) : ℚ :=
  m + (z1 * m - z2 * h - zb * d) - (3 * h - 2 * m + d - (z1 * m - z2 * h - zb * d) +
    (an * (h + (z1 * m - z2 * h - zb * d) - (3 * h - 2 * m + d)) - bn * h + cn * (z1 * m - z2 * h - zb * d))) -
  a * ((3 * h - 2 * m + d) - (3 * h - 2 * m + d - (z1 * m - z2 * h - zb * d) +
    (an * (h + (z1 * m - z2 * h - zb * d) - (3 * h - 2 * m + d)) - bn * h + cn * (z1 * m - z2 * h - zb * d)))) -
  f * d

lemma CrEq_cast (a f z1 z2 zb an bn cn m h d : ℚ) :
    ((CrEq a f z1 z2 zb an bn cn m h d : ℚ) : ℝ) =
      CrE (a : ℝ) f z1 z2 zb an bn cn m h d := by
  simp only [CrEq, CrE]; push_cast; ring

def okCr (a f z1 z2 zb an bn cn a' f' : ℚ) : Prop :=
  a ≤ 1 ∧ 0 ≤ 1 - (1 - a) * an ∧ 0 ≤ (1 - a) * (1 - an - cn) ∧
    0 < CrEq a f z1 z2 zb an bn cn 1 0 0 ∧
    a' * CrEq a f z1 z2 zb an bn cn 1 0 0 ≤ -CrEq a f z1 z2 zb an bn cn 0 1 0 ∧
    f' * CrEq a f z1 z2 zb an bn cn 1 0 0 ≤ -CrEq a f z1 z2 zb an bn cn 0 0 1
instance (a f z1 z2 zb an bn cn a' f' : ℚ) : Decidable (okCr a f z1 z2 zb an bn cn a' f') := by
  unfold okCr; infer_instance

lemma sound_cross {n k : ℕ} (hn : 48 ≤ n) {a f z1 z2 zb a' f' : ℚ} (hD : DC n (a : ℝ) f)
    (hZ : ZC n (z1 : ℝ) z2 zb) (hzb : (0 : ℝ) ≤ zb) (hk : okC k)
    (hok : okCr a f z1 z2 zb (KC k / LC k) (1 / LC k) (1 / LC k) a' f') :
    DC (n + 4) (a' : ℝ) f' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hok
  have r1 := ql h1; have r2 := ql h2; have r3 := ql h3; have r4 := qlt h4
  have r5 := ql h5; have r6 := ql h6
  rw [CrEq_cast] at r4
  rw [Rat.cast_mul, CrEq_cast, Rat.cast_neg, CrEq_cast] at r5 r6
  push_cast at r1 r2 r3 r4 r5 r6
  exact @dc_cross n _ _ _ _ _ _ _ _ _ _ hD hZ (@srC k n hk hn) hzb r1 r2 r3 r4 r5 r6

/-! ### shift and retain -/

def ShEq (sm su sw aO dO an bn cn aD fD m0 h z db dw ρ q iR iT : ℚ) : ℚ :=
  aD * ((2 * h - (m0 - db) - z) - (iT + (dO / (aO - 1) * ((2 * h - (m0 - db) - z) + (h - (m0 - dw)) +
    (2 * h - (m0 - db) - z) - q) - (m0 + (2 * h - (m0 - db) - z) - q) + (1 - dO / (aO - 1)) *
    (((2 * h - (m0 - db) - z) + (h - (m0 - dw))) - ((sm * (2 * m0 - ρ - z) - su * (2 * h - (m0 - db) - z) +
      sw * (m0 - h + (m0 - dw))) - (2 * m0 - ρ - z) - 5 * q - iR) +
    (an * ((sm * (2 * m0 - ρ - z) - su * (2 * h - (m0 - db) - z) + sw * (m0 - h + (m0 - dw))) -
      (2 * m0 - ρ - z) - 5 * q - iR) - bn * ((2 * h - (m0 - db) - z) + (h - (m0 - dw))) +
      cn * ((2 * h - (m0 - db) - z) - q + ((sm * (2 * m0 - ρ - z) - su * (2 * h - (m0 - db) - z) +
        sw * (m0 - h + (m0 - dw))) - (2 * m0 - ρ - z) - 5 * q - iR))))))) +
  fD * ((sm * (2 * m0 - ρ - z) - su * (2 * h - (m0 - db) - z) + sw * (m0 - h + (m0 - dw))) -
    (2 * m0 - ρ - z) - q) -
  ((sm * (2 * m0 - ρ - z) - su * (2 * h - (m0 - db) - z) + sw * (m0 - h + (m0 - dw))) -
    (iT + (dO / (aO - 1) * ((2 * h - (m0 - db) - z) + (h - (m0 - dw)) + (2 * h - (m0 - db) - z) - q) -
      (m0 + (2 * h - (m0 - db) - z) - q) + (1 - dO / (aO - 1)) *
      (((2 * h - (m0 - db) - z) + (h - (m0 - dw))) - ((sm * (2 * m0 - ρ - z) - su * (2 * h - (m0 - db) - z) +
        sw * (m0 - h + (m0 - dw))) - (2 * m0 - ρ - z) - 5 * q - iR) +
      (an * ((sm * (2 * m0 - ρ - z) - su * (2 * h - (m0 - db) - z) + sw * (m0 - h + (m0 - dw))) -
        (2 * m0 - ρ - z) - 5 * q - iR) - bn * ((2 * h - (m0 - db) - z) + (h - (m0 - dw))) +
        cn * ((2 * h - (m0 - db) - z) - q + ((sm * (2 * m0 - ρ - z) - su * (2 * h - (m0 - db) - z) +
          sw * (m0 - h + (m0 - dw))) - (2 * m0 - ρ - z) - 5 * q - iR)))))))

lemma ShEq_cast (sm su sw aO dO an bn cn aD fD m0 h z db dw ρ q iR iT : ℚ) :
    ((ShEq sm su sw aO dO an bn cn aD fD m0 h z db dw ρ q iR iT : ℚ) : ℝ) =
      ShE (sm : ℝ) su sw aO dO an bn cn aD fD m0 h z db dw ρ q iR iT := by
  simp only [ShEq, ShE]; push_cast; ring

/-- The nine coefficient conditions of `lin9_solve`, and `0 ≤ p ≤ 1`, `0 ≤ zb'`. -/
def okSh (sm su sw p an bn cn aD fD z1' z2' zb' : ℚ) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ zb' ∧
  0 < ShEq sm su sw 2 p an bn cn aD fD 0 0 1 0 0 0 0 0 0 ∧
  0 ≤ ShEq sm su sw 2 p an bn cn aD fD 0 0 0 0 1 0 0 0 0 ∧
  0 ≤ ShEq sm su sw 2 p an bn cn aD fD 0 0 0 0 0 0 1 0 0 ∧
  0 ≤ ShEq sm su sw 2 p an bn cn aD fD 0 0 0 0 0 0 0 1 0 ∧
  0 ≤ ShEq sm su sw 2 p an bn cn aD fD 0 0 0 0 0 0 0 0 1 ∧
  5 / 2 * ShEq sm su sw 2 p an bn cn aD fD 0 0 1 0 0 0 0 0 0 ≤
    ShEq sm su sw 2 p an bn cn aD fD 0 0 0 0 0 1 0 0 0 ∧
  -ShEq sm su sw 2 p an bn cn aD fD 1 0 0 0 0 0 0 0 0 ≤
    z1' * ShEq sm su sw 2 p an bn cn aD fD 0 0 1 0 0 0 0 0 0 ∧
  z2' * ShEq sm su sw 2 p an bn cn aD fD 0 0 1 0 0 0 0 0 0 ≤
    ShEq sm su sw 2 p an bn cn aD fD 0 1 0 0 0 0 0 0 0 ∧
  zb' * ShEq sm su sw 2 p an bn cn aD fD 0 0 1 0 0 0 0 0 0 ≤
    ShEq sm su sw 2 p an bn cn aD fD 0 0 0 1 0 0 0 0 0
instance (sm su sw p an bn cn aD fD z1' z2' zb' : ℚ) :
    Decidable (okSh sm su sw p an bn cn aD fD z1' z2' zb') := by unfold okSh; infer_instance

lemma sound_shift {n k : ℕ} (hn : 48 ≤ n) {a d p aD fD z1' z2' zb' : ℚ}
    (hC : ClaimC n (a : ℝ) d) (hO : Out n 2 (p : ℝ)) (hD : DC n (aD : ℝ) fD) (hk : okC k)
    (hok : okSh a d 0 p (KC k / LC k) (1 / LC k) (1 / LC k) aD fD z1' z2' zb') :
    ZC (n + 4) (z1' : ℝ) z2' zb' ∧ (0 : ℝ) ≤ zb' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hok
  have r1 := ql h1; have r2 := ql h2; have r3 := ql h3; have r4 := qlt h4
  have r5 := ql h5; have r6 := ql h6; have r7 := ql h7; have r8 := ql h8
  have r9 := ql h9; have r10 := ql h10; have r11 := ql h11; have r12 := ql h12
  simp only [ShEq_cast, Rat.cast_mul, Rat.cast_neg] at r4 r5 r6 r7 r8 r9 r10 r11 r12
  push_cast at r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
  exact ⟨@zc_shift n hn _ _ _ _ _ _ _ _ _ _ _ hC hO hD (@srC k n hk hn) r1 r2 r4 r5 r6 r7 r8 r9 r10 r11 r12, r3⟩

def rkk (l c : ℚ) : ℚ := 1 / c - 1 - (l / c - 1)
def rsm (z1 l c : ℚ) : ℚ := (1 / c + 1 / c * z1 + 2 * (1 + (l / c - 1)) + rkk l c) / rkk l c
def rsu (z2 l c : ℚ) : ℚ := (rkk l c + (1 / c * z2 + 3 * (1 + (l / c - 1)))) / rkk l c
def rsw (l c : ℚ) : ℚ := 1 / rkk l c

def okRet (z1 z2 l c p an bn cn aD fD z1' z2' zb' : ℚ) : Prop :=
  0 ≤ 1 + (l / c - 1) ∧ 0 < rkk l c ∧ 6 * rkk l c ≤ 1 / c * (5 / 2) ∧
    1 / c + 1 / c * z1 + 2 * (1 + (l / c - 1)) + rkk l c ≤ rsm z1 l c * rkk l c ∧
    rsu z2 l c * rkk l c ≤ rkk l c + (1 / c * z2 + 3 * (1 + (l / c - 1))) ∧
    rsw l c * rkk l c = 1 ∧
    okSh (rsm z1 l c) (rsu z2 l c) (rsw l c) p an bn cn aD fD z1' z2' zb'
instance (z1 z2 l c p an bn cn aD fD z1' z2' zb' : ℚ) :
    Decidable (okRet z1 z2 l c p an bn cn aD fD z1' z2' zb') := by unfold okRet; infer_instance

lemma sound_retain {n k : ℕ} (hn : 48 ≤ n) {z1 z2 zb l c p aD fD z1' z2' zb' : ℚ}
    (hZ : ZC n (z1 : ℝ) z2 zb) (hzb : (0 : ℝ) ≤ zb) (hL : Row0 n (1 / (c : ℝ)) ((l : ℝ) / c - 1))
    (hO : Out n 2 (p : ℝ)) (hD : DC n (aD : ℝ) fD) (hk : okC k)
    (hok : okRet z1 z2 l c p (KC k / LC k) (1 / LC k) (1 / LC k) aD fD z1' z2' zb') :
    ZC (n + 4 + 4) (z1' : ℝ) z2' zb' ∧ (0 : ℝ) ≤ zb' := by
  obtain ⟨g1, g2, g3, g4, g5, g6, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hok
  have s1 := ql g1; have s2 := qlt g2; have s3 := ql g3; have s4 := ql g4; have s5 := ql g5
  have s6 : ((rsw l c * rkk l c : ℚ) : ℝ) = ((1 : ℚ) : ℝ) := by rw [g6]
  simp only [rkk] at s1 s2 s3 s4 s5 s6
  push_cast at s1 s2 s3 s4 s5 s6
  have ek : ((rkk l c : ℚ) : ℝ) = 1 / (c : ℝ) - 1 - ((l : ℝ) / c - 1) := by
    simp only [rkk]; push_cast; ring
  have hR := retC_step (le_refl n) hZ hzb hL (by simpa using s1) (by simpa [ek] using s2)
    (sm := (rsm z1 l c : ℝ)) (su := (rsu z2 l c : ℝ)) (sw := (rsw l c : ℝ))
    (by linarith [s4])
    (by linarith [s5])
    (by linarith [s6])
    (by linarith [s3])
  have r1 := ql h1; have r2 := ql h2; have r3 := ql h3; have r4 := qlt h4
  have r5 := ql h5; have r6 := ql h6; have r7 := ql h7; have r8 := ql h8
  have r9 := ql h9; have r10 := ql h10; have r11 := ql h11; have r12 := ql h12
  simp only [ShEq_cast, Rat.cast_mul, Rat.cast_neg] at r4 r5 r6 r7 r8 r9 r10 r11 r12
  push_cast at r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
  exact ⟨zc_retain (by omega) hR (hO.mono (by omega)) (hD.mono (by omega)) (srC hk (by omega))
    r1 r2 r4 r5 r6 r7 r8 r9 r10 r11 r12, r3⟩

end AK
