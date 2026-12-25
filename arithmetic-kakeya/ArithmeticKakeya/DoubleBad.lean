import ArithmeticKakeya.Stage

/-!
# Part VI §7: the excluded multipliers for the triple `(w; c, b)`.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK

/-- The four special times of (D6), as functions of the multiplier. -/
def gS (w b lam : ℚ) : ℚ := b * (w + lam) / w
def tS (w b lam : ℚ) : ℚ := b * (w + lam) / (b + lam)
def gM (w b lam : ℚ) : ℚ := gS w b lam / 2
def tM (w b lam : ℚ) : ℚ := b * w * (w + lam) / (b * w + lam * (2 * w - b))

/-- The exceptional values of the four times. -/
def excE (b : ℚ) (Jx : Finset ℚ) : Finset ℚ := insert 0 (insert b Jx)

/-- The excluded multipliers. -/
def badL (w b : ℚ) (Jx : Finset ℚ) : Finset ℚ :=
  ({0, -w, -b, w, -(b * w) / (2 * w - b)} : Finset ℚ) ∪
    (excE b Jx).image (fun v => v * w / b - w) ∪
    (excE b Jx).image (fun v => b * (v - w) / (b - v)) ∪
    (excE b Jx).image (fun v => 2 * v * w / b - w) ∪
    (excE b Jx).image (fun v => b * w * (v - w) / (b * w - v * (2 * w - b)))

lemma excE_card (b : ℚ) (Jx : Finset ℚ) : (excE b Jx).card ≤ Jx.card + 2 := by
  unfold excE
  have := Finset.card_insert_le 0 (insert b Jx)
  have := Finset.card_insert_le b Jx
  omega

lemma badL_card (w b : ℚ) (Jx : Finset ℚ) : (badL w b Jx).card ≤ 4 * Jx.card + 13 := by
  unfold badL
  have h0 : ({0, -w, -b, w, -(b * w) / (2 * w - b)} : Finset ℚ).card ≤ 5 := Finset.card_le_five
  have hE := excE_card b Jx
  have i1 := Finset.card_image_le (s := excE b Jx) (f := fun v => v * w / b - w)
  have i2 := Finset.card_image_le (s := excE b Jx) (f := fun v => b * (v - w) / (b - v))
  have i3 := Finset.card_image_le (s := excE b Jx) (f := fun v => 2 * v * w / b - w)
  have i4 := Finset.card_image_le (s := excE b Jx)
    (f := fun v => b * w * (v - w) / (b * w - v * (2 * w - b)))
  have u1 := Finset.card_union_le
    (({0, -w, -b, w, -(b * w) / (2 * w - b)} : Finset ℚ) ∪
      (excE b Jx).image (fun v => v * w / b - w) ∪
      (excE b Jx).image (fun v => b * (v - w) / (b - v)) ∪
      (excE b Jx).image (fun v => 2 * v * w / b - w))
    ((excE b Jx).image (fun v => b * w * (v - w) / (b * w - v * (2 * w - b))))
  have u2 := Finset.card_union_le
    (({0, -w, -b, w, -(b * w) / (2 * w - b)} : Finset ℚ) ∪
      (excE b Jx).image (fun v => v * w / b - w) ∪
      (excE b Jx).image (fun v => b * (v - w) / (b - v)))
    ((excE b Jx).image (fun v => 2 * v * w / b - w))
  have u3 := Finset.card_union_le
    (({0, -w, -b, w, -(b * w) / (2 * w - b)} : Finset ℚ) ∪
      (excE b Jx).image (fun v => v * w / b - w))
    ((excE b Jx).image (fun v => b * (v - w) / (b - v)))
  have u4 := Finset.card_union_le ({0, -w, -b, w, -(b * w) / (2 * w - b)} : Finset ℚ)
    ((excE b Jx).image (fun v => v * w / b - w))
  omega

structure BadOK (w b lam : ℚ) (Jx : Finset ℚ) : Prop where
  l0 : lam ≠ 0
  lw : w + lam ≠ 0
  lb : b + lam ≠ 0
  lw' : lam ≠ w
  lr : lam * (2 * w - b) ≠ -(b * w)
  g : gS w b lam ∉ excE b Jx
  t : tS w b lam ∉ excE b Jx
  gm : gM w b lam ∉ excE b Jx
  tm : tM w b lam ∉ excE b Jx

lemma badL_ok {w b lam : ℚ} {Jx : Finset ℚ} (hwb : w ≠ b) (hb0 : b ≠ 0) (hw0 : w ≠ 0)
    (h : lam ∉ badL w b Jx) : BadOK w b lam Jx := by
  unfold badL at h
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    not_or, not_exists, not_and] at h
  obtain ⟨⟨⟨⟨⟨h0, h1, h2, h3, h4⟩, i1⟩, i2⟩, i3⟩, i4⟩ := h
  have hl0 : lam ≠ 0 := h0
  have hlw : w + lam ≠ 0 := fun e => h1 (by linarith)
  have hlb : b + lam ≠ 0 := fun e => h2 (by linarith)
  have hlr : lam * (2 * w - b) ≠ -(b * w) := by
    intro e
    have h2w : 2 * w - b ≠ 0 := by
      intro e2; rw [e2, mul_zero] at e
      exact mul_ne_zero hb0 hw0 (by linarith)
    exact h4 (by rw [eq_div_iff h2w]; linarith)
  refine ⟨hl0, hlw, hlb, h3, hlr, ?_, ?_, ?_, ?_⟩
  · intro hv
    exact i1 _ hv (by unfold gS; field_simp; ring)
  · intro hv
    have hbv : b - tS w b lam ≠ 0 := by
      unfold tS; intro e
      have : b * (b + lam) - b * (w + lam) = 0 := by field_simp at e; linarith
      have : b * (b - w) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact hb0 h
      · exact hwb (by linarith)
    refine i2 _ hv ?_
    have e : tS w b lam * (b + lam) = b * (w + lam) := by unfold tS; field_simp
    field_simp
    linarith
  · intro hv
    exact i3 _ hv (by unfold gM gS; field_simp; ring)
  · intro hv
    have hden : b * w + lam * (2 * w - b) ≠ 0 := fun e => hlr (by linarith)
    have e : tM w b lam * (b * w + lam * (2 * w - b)) = b * w * (w + lam) := by
      unfold tM; rw [div_mul_cancel₀ _ hden]
    have hd2 : b * w - tM w b lam * (2 * w - b) ≠ 0 := by
      intro e2
      have : (b * w - tM w b lam * (2 * w - b)) * (b * w + lam * (2 * w - b)) =
          2 * b * w * w * (b - w) := by
        have : tM w b lam * (2 * w - b) * (b * w + lam * (2 * w - b)) =
            b * w * (w + lam) * (2 * w - b) := by rw [mul_right_comm, e]
        linear_combination (-1 : ℚ) * this
      rw [e2, zero_mul] at this
      have h' : b - w ≠ 0 := sub_ne_zero.2 (Ne.symm hwb)
      exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hb0) hw0) hw0) h')
        this.symm
    refine i4 _ hv ?_
    rw [div_eq_iff hd2]
    linear_combination e

/-- The identities `t(0) = t_*`, `t(g_*) = 0`, `t(g_*/2) = t_m`. -/
lemma tf_zero {w b lam : ℚ} (hlb : b + lam ≠ 0) : tf w b lam 0 = tS w b lam := by
  unfold tf tS
  have : (0 : ℚ) - b - lam = -(b + lam) := by ring
  rw [this, div_neg, ← neg_div]; congr 1; ring

lemma tf_gS {w b lam : ℚ} (hw0 : w ≠ 0) : tf w b lam (gS w b lam) = 0 := by
  unfold tf gS
  have : w * (b * (w + lam) / w - b) - lam * b = 0 := by field_simp; ring
  rw [this, zero_div]

lemma tf_gM {w b lam : ℚ} (hw0 : w ≠ 0) (hb0 : b ≠ 0) (hlr : lam * (2 * w - b) ≠ -(b * w)) :
    tf w b lam (gM w b lam) = tM w b lam := by
  unfold tf gM gS tM
  have hden : b * w + lam * (2 * w - b) ≠ 0 := fun e => hlr (by linarith)
  have h2 : b * (w + lam) / w / 2 - b - lam ≠ 0 := by
    intro e
    have : b * (w + lam) - 2 * w * b - 2 * w * lam = 0 := by field_simp at e; linarith
    exact hden (by linarith)
  rw [div_eq_div_iff h2 hden]
  field_simp
  ring

end AK
