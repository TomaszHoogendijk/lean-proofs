import ArithmeticKakeya.ObsI

/-!
# The marked comparison (Part V (R2)): claim **D**
`m ≥ a h + f (m - b)` for a graph with point caps `m` and a separate cap `b ≤ m` at time `0`.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

/-- Claim **D** with entries `(a, f)` at level `n`. -/
def DC (n : ℕ) (a f : ℝ) : Prop :=
  ∀ {α ω : Type} [DecidableEq ω] (μ : FinDist α) (W : α → ω) (A D : α → ℝ) (j : ℕ) (m b : ℝ),
    IsGraph μ W A D → Cap μ W A D (Q n j) j m → μ.Hc (Pt A D 0) W ≤ b → b ≤ m →
    a * μ.Hc D W + f * (m - b) ≤ m

lemma DC.mono {n n' : ℕ} {a f : ℝ} (h : DC n a f) (hn : n ≤ n') : DC n' a f := by
  intro α ω _ μ W A D j m b hg hc hb hbm
  exact h μ W A D j m b hg (hc.mono_height (Q_le_level hn j)) hb hbm

lemma DC.coef {n : ℕ} {a f a' f' : ℝ} (h : DC n a f) (ha : a' ≤ a) (hf : f' ≤ f) :
    DC n a' f' := by
  intro α ω _ μ W A D j m b hg hc hb hbm
  have := h μ W A D j m b hg hc hb hbm
  have h0 : 0 ≤ μ.Hc D W := μ.Hc_nonneg _ _
  nlinarith [mul_le_mul_of_nonneg_right ha h0, mul_le_mul_of_nonneg_right hf (sub_nonneg.2 hbm)]

/-- **oldD**: the scalar estimate `p h ≤ m` gives `(p, 0)`. -/
lemma DC.of_out {n : ℕ} {p : ℝ} (h : Out n 2 p) : DC n p 0 := by
  intro α ω _ μ W A D j m b hg hc hb hbm
  have := h μ W A D j m hg hc
  linarith

/-! ### Translating time -/

section transl
variable {α ω : Type} [DecidableEq ω] {μ : FinDist α} {W : α → ω} {A D : α → ℝ}

lemma pt_pt (r t : ℚ) : Pt (Pt A D r) D t = Pt A D (r + t) := by
  funext x; simp only [Pt]; push_cast; ring

lemma IsGraph.translate (h : IsGraph μ W A D) (r : ℚ) : IsGraph μ W (Pt A D r) D := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨fun p => φ p + (r : ℝ) * p.1, fun x hx => by simp only [Pt]; rw [hφ x hx]⟩

lemma Cap.translate {P j : ℕ} {m : ℝ} (h : Cap μ W A D P j m) (r : ℚ) {R P' : ℕ}
    (hr : ht r ≤ R) (hP : 2 * R * P' ≤ P) : Cap μ W (Pt A D r) D P' j m := by
  classical
  obtain ⟨J, hJ, hc⟩ := h
  refine ⟨J.image (fun s => s - r), (Finset.card_image_le).trans hJ, fun t ht htJ => ?_⟩
  rw [pt_pt]
  refine hc _ (mem_Qset.2 ((ht_add_le hr (mem_Qset.1 ht)).trans hP)) ?_
  intro h'; exact htJ (Finset.mem_image.2 ⟨r + t, h', by ring⟩)

end transl

end AK
