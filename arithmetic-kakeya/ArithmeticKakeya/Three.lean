import ArithmeticKakeya.Glue

/-!
# The two- and three-sample couplings of the corner (Masumoto, MANUSCRIPT.md §2)

Sample 2 is drawn from the original law; samples 1 and 3 are drawn independently given
sample 2, sharing with it the values of `P_w` and `P_b` respectively (and the common
condition `W`).  In the Lean coupling the elements are `((x₁, x₂), x₃)`.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

section three
variable {α ω : Type*} [DecidableEq ω] (μ : FinDist α) (W : α → ω) (A D : α → ℝ)

/-- Two samples sharing `(W, P_w)`. -/
abbrev two (w : ℚ) : FinDist (α × α) :=
  glue μ μ (fun x => (W x, Pt A D w x)) (fun x => (W x, Pt A D w x)) (fun _ => rfl)

lemma two_mem {w : ℚ} {z : α × α} (hz : z ∈ (two μ W A D w).s) :
    z.1 ∈ μ.s ∧ z.2 ∈ μ.s ∧ W z.1 = W z.2 ∧ Pt A D w z.1 = Pt A D w z.2 := by
  have h1 := glue_mem hz
  have h2 := glue_key hz
  simp only [Prod.mk.injEq] at h2
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- Three samples: sample 3 shares `(W, P_b)` with sample 2. -/
abbrev three (w b : ℚ) : FinDist ((α × α) × α) :=
  glue (two μ W A D w) μ (fun z => (W z.2, Pt A D b z.2)) (fun x => (W x, Pt A D b x))
    (fun c => sameLaw_glue_snd (fun x => (W x, Pt A D b x)) c)

variable {μ W A D}

lemma three_mem {w b : ℚ} {ζ : (α × α) × α} (hζ : ζ ∈ (three μ W A D w b).s) :
    ζ.1.1 ∈ μ.s ∧ ζ.1.2 ∈ μ.s ∧ ζ.2 ∈ μ.s ∧ W ζ.1.1 = W ζ.1.2 ∧ W ζ.2 = W ζ.1.2 ∧
      Pt A D w ζ.1.1 = Pt A D w ζ.1.2 ∧ Pt A D b ζ.2 = Pt A D b ζ.1.2 := by
  have h1 := glue_mem hζ
  have h2 := glue_key hζ
  simp only [Prod.mk.injEq] at h2
  have h3 := two_mem μ W A D h1.1
  exact ⟨h3.1, h3.2.1, h1.2, h3.2.2.1, h2.1.symm, h3.2.2.2, h2.2.symm⟩

variable (μ W A D)

lemma law_s1 {w b : ℚ} {δ : Type*} [DecidableEq δ] (F : α → δ) :
    SameLaw (three μ W A D w b) (fun ζ => F ζ.1.1) μ F :=
  (sameLaw_glue_fst (fun z : α × α => F z.1)).trans (sameLaw_glue_fst F)

lemma law_s2 {w b : ℚ} {δ : Type*} [DecidableEq δ] (F : α → δ) :
    SameLaw (three μ W A D w b) (fun ζ => F ζ.1.2) μ F :=
  (sameLaw_glue_fst (fun z : α × α => F z.2)).trans (sameLaw_glue_snd F)

lemma law_s3 {w b : ℚ} {δ : Type*} [DecidableEq δ] (F : α → δ) :
    SameLaw (three μ W A D w b) (fun ζ => F ζ.2) μ F :=
  sameLaw_glue_snd F

lemma law_12 {w b : ℚ} {δ : Type*} [DecidableEq δ] (F : α × α → δ) :
    SameLaw (three μ W A D w b) (fun ζ => F ζ.1) (two μ W A D w) F :=
  sameLaw_glue_fst F

/-- The pair (sample 2, sample 3) has the law of `two b`. -/
lemma law_23 {w b : ℚ} {δ : Type*} [DecidableEq δ] [DecidableEq α] (F : α × α → δ) :
    SameLaw (three μ W A D w b) (fun ζ => F (ζ.1.2, ζ.2)) (two μ W A D b) F := by
  have key : SameLaw (three μ W A D w b)
      (fun ζ => ((ζ.1.2, (W ζ.1.2, Pt A D b ζ.1.2)), ζ.2))
      (two μ W A D b) (fun z => ((z.1, (W z.1, Pt A D b z.1)), z.2)) := by
    intro p
    obtain ⟨⟨a, c⟩, e⟩ := p
    have h1 := glue_mass_pair_key (μ := two μ W A D w) (ν := μ)
      (f := fun z => (W z.2, Pt A D b z.2)) (g := fun x => (W x, Pt A D b x))
      (hfg := fun c => sameLaw_glue_snd (fun x => (W x, Pt A D b x)) c)
      (fun z => z.2) id a e c
    have h2 := glue_mass_pair_key (μ := μ) (ν := μ)
      (f := fun x => (W x, Pt A D b x)) (g := fun x => (W x, Pt A D b x))
      (hfg := fun _ => rfl) id id a e c
    have h3 : (two μ W A D w).mass (fun z => (z.2, (W z.2, Pt A D b z.2))) (a, c) =
        μ.mass (fun x => (id x, (W x, Pt A D b x))) (a, c) :=
      sameLaw_glue_snd (fun x => (x, (W x, Pt A D b x))) (a, c)
    have h4 : (two μ W A D w).mass (fun z => (W z.2, Pt A D b z.2)) c =
        μ.mass (fun x => (W x, Pt A D b x)) c :=
      sameLaw_glue_snd (fun x => (W x, Pt A D b x)) c
    refine h1.trans ?_
    rw [h3, h4]
    exact h2.symm
  exact (key.comp (fun p => F (p.1.1, p.2)))

variable {μ W A D}

/-- Entropy facts of the three-sample coupling, all conditional on `W` of sample 2. -/
theorem three_facts {φ : ℝ × ω → ℝ} (hφ : ∀ x ∈ μ.s, A x = φ (D x, W x)) (w b : ℚ) :
    let ν := three μ W A D w b
    let W2 := fun ζ : (α × α) × α => W ζ.1.2
    ν.Hc (fun ζ => (D ζ.1.2, D ζ.2)) W2 = 2 * μ.Hc D W - μ.Hc (Pt A D b) W ∧
    ν.Hc (fun ζ => (D ζ.1.1, D ζ.1.2, D ζ.2)) W2 =
      3 * μ.Hc D W - μ.Hc (Pt A D w) W - μ.Hc (Pt A D b) W ∧
    ∀ c : ℚ, ν.Ic (fun ζ => Pt A D c ζ.1.1) (fun ζ => D ζ.2) W2 =
      ν.Ic (fun ζ => Pt A D c ζ.1.1) (fun ζ => Pt A D b ζ.1.2) W2 := by
  intro ν W2
  have mem := fun ζ (hζ : ζ ∈ ν.s) => three_mem hζ
  -- Pt b of a sample is a function of its D and W
  have pb : ∀ x ∈ μ.s, Pt A D b x = φ (D x, W x) + (b : ℝ) * D x := fun x hx => by
    simp only [Pt, hφ x hx]
  have pw : ∀ x ∈ μ.s, Pt A D w x = φ (D x, W x) + (w : ℝ) * D x := fun x hx => by
    simp only [Pt, hφ x hx]
  -- basic marginal entropies
  have HW : ν.H W2 = μ.H W := (law_s2 μ W A D W).H_eq
  have HD2 : ν.H (fun ζ => (D ζ.1.2, W2 ζ)) = μ.H (fun x => (D x, W x)) :=
    (law_s2 μ W A D (fun x => (D x, W x))).H_eq
  have HD3 : ν.H (fun ζ => (D ζ.2, W2 ζ)) = μ.H (fun x => (D x, W x)) := by
    rw [← (law_s3 μ W A D (w := w) (b := b) (fun x => (D x, W x))).H_eq]
    exact ν.H_congr (fun ζ hζ => by simp only [W2, (mem ζ hζ).2.2.2.2.1])
  have HD1 : ν.H (fun ζ => (D ζ.1.1, W2 ζ)) = μ.H (fun x => (D x, W x)) := by
    rw [← (law_s1 μ W A D (w := w) (b := b) (fun x => (D x, W x))).H_eq]
    exact ν.H_congr (fun ζ hζ => by simp only [W2, (mem ζ hζ).2.2.2.1])
  have Hkb : ν.H (fun ζ => (W ζ.1.2, Pt A D b ζ.1.2)) = μ.H (fun x => (Pt A D b x, W x)) := by
    rw [(law_s2 μ W A D (fun x => (W x, Pt A D b x))).H_eq]; exact μ.H_swap _ _
  -- (D3, key) ~ (D3, W2)
  have eD3k : ν.H (fun ζ => (D ζ.2, (W ζ.1.2, Pt A D b ζ.1.2))) = ν.H (fun ζ => (D ζ.2, W2 ζ)) :=
    ν.H_eq_of_det (X := fun ζ => (D ζ.2, (W ζ.1.2, Pt A D b ζ.1.2)))
      (Y := fun ζ => (D ζ.2, W2 ζ)) (fun p => (p.1, p.2.1))
      (fun p => (p.1, (p.2, φ (p.1, p.2) + (b : ℝ) * p.1))) (fun _ _ => rfl)
      (fun ζ hζ => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem ζ hζ
        simp only [W2, Prod.mk.injEq, true_and]
        rw [← h7, pb _ h3, h5])
  refine ⟨?_, ?_, ?_⟩
  · -- m2
    have ci := glue_ci (μ := two μ W A D w) (ν := μ) (f := fun z => (W z.2, Pt A D b z.2)) (g := fun x => (W x, Pt A D b x)) (hfg := fun c => sameLaw_glue_snd (fun x => (W x, Pt A D b x)) c) (fun z => D z.2) D
    have e1 : ν.H (fun ζ => (D ζ.1.2, D ζ.2, (W ζ.1.2, Pt A D b ζ.1.2))) =
        ν.H (fun ζ => ((D ζ.1.2, D ζ.2), W2 ζ)) :=
      ν.H_eq_of_det (X := fun ζ => (D ζ.1.2, D ζ.2, (W ζ.1.2, Pt A D b ζ.1.2)))
        (Y := fun ζ => ((D ζ.1.2, D ζ.2), W2 ζ)) (fun p => ((p.1, p.2.1), p.2.2.1))
        (fun p => (p.1.1, p.1.2, (p.2, φ (p.1.1, p.2) + (b : ℝ) * p.1.1))) (fun _ _ => rfl)
        (fun ζ hζ => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem ζ hζ
          simp only [W2, pb _ h2])
    have e2 : ν.H (fun ζ => (D ζ.1.2, (W ζ.1.2, Pt A D b ζ.1.2))) = ν.H (fun ζ => (D ζ.1.2, W2 ζ)) :=
      ν.H_eq_of_det (X := fun ζ => (D ζ.1.2, (W ζ.1.2, Pt A D b ζ.1.2)))
        (Y := fun ζ => (D ζ.1.2, W2 ζ)) (fun p => (p.1, p.2.1))
        (fun p => (p.1, (p.2, φ (p.1, p.2) + (b : ℝ) * p.1))) (fun _ _ => rfl)
        (fun ζ hζ => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem ζ hζ
          simp only [W2, pb _ h2])
    have hb : μ.Hc (Pt A D b) W = μ.H (fun x => (Pt A D b x, W x)) - μ.H W := rfl
    have hd : μ.Hc D W = μ.H (fun x => (D x, W x)) - μ.H W := rfl
    unfold FinDist.Hc
    try simp only at ci
    linarith
  · -- m3
    have ci := glue_ci (μ := two μ W A D w) (ν := μ) (f := fun z => (W z.2, Pt A D b z.2)) (g := fun x => (W x, Pt A D b x)) (hfg := fun c => sameLaw_glue_snd (fun x => (W x, Pt A D b x)) c) (fun z => (D z.1, D z.2)) D
    have ciA := glue_ci (μ := μ) (ν := μ) (f := fun x => (W x, Pt A D w x))
      (g := fun x => (W x, Pt A D w x)) (hfg := fun _ => rfl) D D
    -- move ciA to ν through the law of ζ.1
    have t1 : ν.H (fun ζ => (D ζ.1.1, D ζ.1.2, (W ζ.1.1, Pt A D w ζ.1.1))) =
        (two μ W A D w).H (fun z => (D z.1, D z.2, (W z.1, Pt A D w z.1))) :=
      (law_12 μ W A D (fun z => (D z.1, D z.2, (W z.1, Pt A D w z.1)))).H_eq
    have t2 : ν.H (fun ζ => (W ζ.1.1, Pt A D w ζ.1.1)) = μ.H (fun x => (W x, Pt A D w x)) :=
      (law_s1 μ W A D (fun x => (W x, Pt A D w x))).H_eq
    have t3 : ν.H (fun ζ => (D ζ.1.1, (W ζ.1.1, Pt A D w ζ.1.1))) =
        (two μ W A D w).H (fun z => (D z.1, (W z.1, Pt A D w z.1))) :=
      (law_12 μ W A D (fun z => (D z.1, (W z.1, Pt A D w z.1)))).H_eq
    have t4 : ν.H (fun ζ => (D ζ.1.2, (W ζ.1.1, Pt A D w ζ.1.1))) =
        (two μ W A D w).H (fun z => (D z.2, (W z.1, Pt A D w z.1))) :=
      (law_12 μ W A D (fun z => (D z.2, (W z.1, Pt A D w z.1)))).H_eq
    have t5 : (two μ W A D w).H (fun z => (W z.1, Pt A D w z.1)) = μ.H (fun x => (W x, Pt A D w x)) :=
      (sameLaw_glue_fst (fun x => (W x, Pt A D w x))).H_eq
    try simp only at ciA
    -- convert the pieces to (D_i, W2)
    have f1 : ν.H (fun ζ => (D ζ.1.1, D ζ.1.2, (W ζ.1.1, Pt A D w ζ.1.1))) =
        ν.H (fun ζ => ((D ζ.1.1, D ζ.1.2), W2 ζ)) :=
      ν.H_eq_of_det (X := fun ζ => (D ζ.1.1, D ζ.1.2, (W ζ.1.1, Pt A D w ζ.1.1)))
        (Y := fun ζ => ((D ζ.1.1, D ζ.1.2), W2 ζ)) (fun p => ((p.1, p.2.1), p.2.2.1))
        (fun p => (p.1.1, p.1.2, (p.2, φ (p.1.1, p.2) + (w : ℝ) * p.1.1)))
        (fun ζ hζ => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem ζ hζ
          simp only [W2, h4])
        (fun ζ hζ => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem ζ hζ
          simp only [W2, pw _ h1, h4])
    have f3 : ν.H (fun ζ => (D ζ.1.1, (W ζ.1.1, Pt A D w ζ.1.1))) = ν.H (fun ζ => (D ζ.1.1, W2 ζ)) :=
      ν.H_eq_of_det (X := fun ζ => (D ζ.1.1, (W ζ.1.1, Pt A D w ζ.1.1)))
        (Y := fun ζ => (D ζ.1.1, W2 ζ)) (fun p => (p.1, p.2.1))
        (fun p => (p.1, (p.2, φ (p.1, p.2) + (w : ℝ) * p.1)))
        (fun ζ hζ => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem ζ hζ
          simp only [W2, h4])
        (fun ζ hζ => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem ζ hζ
          simp only [W2, pw _ h1, h4])
    have f4 : ν.H (fun ζ => (D ζ.1.2, (W ζ.1.1, Pt A D w ζ.1.1))) = ν.H (fun ζ => (D ζ.1.2, W2 ζ)) :=
      ν.H_eq_of_det (X := fun ζ => (D ζ.1.2, (W ζ.1.1, Pt A D w ζ.1.1)))
        (Y := fun ζ => (D ζ.1.2, W2 ζ)) (fun p => (p.1, p.2.1))
        (fun p => (p.1, (p.2, φ (p.1, p.2) + (w : ℝ) * p.1)))
        (fun ζ hζ => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem ζ hζ
          simp only [W2, h4])
        (fun ζ hζ => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem ζ hζ
          simp only [W2, Prod.mk.injEq, true_and]
          rw [h6, pw _ h2, h4]; exact ⟨rfl, rfl⟩)
    have g1 : ν.H (fun ζ => ((D ζ.1.1, D ζ.1.2), D ζ.2, (W ζ.1.2, Pt A D b ζ.1.2))) =
        ν.H (fun ζ => ((D ζ.1.1, D ζ.1.2, D ζ.2), W2 ζ)) :=
      ν.H_eq_of_det (X := fun ζ => ((D ζ.1.1, D ζ.1.2), D ζ.2, (W ζ.1.2, Pt A D b ζ.1.2)))
        (Y := fun ζ => ((D ζ.1.1, D ζ.1.2, D ζ.2), W2 ζ))
        (fun p => ((p.1.1, p.1.2, p.2.1), p.2.2.1))
        (fun p => ((p.1.1, p.1.2.1), p.1.2.2, (p.2, φ (p.1.2.1, p.2) + (b : ℝ) * p.1.2.1)))
        (fun _ _ => rfl)
        (fun ζ hζ => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem ζ hζ
          simp only [W2, pb _ h2])
    have g2 : ν.H (fun ζ => ((D ζ.1.1, D ζ.1.2), (W ζ.1.2, Pt A D b ζ.1.2))) =
        ν.H (fun ζ => ((D ζ.1.1, D ζ.1.2), W2 ζ)) :=
      ν.H_eq_of_det (X := fun ζ => ((D ζ.1.1, D ζ.1.2), (W ζ.1.2, Pt A D b ζ.1.2)))
        (Y := fun ζ => ((D ζ.1.1, D ζ.1.2), W2 ζ)) (fun p => (p.1, p.2.1))
        (fun p => (p.1, (p.2, φ (p.1.2, p.2) + (b : ℝ) * p.1.2))) (fun _ _ => rfl)
        (fun ζ hζ => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem ζ hζ
          simp only [W2, pb _ h2])
    have hb : μ.Hc (Pt A D b) W = μ.H (fun x => (Pt A D b x, W x)) - μ.H W := rfl
    have hw : μ.Hc (Pt A D w) W = μ.H (fun x => (Pt A D w x, W x)) - μ.H W := rfl
    have hws : μ.H (fun x => (W x, Pt A D w x)) = μ.H (fun x => (Pt A D w x, W x)) := μ.H_swap _ _
    have hd : μ.Hc D W = μ.H (fun x => (D x, W x)) - μ.H W := rfl
    try simp only at ci
    unfold FinDist.Hc
    linarith
  · -- ell
    intro c
    have ci := glue_ci (μ := two μ W A D w) (ν := μ) (f := fun z => (W z.2, Pt A D b z.2)) (g := fun x => (W x, Pt A D b x)) (hfg := fun c => sameLaw_glue_snd (fun x => (W x, Pt A D b x)) c) (fun z => Pt A D c z.1) D
    try simp only at ci
    have e1 : ν.H (fun ζ => (Pt A D c ζ.1.1, D ζ.2, (W ζ.1.2, Pt A D b ζ.1.2))) =
        ν.H (fun ζ => ((Pt A D c ζ.1.1, D ζ.2), W2 ζ)) :=
      ν.H_eq_of_det (X := fun ζ => (Pt A D c ζ.1.1, D ζ.2, (W ζ.1.2, Pt A D b ζ.1.2)))
        (Y := fun ζ => ((Pt A D c ζ.1.1, D ζ.2), W2 ζ)) (fun p => ((p.1, p.2.1), p.2.2.1))
        (fun p => (p.1.1, p.1.2, (p.2, φ (p.1.2, p.2) + (b : ℝ) * p.1.2))) (fun _ _ => rfl)
        (fun ζ hζ => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem ζ hζ
          simp only [W2, Prod.mk.injEq, true_and]
          rw [← h7, pb _ h3, h5])
    have e2 : ν.H (fun ζ => (Pt A D c ζ.1.1, (W ζ.1.2, Pt A D b ζ.1.2))) =
        ν.H (fun ζ => ((Pt A D c ζ.1.1, Pt A D b ζ.1.2), W2 ζ)) :=
      ν.H_eq_of_det (X := fun ζ => (Pt A D c ζ.1.1, (W ζ.1.2, Pt A D b ζ.1.2)))
        (Y := fun ζ => ((Pt A D c ζ.1.1, Pt A D b ζ.1.2), W2 ζ)) (fun p => ((p.1, p.2.2), p.2.1))
        (fun p => (p.1.1, (p.2, p.1.2))) (fun _ _ => rfl) (fun _ _ => rfl)
    have e3 : ν.H (fun ζ => (W ζ.1.2, Pt A D b ζ.1.2)) = ν.H (fun ζ => (Pt A D b ζ.1.2, W2 ζ)) :=
      ν.H_swap _ _
    unfold FinDist.Ic FinDist.Hc
    linarith

end three

end AK
