import ArithmeticKakeya.Cross

/-!
# The weighted inequality (Part VII (W2)): `12 H(a,b) ≤ 9 H(a) + 9 H(b) + 4 H(a+b)`
when the difference `a − b` recovers `(a, b)`.

The coupling (conditional copies `c`, `d` and a redraw of `(a, b)` through `(a+b, c, d)`) is
Rahim Iqbal's; this file is our own formalisation of the argument in Part VII §2.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace AK
open KT KT.FinDist

section helpers
variable {α β γ δ : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq δ] (μ : FinDist α)

/-- Submodularity with a common function `M` of `X` and of `Y`. -/
lemma H_submod_det (X : α → β) (Y : α → γ) {M : α → δ} (FX : β → δ) (FY : γ → δ)
    (hX : ∀ x ∈ μ.s, M x = FX (X x)) (hY : ∀ x ∈ μ.s, M x = FY (Y x)) :
    μ.H (fun x => (X x, Y x)) + μ.H M ≤ μ.H X + μ.H Y := by
  have h := μ.H_submod X Y M
  have e1 : μ.H (fun x => (X x, Y x, M x)) = μ.H (fun x => (X x, Y x)) :=
    μ.H_eq_of_det (fun p => (p.1, p.2.1)) (fun p => (p.1, p.2, FX p.1)) (fun _ _ => rfl)
      (fun x hx => by rw [hX x hx])
  have e2 : μ.H (fun x => (X x, M x)) = μ.H X :=
    μ.H_eq_of_det (fun p => p.1) (fun p => (p, FX p)) (fun _ _ => rfl)
      (fun x hx => by rw [hX x hx])
  have e3 : μ.H (fun x => (Y x, M x)) = μ.H Y :=
    μ.H_eq_of_det (fun p => p.1) (fun p => (p, FY p)) (fun _ _ => rfl)
      (fun x hx => by rw [hY x hx])
  linarith

end helpers

section swap
variable {α γ δ : Type*} [DecidableEq γ] [DecidableEq δ] (μ : FinDist α) (f : α → γ)

/-- A self-glue is symmetric. -/
lemma glue_swap (Φ : α × α → δ) :
    SameLaw (glue μ μ f f (fun _ => rfl)) (fun z => Φ (z.2, z.1))
      (glue μ μ f f (fun _ => rfl)) Φ := by
  intro e
  rw [glue_mass, glue_mass, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  split_ifs with h1 h2 h2
  · rw [h1.1]; ring
  · exact absurd ⟨h1.1.symm, h1.2⟩ h2
  · exact absurd ⟨h2.1.symm, h2.2⟩ h1
  · rfl

end swap

section W2
variable {Ω : Type} [DecidableEq Ω] (μ : FinDist Ω) (a b : Ω → ℝ)

/-- Line `c`: a copy of `b` given `a`. -/
abbrev iq1 : FinDist (Ω × Ω) := glue μ μ a a (fun _ => rfl)
/-- Line `d`: a copy of `a` given `(b, c)`. -/
abbrev iq2 : FinDist ((Ω × Ω) × (Ω × Ω)) :=
  glue (iq1 μ a) (iq1 μ a) (fun p => (b p.1, b p.2)) (fun p => (b p.1, b p.2)) (fun _ => rfl)
/-- The redraw of `(a, b)` through `(a + b, c, d)`. -/
abbrev iqk (r : (Ω × Ω) × (Ω × Ω)) : ℝ × ℝ × ℝ := (a r.1.1 + b r.1.1, b r.1.2, a r.2.1)
abbrev iq3 : FinDist (((Ω × Ω) × (Ω × Ω)) × ((Ω × Ω) × (Ω × Ω))) :=
  glue (iq2 μ a b) (iq2 μ a b) (iqk a b) (iqk a b) (fun _ => rfl)

variable {μ a b}

lemma iq_supp {z : ((Ω × Ω) × (Ω × Ω)) × ((Ω × Ω) × (Ω × Ω))} (hz : z ∈ (iq3 μ a b).s) :
    (z.1.1.1 ∈ μ.s ∧ z.1.1.2 ∈ μ.s ∧ z.1.2.1 ∈ μ.s ∧ z.1.2.2 ∈ μ.s ∧
      z.2.1.1 ∈ μ.s ∧ z.2.1.2 ∈ μ.s ∧ z.2.2.1 ∈ μ.s ∧ z.2.2.2 ∈ μ.s) ∧
    (a z.1.1.1 = a z.1.1.2 ∧ a z.1.2.1 = a z.1.2.2 ∧ b z.1.1.1 = b z.1.2.1 ∧
      b z.1.1.2 = b z.1.2.2) ∧
    (a z.2.1.1 = a z.2.1.2 ∧ a z.2.2.1 = a z.2.2.2 ∧ b z.2.1.1 = b z.2.2.1 ∧
      b z.2.1.2 = b z.2.2.2) ∧
    (a z.1.1.1 + b z.1.1.1 = a z.2.1.1 + b z.2.1.1 ∧ b z.1.1.2 = b z.2.1.2 ∧
      a z.1.2.1 = a z.2.2.1) := by
  have h3 := (glue_mem_iff z).1 hz
  have hA := (glue_mem_iff z.1).1 h3.1
  have hB := (glue_mem_iff z.2).1 h3.2.1
  have hA1 := (glue_mem_iff z.1.1).1 hA.1
  have hA2 := (glue_mem_iff z.1.2).1 hA.2.1
  have hB1 := (glue_mem_iff z.2.1).1 hB.1
  have hB2 := (glue_mem_iff z.2.2).1 hB.2.1
  have k3 := h3.2.2
  have kA := hA.2.2
  have kB := hB.2.2
  simp only [Prod.mk.injEq] at k3 kA kB
  exact ⟨⟨hA1.1, hA1.2.1, hA2.1, hA2.2.1, hB1.1, hB1.2.1, hB2.1, hB2.2.1⟩,
    ⟨hA1.2.2, hA2.2.2, kA.1, kA.2⟩, ⟨hB1.2.2, hB2.2.2, kB.1, kB.2⟩, k3⟩

variable (μ a b)

/-! The eight leaves have the law `μ`. -/
lemma iq_l111 {δ : Type} [DecidableEq δ] (G : Ω → δ) :
    SameLaw (iq3 μ a b) (fun z => G z.1.1.1) μ G :=
  (sameLaw_glue_fst (hfg := fun _ => rfl) (fun r : (Ω × Ω) × (Ω × Ω) => G r.1.1)).trans
    ((sameLaw_glue_fst (hfg := fun _ => rfl) (fun p : Ω × Ω => G p.1)).trans
      (sameLaw_glue_fst (hfg := fun _ => rfl) G))
lemma iq_l112 {δ : Type} [DecidableEq δ] (G : Ω → δ) :
    SameLaw (iq3 μ a b) (fun z => G z.1.1.2) μ G :=
  (sameLaw_glue_fst (hfg := fun _ => rfl) (fun r : (Ω × Ω) × (Ω × Ω) => G r.1.2)).trans
    ((sameLaw_glue_fst (hfg := fun _ => rfl) (fun p : Ω × Ω => G p.2)).trans
      (sameLaw_glue_snd (hfg := fun _ => rfl) G))
lemma iq_l121 {δ : Type} [DecidableEq δ] (G : Ω → δ) :
    SameLaw (iq3 μ a b) (fun z => G z.1.2.1) μ G :=
  (sameLaw_glue_fst (hfg := fun _ => rfl) (fun r : (Ω × Ω) × (Ω × Ω) => G r.2.1)).trans
    ((sameLaw_glue_snd (hfg := fun _ => rfl) (fun p : Ω × Ω => G p.1)).trans
      (sameLaw_glue_fst (hfg := fun _ => rfl) G))
lemma iq_l212 {δ : Type} [DecidableEq δ] (G : Ω → δ) :
    SameLaw (iq3 μ a b) (fun z => G z.2.1.2) μ G :=
  (sameLaw_glue_snd (hfg := fun _ => rfl) (fun r : (Ω × Ω) × (Ω × Ω) => G r.1.2)).trans
    ((sameLaw_glue_fst (hfg := fun _ => rfl) (fun p : Ω × Ω => G p.2)).trans
      (sameLaw_glue_snd (hfg := fun _ => rfl) G))
lemma iq_l221 {δ : Type} [DecidableEq δ] (G : Ω → δ) :
    SameLaw (iq3 μ a b) (fun z => G z.2.2.1) μ G :=
  (sameLaw_glue_snd (hfg := fun _ => rfl) (fun r : (Ω × Ω) × (Ω × Ω) => G r.2.1)).trans
    ((sameLaw_glue_snd (hfg := fun _ => rfl) (fun p : Ω × Ω => G p.1)).trans
      (sameLaw_glue_fst (hfg := fun _ => rfl) G))
lemma iq_l122 {δ : Type} [DecidableEq δ] (G : Ω → δ) :
    SameLaw (iq3 μ a b) (fun z => G z.1.2.2) μ G :=
  (sameLaw_glue_fst (hfg := fun _ => rfl) (fun r : (Ω × Ω) × (Ω × Ω) => G r.2.2)).trans
    ((sameLaw_glue_snd (hfg := fun _ => rfl) (fun p : Ω × Ω => G p.2)).trans
      (sameLaw_glue_snd (hfg := fun _ => rfl) G))

end W2


section W2b
variable {Ω : Type} [DecidableEq Ω] (μ : FinDist Ω) (a b : Ω → ℝ)

lemma iq_E1 : (iq1 μ a).H (fun p => (a p.1, b p.1, b p.2)) =
    2 * μ.H (fun x => (a x, b x)) - μ.H a := by
  set ν := iq1 μ a
  have ci := glue_ci (μ := μ) (ν := μ) (f := a) (g := a) (hfg := fun _ => rfl)
    (fun x => (a x, b x)) b
  have e1 : ν.H (fun z => ((a z.1, b z.1), b z.2, a z.1)) = ν.H (fun p => (a p.1, b p.1, b p.2)) :=
    ν.H_eq_of_det (fun q => (q.1.1, q.1.2, q.2.1)) (fun q => ((q.1, q.2.1), q.2.2, q.1))
      (fun _ _ => rfl) (fun _ _ => rfl)
  have e2 : ν.H (fun z => a z.1) = μ.H a := (sameLaw_glue_fst (hfg := fun _ => rfl) a).H_eq
  have e3 : ν.H (fun z => ((a z.1, b z.1), a z.1)) = μ.H (fun x => (a x, b x)) := by
    rw [ν.H_eq_of_det (Y := fun z => (a z.1, b z.1)) (fun q => q.1) (fun q => (q, q.1))
      (fun _ _ => rfl) (fun _ _ => rfl)]
    exact (sameLaw_glue_fst (hfg := fun _ => rfl) (fun x => (a x, b x))).H_eq
  have e4 : ν.H (fun z => (b z.2, a z.1)) = μ.H (fun x => (a x, b x)) := by
    rw [ν.H_congr (X' := fun z => (b z.2, a z.2)) (fun z hz => by rw [glue_key hz])]
    rw [(sameLaw_glue_snd (hfg := fun _ => rfl) (fun x => (b x, a x))).H_eq]
    exact μ.H_swap b a
  linarith

lemma iq_E2 : (iq2 μ a b).H (fun r => (a r.1.1, b r.1.1, b r.1.2, a r.2.1)) =
    2 * (iq1 μ a).H (fun p => (a p.1, b p.1, b p.2)) - (iq1 μ a).H (fun p => (b p.1, b p.2)) := by
  set ν := iq2 μ a b
  have ci := glue_ci (μ := iq1 μ a) (ν := iq1 μ a) (f := fun p => (b p.1, b p.2))
    (g := fun p => (b p.1, b p.2)) (hfg := fun _ => rfl)
    (fun p => (a p.1, b p.1, b p.2)) (fun p => a p.1)
  have e1 : ν.H (fun r => ((a r.1.1, b r.1.1, b r.1.2), a r.2.1, (b r.1.1, b r.1.2))) =
      ν.H (fun r => (a r.1.1, b r.1.1, b r.1.2, a r.2.1)) :=
    ν.H_eq_of_det (fun q => (q.1.1, q.1.2.1, q.1.2.2, q.2.1))
      (fun q => ((q.1, q.2.1, q.2.2.1), q.2.2.2, (q.2.1, q.2.2.1))) (fun _ _ => rfl) (fun _ _ => rfl)
  have e2 : ν.H (fun r => (b r.1.1, b r.1.2)) = (iq1 μ a).H (fun p => (b p.1, b p.2)) :=
    (sameLaw_glue_fst (hfg := fun _ => rfl) (fun p : Ω × Ω => (b p.1, b p.2))).H_eq
  have e3 : ν.H (fun r => ((a r.1.1, b r.1.1, b r.1.2), (b r.1.1, b r.1.2))) =
      (iq1 μ a).H (fun p => (a p.1, b p.1, b p.2)) := by
    rw [ν.H_eq_of_det (Y := fun r => (a r.1.1, b r.1.1, b r.1.2)) (fun q => q.1)
      (fun q => (q, (q.2.1, q.2.2))) (fun _ _ => rfl) (fun _ _ => rfl)]
    exact (sameLaw_glue_fst (hfg := fun _ => rfl) (fun p : Ω × Ω => (a p.1, b p.1, b p.2))).H_eq
  have e4 : ν.H (fun r => (a r.2.1, (b r.1.1, b r.1.2))) =
      (iq1 μ a).H (fun p => (a p.1, b p.1, b p.2)) := by
    rw [ν.H_congr (X' := fun r => (a r.2.1, (b r.2.1, b r.2.2))) (fun r hr => by
      have := glue_key hr; rw [this])]
    rw [(sameLaw_glue_snd (hfg := fun _ => rfl)
      (fun p : Ω × Ω => (a p.1, (b p.1, b p.2)))).H_eq]
  linarith

lemma iq_E3 : (iq3 μ a b).H (fun z => (a z.1.1.1, b z.1.1.1, b z.1.1.2, a z.1.2.1,
      a z.2.1.1 - a z.1.1.1)) =
    2 * (iq2 μ a b).H (fun r => (a r.1.1, b r.1.1, b r.1.2, a r.2.1)) -
      (iq2 μ a b).H (iqk a b) := by
  set ν := iq3 μ a b
  have ci := glue_ci (μ := iq2 μ a b) (ν := iq2 μ a b) (f := iqk a b) (g := iqk a b)
    (hfg := fun _ => rfl) (fun r => (a r.1.1, b r.1.1, b r.1.2, a r.2.1)) (fun r => a r.1.1)
  have e1 : ν.H (fun z => ((a z.1.1.1, b z.1.1.1, b z.1.1.2, a z.1.2.1), a z.2.1.1,
      iqk a b z.1)) = ν.H (fun z => (a z.1.1.1, b z.1.1.1, b z.1.1.2, a z.1.2.1,
      a z.2.1.1 - a z.1.1.1)) :=
    ν.H_eq_of_det (fun q => (q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2, q.2.1 - q.1.1))
      (fun q => ((q.1, q.2.1, q.2.2.1, q.2.2.2.1), q.2.2.2.2 + q.1,
        (q.1 + q.2.1, q.2.2.1, q.2.2.2.1))) (fun _ _ => rfl)
      (fun z _ => by simp only [iqk]; ring_nf)
  have e2 : ν.H (fun z => iqk a b z.1) = (iq2 μ a b).H (iqk a b) :=
    (sameLaw_glue_fst (hfg := fun _ => rfl) (iqk a b)).H_eq
  have e3 : ν.H (fun z => ((a z.1.1.1, b z.1.1.1, b z.1.1.2, a z.1.2.1), iqk a b z.1)) =
      (iq2 μ a b).H (fun r => (a r.1.1, b r.1.1, b r.1.2, a r.2.1)) := by
    rw [ν.H_eq_of_det (Y := fun z => (a z.1.1.1, b z.1.1.1, b z.1.1.2, a z.1.2.1))
      (fun q => q.1) (fun q => (q, (q.1 + q.2.1, q.2.2.1, q.2.2.2))) (fun _ _ => rfl)
      (fun _ _ => rfl)]
    exact (sameLaw_glue_fst (hfg := fun _ => rfl)
      (fun r : (Ω × Ω) × (Ω × Ω) => (a r.1.1, b r.1.1, b r.1.2, a r.2.1))).H_eq
  have e4 : ν.H (fun z => (a z.2.1.1, iqk a b z.1)) =
      (iq2 μ a b).H (fun r => (a r.1.1, b r.1.1, b r.1.2, a r.2.1)) := by
    rw [ν.H_congr (X' := fun z => (a z.2.1.1, iqk a b z.2)) (fun z hz => by rw [glue_key hz])]
    rw [(sameLaw_glue_snd (hfg := fun _ => rfl)
      (fun r : (Ω × Ω) × (Ω × Ω) => (a r.1.1, iqk a b r))).H_eq]
    exact (iq2 μ a b).H_eq_of_det (fun q => (q.1, q.2.1 - q.1, q.2.2.1, q.2.2.2))
      (fun q => (q.1, q.1 + q.2.1, q.2.2.1, q.2.2.2)) (fun _ _ => by simp only [iqk]; ring_nf)
      (fun _ _ => rfl)
  linarith

end W2b


section W2c
variable {Ω : Type} [DecidableEq Ω] (μ : FinDist Ω) (a b : Ω → ℝ)

/-- **(W2)**, unconditional form. -/
theorem weighted_W2 (F : ℝ → ℝ × ℝ) (hrec : ∀ x ∈ μ.s, (a x, b x) = F (a x - b x)) :
    12 * μ.H (fun x => (a x, b x)) ≤ 9 * (μ.H a + μ.H b) + 4 * μ.H (fun x => a x + b x) := by
  set ν := iq3 μ a b with hν
  set h := μ.H (fun x => (a x, b x)) with hh
  set A := μ.H a with hA
  set B := μ.H b with hB
  set S := μ.H (fun x => a x + b x) with hS
  -- the five variables on `ν`
  set av : _ → ℝ := fun z : ((Ω × Ω) × (Ω × Ω)) × ((Ω × Ω) × (Ω × Ω)) => a z.1.1.1 with hav
  set bv : _ → ℝ := fun z : ((Ω × Ω) × (Ω × Ω)) × ((Ω × Ω) × (Ω × Ω)) => b z.1.1.1 with hbv
  set cv : _ → ℝ := fun z : ((Ω × Ω) × (Ω × Ω)) × ((Ω × Ω) × (Ω × Ω)) => b z.1.1.2 with hcv
  set dv : _ → ℝ := fun z : ((Ω × Ω) × (Ω × Ω)) × ((Ω × Ω) × (Ω × Ω)) => a z.1.2.1 with hdv
  set tv : _ → ℝ := fun z : ((Ω × Ω) × (Ω × Ω)) × ((Ω × Ω) × (Ω × Ω)) =>
    a z.2.1.1 - a z.1.1.1 with htv
  set F5 := ν.H (fun z => (av z, bv z, cv z, dv z, tv z)) with hF5
  have E1 := iq_E1 μ a b
  have E2 := iq_E2 μ a b
  have E3 := iq_E3 μ a b
  -- lower bound (W3)
  have hK : (iq1 μ a).H (fun p => (b p.1, b p.2)) ≤ 2 * B := by
    have := AK.H_pair_le (iq1 μ a) (fun p => b p.1) (fun p => b p.2)
    rw [(sameLaw_glue_fst (hfg := fun _ => rfl) b).H_eq,
      (sameLaw_glue_snd (hfg := fun _ => rfl) b).H_eq] at this
    linarith
  have hK3 : (iq2 μ a b).H (iqk a b) ≤ S + h := by
    have e : (iq2 μ a b).H (iqk a b) =
        (iq2 μ a b).H (fun r => (a r.1.1 + b r.1.1, (b r.1.2, a r.2.1))) := rfl
    have := AK.H_pair_le (iq2 μ a b) (fun r => a r.1.1 + b r.1.1) (fun r => (b r.1.2, a r.2.1))
    have e1 : (iq2 μ a b).H (fun r => a r.1.1 + b r.1.1) = S :=
      ((sameLaw_glue_fst (hfg := fun _ => rfl) (fun p : Ω × Ω => a p.1 + b p.1)).trans
        (sameLaw_glue_fst (hfg := fun _ => rfl) (fun x => a x + b x))).H_eq
    have e2 : (iq2 μ a b).H (fun r => (b r.1.2, a r.2.1)) = h := by
      rw [(iq2 μ a b).H_congr (X' := fun r => (b r.2.2, a r.2.2)) (fun r hr => by
        have k := glue_key hr
        have m2 := (glue_mem_iff r.2).1 ((glue_mem_iff r).1 hr).2.1
        simp only [Prod.mk.injEq] at k
        rw [k.2, m2.2.2])]
      rw [((sameLaw_glue_snd (hfg := fun _ => rfl) (fun p : Ω × Ω => (b p.2, a p.2))).trans
        (sameLaw_glue_snd (hfg := fun _ => rfl) (fun x => (b x, a x)))).H_eq]
      exact μ.H_swap b a
    linarith
  have hlow : 7 * h - 4 * (A + B) - S ≤ F5 := by
    rw [hF5]; simp only [hav, hbv, hcv, hdv, htv]; rw [E3, E2, E1]; linarith
  -- support facts
  have sp := fun z (hz : z ∈ ν.s) => iq_supp hz
  -- two pair laws used for recovery
  have rec7 : ∀ z ∈ ν.s, (dv z, bv z - tv z) = F ((dv z + tv z) - bv z) := fun z hz => by
    obtain ⟨⟨-, -, -, -, -, -, m7, -⟩, -, ⟨-, -, k7, -⟩, ⟨s1, -, s3⟩⟩ := sp z hz
    have e1 : dv z = a z.2.2.1 := by simp only [hdv]; exact s3
    have e2 : bv z - tv z = b z.2.2.1 := by simp only [hbv, htv]; rw [← k7]; linarith
    rw [e1, e2, hrec _ m7]; congr 1; rw [← e1, ← e2]; ring
  have rec6 : ∀ z ∈ ν.s, (av z + tv z, cv z) = F (av z - (cv z - tv z)) := fun z hz => by
    obtain ⟨⟨-, -, -, -, -, m6, -, -⟩, -, ⟨k5, -, -, -⟩, ⟨s1, s2, -⟩⟩ := sp z hz
    have e1 : av z + tv z = a z.2.1.2 := by simp only [hav, htv]; rw [← k5]; ring
    have e2 : cv z = b z.2.1.2 := by simp only [hcv]; exact s2
    rw [e1, e2, hrec _ m6]; congr 1; rw [← e1, ← e2]; ring
  -- marginal entropies on `ν`
  have hHd : ν.H dv = A := (iq_l121 μ a b a).H_eq
  have hHc : ν.H cv = B := (iq_l112 μ a b b).H_eq
  have hHb : ν.H bv = B := (iq_l111 μ a b b).H_eq
  have hHa : ν.H av = A := (iq_l111 μ a b a).H_eq
  have hcd : ν.H (fun z => (cv z, dv z)) = h := by
    rw [ν.H_congr (X' := fun z => (b z.1.2.2, a z.1.2.2)) (fun z hz => by
      obtain ⟨-, ⟨-, k2, -, k4⟩, -⟩ := sp z hz
      simp only [hcv, hdv, k2, k4])]
    rw [(iq_l122 μ a b (fun x => (b x, a x))).H_eq]; exact μ.H_swap b a
  have hS7 : ν.H (fun z => bv z + (dv z - tv z)) = S := by
    rw [ν.H_congr (X' := fun z => a z.2.2.1 + b z.2.2.1) (fun z hz => by
      obtain ⟨-, -, ⟨-, -, k7, -⟩, ⟨s1, -, s3⟩⟩ := sp z hz
      simp only [hbv, hdv, htv]; rw [s3, ← k7]; linarith)]
    exact (iq_l221 μ a b (fun x => a x + b x)).H_eq
  have hS6 : ν.H (fun z => av z + (cv z + tv z)) = S := by
    rw [ν.H_congr (X' := fun z => a z.2.1.2 + b z.2.1.2) (fun z hz => by
      obtain ⟨-, -, ⟨k5, -, -, -⟩, ⟨s1, s2, -⟩⟩ := sp z hz
      simp only [hav, hcv, htv]; rw [← s2, ← k5]; ring)]
    exact (iq_l212 μ a b (fun x => a x + b x)).H_eq
  -- first upper bound
  have u1 : F5 + ν.H (fun z => cv z + tv z) ≤
      ν.H (fun z => (bv z, cv z, dv z, tv z)) + ν.H (fun z => (av z, cv z + tv z)) := by
    have := H_submod_det ν (fun z => (bv z, cv z, dv z, tv z)) (fun z => (av z, cv z + tv z))
      (M := fun z => cv z + tv z) (fun q => q.2.1 + q.2.2.2) (fun q => q.2) (fun _ _ => rfl)
      (fun _ _ => rfl)
    have e : ν.H (fun z => ((bv z, cv z, dv z, tv z), (av z, cv z + tv z))) = F5 :=
      ν.H_eq_of_det (fun q => (q.2.1, q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2))
        (fun q => ((q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2), (q.1, q.2.2.1 + q.2.2.2.2)))
        (fun _ _ => rfl) (fun _ _ => rfl)
    linarith
  have u1a : ν.H (fun z => (av z, cv z + tv z)) ≤ A + S := by
    have e : ν.H (fun z => (av z, cv z + tv z)) = ν.H (fun z => (av z, av z + (cv z + tv z))) :=
      ν.H_eq_of_det (fun q => (q.1, q.1 + q.2)) (fun q => (q.1, q.2 - q.1)) (fun _ _ => rfl)
        (fun _ _ => by simp)
    rw [e]; have := AK.H_pair_le ν av (fun z => av z + (cv z + tv z)); linarith
  have u1b : ν.H (fun z => (bv z, cv z, dv z, tv z)) ≤ B + ν.H (fun z => dv z + tv z) + h - A := by
    have e : ν.H (fun z => (bv z, cv z, dv z, tv z)) =
        ν.H (fun z => ((bv z, dv z + tv z), (cv z, dv z))) :=
      ν.H_eq_of_det (fun q => ((q.1, q.2.2.1 + q.2.2.2), (q.2.1, q.2.2.1)))
        (fun q => (q.1.1, q.2.1, q.2.2, q.1.2 - q.2.2)) (fun _ _ => rfl) (fun _ _ => by simp)
    have := H_submod_det ν (fun z => (bv z, dv z + tv z)) (fun z => (cv z, dv z)) (M := dv)
      (fun q => (F (q.2 - q.1)).1) (fun q => q.2)
      (fun z hz => by rw [← rec7 z hz]) (fun _ _ => rfl)
    have := AK.H_pair_le ν bv (fun z => dv z + tv z)
    linarith
  -- second upper bound
  have u2 : F5 + ν.H (fun z => dv z - tv z) ≤
      ν.H (fun z => (av z, cv z, dv z, tv z)) + ν.H (fun z => (bv z, dv z - tv z)) := by
    have := H_submod_det ν (fun z => (av z, cv z, dv z, tv z)) (fun z => (bv z, dv z - tv z))
      (M := fun z => dv z - tv z) (fun q => q.2.2.1 - q.2.2.2) (fun q => q.2) (fun _ _ => rfl)
      (fun _ _ => rfl)
    have e : ν.H (fun z => ((av z, cv z, dv z, tv z), (bv z, dv z - tv z))) = F5 :=
      ν.H_eq_of_det (fun q => (q.1.1, q.2.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2))
        (fun q => ((q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2), (q.2.1, q.2.2.2.1 - q.2.2.2.2)))
        (fun _ _ => rfl) (fun _ _ => rfl)
    linarith
  have u2a : ν.H (fun z => (bv z, dv z - tv z)) ≤ B + S := by
    have e : ν.H (fun z => (bv z, dv z - tv z)) = ν.H (fun z => (bv z, bv z + (dv z - tv z))) :=
      ν.H_eq_of_det (fun q => (q.1, q.1 + q.2)) (fun q => (q.1, q.2 - q.1)) (fun _ _ => rfl)
        (fun _ _ => by simp)
    rw [e]; have := AK.H_pair_le ν bv (fun z => bv z + (dv z - tv z)); linarith
  have u2b : ν.H (fun z => (av z, cv z, dv z, tv z)) ≤ A + ν.H (fun z => cv z - tv z) + h - B := by
    have e : ν.H (fun z => (av z, cv z, dv z, tv z)) =
        ν.H (fun z => ((av z, cv z - tv z), (cv z, dv z))) :=
      ν.H_eq_of_det (fun q => ((q.1, q.2.1 - q.2.2.2), (q.2.1, q.2.2.1)))
        (fun q => (q.1.1, q.2.1, q.2.2, q.2.1 - q.1.2)) (fun _ _ => rfl) (fun _ _ => by simp)
    have := H_submod_det ν (fun z => (av z, cv z - tv z)) (fun z => (cv z, dv z)) (M := cv)
      (fun q => (F (q.1 - q.2)).2) (fun q => q.1)
      (fun z hz => by rw [← rec6 z hz]) (fun _ _ => rfl)
    have := AK.H_pair_le ν av (fun z => cv z - tv z)
    linarith
  -- the exchange of the two copies in the last draw
  have swc : ν.H (fun z => cv z + tv z) = ν.H (fun z => cv z - tv z) := by
    have hl := glue_swap (iq2 μ a b) (iqk a b)
      (fun z : ((Ω × Ω) × (Ω × Ω)) × ((Ω × Ω) × (Ω × Ω)) => b z.1.1.2 - (a z.2.1.1 - a z.1.1.1))
    rw [← hl.H_eq]
    refine ν.H_congr (fun z hz => ?_)
    obtain ⟨-, -, -, ⟨s1, s2, -⟩⟩ := sp z hz
    simp only [hcv, htv]; rw [s2]; ring
  have swd : ν.H (fun z => dv z + tv z) = ν.H (fun z => dv z - tv z) := by
    have hl := glue_swap (iq2 μ a b) (iqk a b)
      (fun z : ((Ω × Ω) × (Ω × Ω)) × ((Ω × Ω) × (Ω × Ω)) => a z.1.2.1 - (a z.2.1.1 - a z.1.1.1))
    rw [← hl.H_eq]
    refine ν.H_congr (fun z hz => ?_)
    obtain ⟨-, -, -, ⟨s1, -, s3⟩⟩ := sp z hz
    simp only [hdv, htv]; rw [s3]; ring
  linarith

end W2c


section fiber
variable {α β ω : Type*} [DecidableEq β] [DecidableEq ω] (μ : FinDist α)

/-- Entropy of `X` on the fiber `W = w` (zero off the support). -/
def fibH (X : α → β) (W : α → ω) (w : ω) : ℝ :=
  if h : 0 < ∑ x ∈ μ.s.filter (fun x => W x = w), μ.p x then
    (μ.restrict (fun x => W x = w) h).H X else 0

/-- Conditional entropy is the average of the fiber entropies. -/
lemma Hc_eq_fib (X : α → β) (W : α → ω) :
    μ.Hc X W = ∑ w ∈ μ.s.image W, μ.mass W w * fibH μ X W w := by
  rw [Hc_eq_dens]
  rw [← Finset.sum_fiberwise_of_maps_to (g := W) (t := μ.s.image W)
    (fun x hx => Finset.mem_image_of_mem W hx)]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hw
  have hpos : 0 < ∑ x ∈ μ.s.filter (fun x => W x = W x0), μ.p x := μ.mass_pos W hx0
  unfold fibH
  rw [dif_pos hpos, H_eq, mul_neg, Finset.mul_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxw : W x = W x0 := (Finset.mem_filter.1 hx).2
  have hm : μ.mass W (W x0) = ∑ x ∈ μ.s.filter (fun x => W x = W x0), μ.p x := rfl
  have hr : (μ.restrict (fun x => W x = W x0) hpos).mass X (X x) =
      μ.mass (fun y => (X y, W y)) (X x, W x) / μ.mass W (W x) := by
    rw [restrict_mass, hxw, hm]
    congr 1
    unfold mass
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y; simp only [Finset.mem_filter, Prod.mk.injEq]; tauto
  rw [hr]
  change μ.p x * -Real.log _ = -(μ.mass W (W x0) * ((μ.p x / μ.mass W (W x0)) * Real.log _))
  rw [hxw]
  have : μ.mass W (W x0) ≠ 0 := hpos.ne'
  field_simp

end fiber

section W2cond
variable {Ω ω : Type} [DecidableEq Ω] [DecidableEq ω] (μ : FinDist Ω)

/-- **(W2)** under a common condition `W`. -/
theorem weighted_W2c (W : Ω → ω) (a b : Ω → ℝ) (F : ℝ × ω → ℝ × ℝ)
    (hrec : ∀ x ∈ μ.s, (a x, b x) = F (a x - b x, W x)) :
    12 * μ.Hc (fun x => (a x, b x)) W ≤
      9 * (μ.Hc a W + μ.Hc b W) + 4 * μ.Hc (fun x => a x + b x) W := by
  rw [Hc_eq_fib, Hc_eq_fib μ a, Hc_eq_fib μ b, Hc_eq_fib μ (fun x => a x + b x),
    ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w hw => ?_
  obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hw
  have hpos : 0 < ∑ x ∈ μ.s.filter (fun x => W x = W x0), μ.p x := μ.mass_pos W hx0
  have hm0 : 0 ≤ μ.mass W (W x0) := (μ.mass_pos W hx0).le
  unfold fibH
  simp only [dif_pos hpos]
  have := weighted_W2 (μ.restrict (fun x => W x = W x0) hpos) a b (fun e => F (e, W x0))
    (fun x hx => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      rw [hrec x h1, h2])
  nlinarith [mul_le_mul_of_nonneg_left this hm0]

end W2cond


end AK
