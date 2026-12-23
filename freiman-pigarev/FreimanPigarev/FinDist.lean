import Mathlib

/-!
# Finite probability distributions and Shannon entropy

A self-contained finite entropy calculus (natural logarithm):
* `FinDist α`: a probability distribution with a finite support of positive-mass points;
* `mass μ X b`: the probability that the random variable `X` takes the value `b`;
* `H μ X`: the Shannon entropy of `X`;
* invariance of entropy under equality of laws and under mutual determination;
* submodularity (nonnegativity of conditional mutual information);
* the conditional gluing construction (conditionally independent coupling).
-/

open Finset Real

noncomputable section

set_option linter.unusedSectionVars false

namespace FP

/-- A finitely supported probability distribution, given with its support of
positive-mass points. -/
structure FinDist (α : Type*) where
  s : Finset α
  p : α → ℝ
  pos : ∀ x ∈ s, 0 < p x
  sum_one : ∑ x ∈ s, p x = 1

namespace FinDist

variable {α β γ δ ε : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq δ] [DecidableEq ε]

/-- `μ.mass X b` is the probability that `X = b`. -/
def mass (μ : FinDist α) (X : α → β) (b : β) : ℝ :=
  ∑ x ∈ μ.s.filter (fun x => X x = b), μ.p x

/-- Shannon entropy of a random variable (natural logarithm). -/
def H (μ : FinDist α) (X : α → β) : ℝ :=
  ∑ b ∈ μ.s.image X, negMulLog (μ.mass X b)

/-- Two random variables (possibly on different spaces) have the same law. -/
def SameLaw (μ : FinDist α) (X : α → β) (ν : FinDist γ) (Y : γ → β) : Prop :=
  ∀ b, μ.mass X b = ν.mass Y b

section basic

variable (μ : FinDist α)

lemma mass_nonneg (X : α → β) (b : β) : 0 ≤ μ.mass X b :=
  Finset.sum_nonneg fun x hx => (μ.pos x (Finset.mem_filter.1 hx).1).le

lemma mass_pos (X : α → β) {x : α} (hx : x ∈ μ.s) : 0 < μ.mass X (X x) :=
  Finset.sum_pos (fun y hy => μ.pos y (Finset.mem_filter.1 hy).1)
    ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩

lemma mass_le_one (X : α → β) (b : β) : μ.mass X b ≤ 1 := by
  rw [← μ.sum_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun x hx _ => (μ.pos x hx).le)

lemma mass_eq_zero (X : α → β) {b : β} (hb : b ∉ μ.s.image X) : μ.mass X b = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.mem_filter] at hx
  exact absurd (Finset.mem_image.2 ⟨x, hx.1, hx.2⟩) hb

lemma mem_image_of_mass_pos (X : α → β) {b : β} (hb : 0 < μ.mass X b) : b ∈ μ.s.image X := by
  by_contra h
  rw [μ.mass_eq_zero X h] at hb
  exact lt_irrefl _ hb

lemma mass_congr {X X' : α → β} (h : ∀ x ∈ μ.s, X x = X' x) (b : β) :
    μ.mass X b = μ.mass X' b := by
  unfold mass
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, e⟩; exact ⟨hx, (h x hx) ▸ e⟩
  · rintro ⟨hx, e⟩; exact ⟨hx, (h x hx).symm ▸ e⟩

/-- Expectation of a function of `X`, grouped by the values of `X`. -/
lemma sum_comp (X : α → β) (F : β → ℝ) :
    ∑ x ∈ μ.s, μ.p x * F (X x) = ∑ b ∈ μ.s.image X, μ.mass X b * F b := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem X hx)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mass, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]

lemma sum_mass (X : α → β) : ∑ b ∈ μ.s.image X, μ.mass X b = 1 := by
  have h := μ.sum_comp X (fun _ => 1)
  simp only [mul_one] at h
  rw [← h, μ.sum_one]

lemma s_nonempty : μ.s.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := μ.sum_one
  rw [h, Finset.sum_empty] at this
  exact zero_ne_one this

/-- Pushing `X` through `f`: the mass of `f ∘ X` is a sum of masses of `X`. -/
lemma mass_comp_of_subset (X : α → β) (f : β → δ) (d : δ) {T : Finset β}
    (hT : μ.s.image X ⊆ T) :
    μ.mass (fun x => f (X x)) d = ∑ b ∈ T.filter (fun b => f b = d), μ.mass X b := by
  unfold mass
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.s.filter (fun x => f (X x) = d))
    (t := T.filter (fun b => f b = d)) (g := X) ?_]
  · refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.filter_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, _, hxb⟩
      exact ⟨hx, hxb⟩
    · rintro ⟨hx, hxb⟩
      exact ⟨hx, by rw [hxb]; exact (Finset.mem_filter.1 hb).2, hxb⟩
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hT (Finset.mem_image_of_mem X hx.1), hx.2⟩

/-- Entropy in expectation form. -/
lemma H_eq (X : α → β) :
    μ.H X = -∑ x ∈ μ.s, μ.p x * Real.log (μ.mass X (X x)) := by
  rw [μ.sum_comp X (fun b => Real.log (μ.mass X b)), H, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Real.negMulLog]
  ring

lemma H_nonneg (X : α → β) : 0 ≤ μ.H X :=
  Finset.sum_nonneg fun b _ => Real.negMulLog_nonneg (μ.mass_nonneg X b) (μ.mass_le_one X b)

lemma sum_negMulLog_of_subset (X : α → β) {T : Finset β} (hT : μ.s.image X ⊆ T) :
    ∑ b ∈ T, negMulLog (μ.mass X b) = μ.H X := by
  symm
  apply Finset.sum_subset hT
  intro b _ hb
  rw [μ.mass_eq_zero X hb, Real.negMulLog_zero]

lemma mass_eq_of_det {X : α → β} {Y : α → γ} {F : β → γ} {G : γ → β}
    (hF : ∀ x ∈ μ.s, Y x = F (X x)) (hG : ∀ x ∈ μ.s, X x = G (Y x)) {x : α}
    (hx : x ∈ μ.s) : μ.mass X (X x) = μ.mass Y (Y x) := by
  unfold mass
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hy, h⟩
    exact ⟨hy, by rw [hF y hy, hF x hx, h]⟩
  · rintro ⟨hy, h⟩
    exact ⟨hy, by rw [hG y hy, hG x hx, h]⟩

/-- Mutually determined random variables have the same entropy. -/
lemma H_eq_of_det {X : α → β} {Y : α → γ} (F : β → γ) (G : γ → β)
    (hF : ∀ x ∈ μ.s, Y x = F (X x)) (hG : ∀ x ∈ μ.s, X x = G (Y x)) :
    μ.H X = μ.H Y := by
  rw [μ.H_eq X, μ.H_eq Y]
  congr 1
  exact Finset.sum_congr rfl fun x hx => by rw [μ.mass_eq_of_det hF hG hx]

lemma H_congr {X X' : α → β} (h : ∀ x ∈ μ.s, X x = X' x) : μ.H X = μ.H X' :=
  μ.H_eq_of_det id id (fun x hx => (h x hx).symm) (fun x hx => h x hx)

lemma H_const (c : β) : μ.H (fun _ => c) = 0 := by
  rw [μ.H_eq]
  have : ∀ x ∈ μ.s, μ.mass (fun _ => c) c = 1 := by
    intro x _
    unfold mass
    rw [Finset.filter_true_of_mem (fun _ _ => rfl)]
    exact μ.sum_one
  rw [Finset.sum_congr rfl fun x hx => by rw [this x hx, Real.log_one, mul_zero]]
  simp

/-- If the joint law factorises, the conditional mutual information vanishes. -/
lemma H_ci_of_factor (X : α → β) (Y : α → γ) (Z : α → δ)
    (h : ∀ x ∈ μ.s, μ.mass (fun x => (X x, Y x, Z x)) (X x, Y x, Z x) * μ.mass Z (Z x) =
      μ.mass (fun x => (X x, Z x)) (X x, Z x) * μ.mass (fun x => (Y x, Z x)) (Y x, Z x)) :
    μ.H (fun x => (X x, Y x, Z x)) + μ.H Z =
      μ.H (fun x => (X x, Z x)) + μ.H (fun x => (Y x, Z x)) := by
  rw [μ.H_eq (fun x => (X x, Y x, Z x)), μ.H_eq Z, μ.H_eq (fun x => (X x, Z x)),
    μ.H_eq (fun x => (Y x, Z x))]
  rw [← neg_add, ← neg_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  have h1 := μ.mass_pos (fun x => (X x, Y x, Z x)) hx
  have h2 := μ.mass_pos Z hx
  have h3 := μ.mass_pos (fun x => (X x, Z x)) hx
  have h4 := μ.mass_pos (fun x => (Y x, Z x)) hx
  rw [← mul_add, ← mul_add, ← Real.log_mul h1.ne' h2.ne', ← Real.log_mul h3.ne' h4.ne', h x hx]

lemma H_le_log_card (X : α → β) : μ.H X ≤ Real.log (μ.s.image X).card := by
  set T := μ.s.image X with hTdef
  have hTne : T.Nonempty := μ.s_nonempty.image X
  have hN : (0 : ℝ) < T.card := by exact_mod_cast hTne.card_pos
  have hm : ∀ b ∈ T, 0 < μ.mass X b := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
    exact μ.mass_pos X hx
  have key : ∀ b ∈ T, negMulLog (μ.mass X b) - μ.mass X b * Real.log T.card ≤
      1 / T.card - μ.mass X b := by
    intro b hb
    have hmb := hm b hb
    have hpos : 0 < 1 / (T.card * μ.mass X b) := by positivity
    have hl := Real.log_le_sub_one_of_pos hpos
    rw [one_div, Real.log_inv, Real.log_mul hN.ne' hmb.ne'] at hl
    rw [Real.negMulLog]
    have e : μ.mass X b * (T.card * μ.mass X b)⁻¹ = 1 / T.card := by
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left hl hmb.le]
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, μ.sum_mass X,
    μ.sum_negMulLog_of_subset X (subset_refl _)] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  rw [mul_one_div_cancel hN.ne'] at hsum
  linarith

lemma H_uniform (X : α → β) (hX : Set.InjOn X μ.s)
    (hp : ∀ x ∈ μ.s, μ.p x = 1 / μ.s.card) : μ.H X = Real.log μ.s.card := by
  rw [μ.H_eq]
  have hm : ∀ x ∈ μ.s, μ.mass X (X x) = 1 / μ.s.card := by
    intro x hx
    unfold mass
    have : μ.s.filter (fun y => X y = X x) = {x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, e⟩
        exact hX hy hx e
      · rintro rfl
        exact ⟨hx, rfl⟩
    rw [this, Finset.sum_singleton, hp x hx]
  rw [Finset.sum_congr rfl fun x hx => by rw [hm x hx, hp x hx]]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hN : (0 : ℝ) < μ.s.card := by exact_mod_cast μ.s_nonempty.card_pos
  rw [one_div, Real.log_inv]
  field_simp

end basic

section law

variable {α₂ α₃ : Type*} {μ : FinDist α} {ν : FinDist α₂} {ρ : FinDist α₃}

lemma SameLaw.refl' (μ : FinDist α) (X : α → β) : SameLaw μ X μ X := fun _ => rfl

lemma SameLaw.symm {X : α → β} {Y : α₂ → β} (h : SameLaw μ X ν Y) : SameLaw ν Y μ X :=
  fun b => (h b).symm

lemma SameLaw.trans {X : α → β} {Y : α₂ → β} {Z : α₃ → β} (h1 : SameLaw μ X ν Y)
    (h2 : SameLaw ν Y ρ Z) : SameLaw μ X ρ Z := fun b => (h1 b).trans (h2 b)

lemma SameLaw.H_eq {X : α → β} {Y : α₂ → β} (h : SameLaw μ X ν Y) : μ.H X = ν.H Y := by
  rw [← μ.sum_negMulLog_of_subset X (Finset.subset_union_left (s₂ := ν.s.image Y)),
    ← ν.sum_negMulLog_of_subset Y (Finset.subset_union_right (s₁ := μ.s.image X))]
  exact Finset.sum_congr rfl fun b _ => by rw [h b]

lemma SameLaw.comp {X : α → β} {Y : α₂ → β} (h : SameLaw μ X ν Y) (f : β → δ) :
    SameLaw μ (fun x => f (X x)) ν (fun y => f (Y y)) := by
  intro d
  rw [μ.mass_comp_of_subset X f d (Finset.subset_union_left (s₂ := ν.s.image Y)),
    ν.mass_comp_of_subset Y f d (Finset.subset_union_right (s₁ := μ.s.image X))]
  exact Finset.sum_congr rfl fun b _ => h b

lemma SameLaw.congr_left {X X' : α → β} {Y : α₂ → β} (h : SameLaw μ X ν Y)
    (h' : ∀ x ∈ μ.s, X' x = X x) : SameLaw μ X' ν Y :=
  fun b => (μ.mass_congr h' b).trans (h b)

lemma SameLaw.congr_right {X : α → β} {Y Y' : α₂ → β} (h : SameLaw μ X ν Y)
    (h' : ∀ y ∈ ν.s, Y' y = Y y) : SameLaw μ X ν Y' :=
  fun b => (h b).trans (ν.mass_congr h' b).symm

lemma SameLaw.mem {X : α → β} {Y : α₂ → β} (h : SameLaw μ X ν Y) {x : α} (hx : x ∈ μ.s) :
    X x ∈ ν.s.image Y := by
  apply ν.mem_image_of_mass_pos
  rw [← h]
  exact μ.mass_pos X hx

/-- A random variable with the law `ν` takes values in the support of `ν`. -/
lemma SameLaw.mem_id {X : α → α₂} [DecidableEq α₂] (h : SameLaw μ X ν id) {x : α} (hx : x ∈ μ.s) :
    X x ∈ ν.s := by
  have := h.mem hx
  simpa using this

end law

/-! ### Push-forward -/

/-- The law of `F` under `μ`, as a distribution. -/
def map (μ : FinDist α) (F : α → β) : FinDist β where
  s := μ.s.image F
  p := μ.mass F
  pos := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
    exact μ.mass_pos F hx
  sum_one := μ.sum_mass F

lemma map_s (μ : FinDist α) (F : α → β) : (μ.map F).s = μ.s.image F := rfl

lemma map_p (μ : FinDist α) (F : α → β) : (μ.map F).p = μ.mass F := rfl

lemma map_mem (μ : FinDist α) (F : α → β) {x : α} (hx : x ∈ μ.s) : F x ∈ (μ.map F).s :=
  Finset.mem_image_of_mem F hx

lemma map_mass (μ : FinDist α) (F : α → β) (X : β → δ) (d : δ) :
    (μ.map F).mass X d = μ.mass (fun x => X (F x)) d := by
  rw [μ.mass_comp_of_subset F X d (subset_refl _)]
  rfl

lemma sameLaw_map (μ : FinDist α) (F : α → β) (X : β → δ) :
    SameLaw (μ.map F) X μ (fun x => X (F x)) := fun d => map_mass μ F X d

lemma map_H (μ : FinDist α) (F : α → β) (X : β → δ) :
    (μ.map F).H X = μ.H (fun x => X (F x)) := (sameLaw_map μ F X).H_eq

/-! ### Conditional gluing -/

section glue

variable {α₂ : Type*} (μ : FinDist α) (ν : FinDist α₂) (f : α → γ) (g : α₂ → γ)
  (hfg : ∀ c, μ.mass f c = ν.mass g c)

/-- The conditionally independent coupling of `μ` and `ν` along `f = g`. -/
def glue : FinDist (α × α₂) where
  s := (μ.s ×ˢ ν.s).filter (fun z => f z.1 = g z.2)
  p z := μ.p z.1 * ν.p z.2 / μ.mass f (f z.1)
  pos := by
    intro z hz
    rw [Finset.mem_filter, Finset.mem_product] at hz
    exact div_pos (mul_pos (μ.pos _ hz.1.1) (ν.pos _ hz.1.2)) (μ.mass_pos f hz.1.1)
  sum_one := by
    rw [Finset.sum_filter, Finset.sum_product]
    have : ∀ x ∈ μ.s, ∑ y ∈ ν.s, (if f x = g y then μ.p x * ν.p y / μ.mass f (f x) else 0)
        = μ.p x := by
      intro x hx
      rw [← Finset.sum_filter, ← Finset.sum_div, ← Finset.mul_sum]
      have e : ∑ y ∈ ν.s.filter (fun y => f x = g y), ν.p y = μ.mass f (f x) := by
        rw [hfg]
        unfold mass
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext y
        simp only [Finset.mem_filter]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, h2.symm⟩
      rw [e, mul_div_assoc, div_self (μ.mass_pos f hx).ne', mul_one]
    rw [Finset.sum_congr rfl this, μ.sum_one]

variable {μ ν f g hfg}

lemma glue_key {z : α × α₂} (hz : z ∈ (glue μ ν f g hfg).s) : f z.1 = g z.2 :=
  (Finset.mem_filter.1 hz).2

lemma glue_mem {z : α × α₂} (hz : z ∈ (glue μ ν f g hfg).s) : z.1 ∈ μ.s ∧ z.2 ∈ ν.s :=
  Finset.mem_product.1 (Finset.mem_filter.1 hz).1

lemma glue_mass (Φ : α × α₂ → ε) (e : ε) :
    (glue μ ν f g hfg).mass Φ e =
      ∑ x ∈ μ.s, ∑ y ∈ ν.s,
        (if f x = g y ∧ Φ (x, y) = e then μ.p x * ν.p y / μ.mass f (f x) else 0) := by
  show ∑ z ∈ ((μ.s ×ˢ ν.s).filter (fun z => f z.1 = g z.2)).filter (fun z => Φ z = e),
    μ.p z.1 * ν.p z.2 / μ.mass f (f z.1) = _
  rw [Finset.filter_filter, Finset.sum_filter, Finset.sum_product]

lemma glue_mass_fst (X : α → δ) (d : δ) :
    (glue μ ν f g hfg).mass (fun z => X z.1) d = μ.mass X d := by
  rw [glue_mass, mass, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases hX : X x = d
  · simp only [hX, and_true, if_true]
    rw [← Finset.sum_filter, ← Finset.sum_div, ← Finset.mul_sum]
    have e : ∑ y ∈ ν.s.filter (fun y => f x = g y), ν.p y = μ.mass f (f x) := by
      rw [hfg]
      unfold mass
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y
      simp only [Finset.mem_filter]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, h2.symm⟩
    rw [e, mul_div_assoc, div_self (μ.mass_pos f hx).ne', mul_one]
  · simp [hX]

lemma glue_mass_snd (Y : α₂ → δ) (d : δ) :
    (glue μ ν f g hfg).mass (fun z => Y z.2) d = ν.mass Y d := by
  rw [glue_mass, Finset.sum_comm, mass, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hm : 0 < μ.mass f (g y) := by rw [hfg]; exact ν.mass_pos g hy
  by_cases hY : Y y = d
  · simp only [hY, and_true, if_true]
    have : ∀ x ∈ μ.s, (if f x = g y then μ.p x * ν.p y / μ.mass f (f x) else 0) =
        ν.p y / μ.mass f (g y) * (if f x = g y then μ.p x else 0) := by
      intro x _
      split_ifs with h
      · rw [h]; ring
      · simp
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, ← Finset.sum_filter]
    change ν.p y / μ.mass f (g y) * μ.mass f (g y) = ν.p y
    rw [div_mul_cancel₀ _ hm.ne']
  · simp [hY]

lemma sameLaw_glue_fst (X : α → δ) :
    SameLaw (glue μ ν f g hfg) (fun z => X z.1) μ X := fun d => glue_mass_fst X d

lemma sameLaw_glue_snd (Y : α₂ → δ) :
    SameLaw (glue μ ν f g hfg) (fun z => Y z.2) ν Y := fun d => glue_mass_snd Y d

/-- Mass of a pair (function of the first factor, function of the second factor). -/
lemma glue_mass_pair (φ : α → δ) (ψ : α₂ → ε) (a : δ) (b : ε) :
    (glue μ ν f g hfg).mass (fun z => (φ z.1, ψ z.2)) (a, b) =
      ∑ y ∈ ν.s, (if ψ y = b then
        ν.p y * μ.mass (fun x => (φ x, f x)) (a, g y) / μ.mass f (g y) else 0) := by
  rw [glue_mass, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  by_cases hψ : ψ y = b
  · simp only [hψ, if_true]
    unfold mass
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hf : f x = g y
    · by_cases hφ : φ x = a
      · simp only [hf, hφ, hψ, and_self, if_true]
        ring
      · simp [hφ]
    · simp [hf]
  · simp [hψ]

/-- Mass of a pair whose first component records the gluing key. -/
lemma glue_mass_pair_key (φ : α → δ) (ψ : α₂ → ε) (a : δ) (b : ε) (c : γ) :
    (glue μ ν f g hfg).mass (fun z => ((φ z.1, f z.1), ψ z.2)) ((a, c), b) =
      μ.mass (fun x => (φ x, f x)) (a, c) * ν.mass (fun y => (ψ y, g y)) (b, c) /
        μ.mass f c := by
  rw [glue_mass_pair (fun x => (φ x, f x)) ψ (a, c) b]
  have : ∀ y ∈ ν.s, (if ψ y = b then ν.p y * μ.mass (fun x => ((φ x, f x), f x)) ((a, c), g y) /
      μ.mass f (g y) else 0) = (if (ψ y, g y) = (b, c) then ν.p y else 0) *
        (μ.mass (fun x => (φ x, f x)) (a, c) / μ.mass f c) := by
    intro y _
    by_cases hψ : ψ y = b
    · by_cases hg : g y = c
      · simp only [hψ, hg, if_true]
        have e : μ.mass (fun x => ((φ x, f x), f x)) ((a, c), c) =
            μ.mass (fun x => (φ x, f x)) (a, c) := by
          unfold mass
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext x
          simp only [Finset.mem_filter, Prod.mk.injEq]
          tauto
        rw [e]
        ring
      · have e : μ.mass (fun x => ((φ x, f x), f x)) ((a, c), g y) = 0 := by
          unfold mass
          apply Finset.sum_eq_zero
          intro x hx
          simp only [Finset.mem_filter, Prod.mk.injEq] at hx
          exact absurd (hx.2.2.symm.trans hx.2.1.2) hg
        simp [hψ, hg, e]
    · have : (ψ y, g y) ≠ (b, c) := fun h => hψ (Prod.mk.inj h).1
      simp [hψ, this]
  rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← Finset.sum_filter]
  have e : ∑ y ∈ ν.s.filter (fun y => (ψ y, g y) = (b, c)), ν.p y =
      ν.mass (fun y => (ψ y, g y)) (b, c) := by
    rfl
  rw [e]
  ring

/-- Conditional independence of the two glued factors given the key. -/
theorem glue_ci (φ : α → δ) (ψ : α₂ → ε) :
    (glue μ ν f g hfg).H (fun z => (φ z.1, ψ z.2, f z.1)) + (glue μ ν f g hfg).H (fun z => f z.1)
      = (glue μ ν f g hfg).H (fun z => (φ z.1, f z.1)) +
        (glue μ ν f g hfg).H (fun z => (ψ z.2, f z.1)) := by
  apply FinDist.H_ci_of_factor (glue μ ν f g hfg) (fun z => φ z.1) (fun z => ψ z.2)
    (fun z => f z.1)
  intro z hz
  have hk := glue_key hz
  have hmem := glue_mem hz
  -- rewrite the triple through the pair whose first component records the key
  have e1 : (glue μ ν f g hfg).mass (fun z => (φ z.1, ψ z.2, f z.1)) (φ z.1, ψ z.2, f z.1) =
      (glue μ ν f g hfg).mass (fun z => ((φ z.1, f z.1), ψ z.2)) ((φ z.1, f z.1), ψ z.2) :=
    (glue μ ν f g hfg).mass_eq_of_det (F := fun t => ((t.1, t.2.2), t.2.1))
      (G := fun t => (t.1.1, t.2, t.1.2)) (fun _ _ => rfl) (fun _ _ => rfl) hz
  have e2 : (glue μ ν f g hfg).mass (fun z => f z.1) (f z.1) = μ.mass f (f z.1) :=
    glue_mass_fst f _
  have e3 : (glue μ ν f g hfg).mass (fun z => (φ z.1, f z.1)) (φ z.1, f z.1) =
      μ.mass (fun x => (φ x, f x)) (φ z.1, f z.1) := glue_mass_fst (fun x => (φ x, f x)) _
  have e4 : (glue μ ν f g hfg).mass (fun z => (ψ z.2, f z.1)) (ψ z.2, f z.1) =
      ν.mass (fun y => (ψ y, g y)) (ψ z.2, g z.2) := by
    rw [(glue μ ν f g hfg).mass_congr (X' := fun z => (ψ z.2, g z.2))
      (fun w hw => by rw [glue_key hw])]
    rw [hk]
    exact glue_mass_snd (fun y => (ψ y, g y)) _
  have hm : 0 < μ.mass f (f z.1) := μ.mass_pos f hmem.1
  rw [e1, e2, e3, e4, glue_mass_pair_key, ← hk]
  field_simp

end glue

/-! ### Submodularity -/

/-- The ratio appearing in the proof of submodularity. -/
def submodRatio (μ : FinDist α) (X : α → β) (Y : α → γ) (Z : α → δ) (t : β × γ × δ) : ℝ :=
  μ.mass (fun x => (X x, Z x)) (t.1, t.2.2) * μ.mass (fun x => (Y x, Z x)) (t.2.1, t.2.2) /
    (μ.mass (fun x => (X x, Y x, Z x)) t * μ.mass Z t.2.2)

lemma glue_p {μ : FinDist α} {ν : FinDist ε} {f : α → γ} {g : ε → γ}
    {hfg : ∀ c, μ.mass f c = ν.mass g c} (z : α × ε) :
    (glue μ ν f g hfg).p z = μ.p z.1 * ν.p z.2 / μ.mass f (f z.1) := rfl

lemma glue_mem_iff {μ : FinDist α} {ν : FinDist ε} {f : α → γ} {g : ε → γ}
    {hfg : ∀ c, μ.mass f c = ν.mass g c} (z : α × ε) :
    z ∈ (glue μ ν f g hfg).s ↔ z.1 ∈ μ.s ∧ z.2 ∈ ν.s ∧ f z.1 = g z.2 := by
  change z ∈ (μ.s ×ˢ ν.s).filter (fun z => f z.1 = g z.2) ↔ _
  rw [Finset.mem_filter, Finset.mem_product, and_assoc]

lemma submod_key (μ : FinDist α) (X : α → β) (Y : α → γ) (Z : α → δ) :
    ∑ x ∈ μ.s, μ.p x * submodRatio μ X Y Z (X x, Y x, Z x) ≤ 1 := by
  have hlaw : ∀ c, (μ.map (fun x => (X x, Z x))).mass Prod.snd c =
      (μ.map (fun x => (Y x, Z x))).mass Prod.snd c := by
    intro c
    rw [map_mass, map_mass]
  have hsc := μ.sum_comp (fun x => (X x, Y x, Z x)) (submodRatio μ X Y Z)
  rw [hsc]
  have hstep : ∀ t ∈ μ.s.image (fun x => (X x, Y x, Z x)),
      μ.mass (fun x => (X x, Y x, Z x)) t * submodRatio μ X Y Z t =
        (glue (μ.map (fun x => (X x, Z x))) (μ.map (fun x => (Y x, Z x))) Prod.snd Prod.snd
          hlaw).p ((t.1, t.2.2), (t.2.1, t.2.2)) := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
    have hpos := μ.mass_pos (fun x => (X x, Y x, Z x)) hx
    have hz : (μ.map (fun x => (X x, Z x))).mass Prod.snd (Z x) = μ.mass Z (Z x) := by
      rw [map_mass]
    rw [glue_p, map_p, map_p]
    simp only
    rw [hz, submodRatio]
    field_simp
  rw [Finset.sum_congr rfl hstep]
  rw [← Finset.sum_image (s := μ.s.image (fun x => (X x, Y x, Z x)))
    (g := fun t : β × γ × δ => ((t.1, t.2.2), (t.2.1, t.2.2)))
    (f := (glue (μ.map (fun x => (X x, Z x))) (μ.map (fun x => (Y x, Z x))) Prod.snd Prod.snd
          hlaw).p)]
  · rw [← (glue (μ.map (fun x => (X x, Z x))) (μ.map (fun x => (Y x, Z x))) Prod.snd Prod.snd
          hlaw).sum_one]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro w hw
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
      rw [glue_mem_iff]
      exact ⟨map_mem μ (fun x => (X x, Z x)) hx, map_mem μ (fun x => (Y x, Z x)) hx, rfl⟩
    · intro w hw _
      exact ((glue _ _ _ _ hlaw).pos w hw).le
  · intro t _ t' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3, _⟩ := h
    exact Prod.ext h1 (Prod.ext h3 h2)

theorem H_submod (μ : FinDist α) (X : α → β) (Y : α → γ) (Z : α → δ) :
    μ.H (fun x => (X x, Y x, Z x)) + μ.H Z ≤
      μ.H (fun x => (X x, Z x)) + μ.H (fun x => (Y x, Z x)) := by
  have key := submod_key μ X Y Z
  have hlog : ∀ x ∈ μ.s, μ.p x * Real.log (submodRatio μ X Y Z (X x, Y x, Z x)) ≤
      μ.p x * (submodRatio μ X Y Z (X x, Y x, Z x) - 1) := by
    intro x hx
    apply mul_le_mul_of_nonneg_left _ (μ.pos x hx).le
    apply Real.log_le_sub_one_of_pos
    have := μ.mass_pos (fun x => (X x, Y x, Z x)) hx
    have := μ.mass_pos Z hx
    have := μ.mass_pos (fun x => (X x, Z x)) hx
    have := μ.mass_pos (fun x => (Y x, Z x)) hx
    rw [submodRatio]
    positivity
  have hsplit : ∀ x ∈ μ.s, μ.p x * Real.log (submodRatio μ X Y Z (X x, Y x, Z x)) =
      μ.p x * Real.log (μ.mass (fun x => (X x, Z x)) (X x, Z x)) +
        μ.p x * Real.log (μ.mass (fun x => (Y x, Z x)) (Y x, Z x)) -
      (μ.p x * Real.log (μ.mass (fun x => (X x, Y x, Z x)) (X x, Y x, Z x)) +
        μ.p x * Real.log (μ.mass Z (Z x))) := by
    intro x hx
    have h1 := μ.mass_pos (fun x => (X x, Y x, Z x)) hx
    have h2 := μ.mass_pos Z hx
    have h3 := μ.mass_pos (fun x => (X x, Z x)) hx
    have h4 := μ.mass_pos (fun x => (Y x, Z x)) hx
    rw [submodRatio]
    simp only
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul h3.ne' h4.ne',
      Real.log_mul h1.ne' h2.ne']
    ring
  have hA := Finset.sum_le_sum hlog
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib] at hA
  have hB : ∑ x ∈ μ.s, μ.p x * (submodRatio μ X Y Z (X x, Y x, Z x) - 1) =
      ∑ x ∈ μ.s, μ.p x * submodRatio μ X Y Z (X x, Y x, Z x) - 1 := by
    have e : ∀ x ∈ μ.s, μ.p x * (submodRatio μ X Y Z (X x, Y x, Z x) - 1) =
        μ.p x * submodRatio μ X Y Z (X x, Y x, Z x) - μ.p x := fun x _ => by ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, μ.sum_one]
  rw [hB] at hA
  rw [μ.H_eq (fun x => (X x, Y x, Z x)), μ.H_eq Z, μ.H_eq (fun x => (X x, Z x)),
    μ.H_eq (fun x => (Y x, Z x))]
  linarith

end FinDist

end FP
