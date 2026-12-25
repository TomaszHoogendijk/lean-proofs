import ArithmeticKakeya.FinDist

/-!
# The sample lemma (13) of Part I §4(a)

For finitely supported rational random variables `Q, Y`, put `x = I(Q;Y)`, `y = H(Y)`, and
suppose `I(Q ; Y + cQ) ≤ e` for every nonzero integer `c` with `|c| ≤ n`. Then
`n x ≤ y + n(n+1)/2 · e`.

Proof as in §4(a): `n` copies of `Y` conditionally independent given `Q` (built one at a time
with the conditional gluing `KT.FinDist.glue` of the four-slope formalisation), and the entropy of
the differences `U_i - U_0`, `U_i = Y_i + (i+1) Q`.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace AK
open KT KT.FinDist

section general
variable {α β γ δ : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq δ] (μ : FinDist α)

lemma mass_le_of_fun {X : α → β} {Y : α → γ} (F : γ → β) (hF : ∀ x ∈ μ.s, X x = F (Y x))
    {x : α} (hx : x ∈ μ.s) : μ.mass Y (Y x) ≤ μ.mass X (X x) := by
  unfold FinDist.mass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x' hx'
    rw [Finset.mem_filter] at hx' ⊢
    refine ⟨hx'.1, ?_⟩
    rw [hF x' hx'.1, hF x hx, hx'.2]
  · intro x' hx' _
    exact (μ.pos x' (Finset.mem_filter.1 hx').1).le

/-- Entropy of a function of `Y` is at most `H Y`. -/
lemma H_mono {X : α → β} {Y : α → γ} (F : γ → β) (hF : ∀ x ∈ μ.s, X x = F (Y x)) :
    μ.H X ≤ μ.H Y := by
  rw [μ.H_eq X, μ.H_eq Y, neg_le_neg_iff]
  refine Finset.sum_le_sum fun x hx => ?_
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (μ.mass_pos Y hx)
    (mass_le_of_fun μ F hF hx)) (μ.pos x hx).le

lemma H_unit_right (X : α → β) : μ.H (fun x => (X x, ())) = μ.H X :=
  μ.H_eq_of_det (X := fun x => (X x, ())) (Y := X) (fun p => p.1) (fun b => (b, ()))
    (fun _ _ => rfl) (fun _ _ => rfl)

lemma H_pair_le (X : α → β) (Y : α → γ) : μ.H (fun x => (X x, Y x)) ≤ μ.H X + μ.H Y := by
  have h := μ.H_submod X Y (fun _ => ())
  have e1 : μ.H (fun x => (X x, Y x, ())) = μ.H (fun x => (X x, Y x)) :=
    μ.H_eq_of_det (X := fun x => (X x, Y x, ())) (Y := fun x => (X x, Y x))
      (fun p => (p.1, p.2.1)) (fun p => (p.1, p.2, ())) (fun _ _ => rfl) (fun _ _ => rfl)
  rw [e1, H_const, H_unit_right, H_unit_right] at h
  linarith

/-- Subadditivity for a finite tuple. -/
lemma H_pi_le_sum : ∀ (k : ℕ) (X : Fin k → α → ℚ),
    μ.H (fun x i => X i x) ≤ ∑ i, μ.H (X i)
  | 0, X => by
      rw [μ.H_congr (X' := fun _ => (Fin.elim0 : Fin 0 → ℚ)) (fun x _ => funext (fun i => i.elim0)),
        H_const]; simp
  | k+1, X => by
      have e : μ.H (fun x (i : Fin (k+1)) => X i x) =
          μ.H (fun x => (X 0 x, fun i : Fin k => X i.succ x)) :=
        μ.H_eq_of_det (X := fun x (i : Fin (k+1)) => X i x)
          (Y := fun x => (X 0 x, fun i : Fin k => X i.succ x))
          (fun v => (v 0, Fin.tail v)) (fun p => Fin.cons p.1 p.2)
          (fun _ _ => rfl) (fun x _ => by funext i; refine Fin.cases ?_ ?_ i <;> simp)
      rw [e, Fin.sum_univ_succ]
      refine (H_pair_le μ _ _).trans ?_
      gcongr
      exact H_pi_le_sum k (fun i => X i.succ)

end general

section samples
variable {α : Type} (μ : FinDist α) (Q Y : α → ℚ)

/-- `H(Y | Q)`. -/
def c0 : ℝ := μ.H (fun a => (Y a, Q a)) - μ.H Q

/-- `I(Q ; Y + c Q)`. -/
def Itr (c : ℚ) : ℝ := μ.H Q + μ.H (fun a => Y a + c * Q a) - μ.H (fun a => (Y a + c * Q a, Q a))

lemma H_translate (c : ℚ) : μ.H (fun a => Y a + c * Q a) = c0 μ Q Y + Itr μ Q Y c := by
  have : μ.H (fun a => (Y a + c * Q a, Q a)) = μ.H (fun a => (Y a, Q a)) :=
    μ.H_eq_of_det (X := fun a => (Y a + c * Q a, Q a)) (Y := fun a => (Y a, Q a))
      (fun p => (p.1 - c * p.2, p.2)) (fun p => (p.1 + c * p.2, p.2))
      (fun _ _ => by simp) (fun _ _ => rfl)
  simp only [c0, Itr, this]; ring

/-- The differences `U_i - U_0` with `U_i = W_i + i K`. -/
def diffs {β : Type} {m : ℕ} (W : β → Fin (m+1) → ℚ) (K : β → ℚ) : β → Fin (m+1) → ℚ :=
  fun b i => W b i - W b 0 + ((i : ℕ) : ℚ) * K b

/-- `m+1` copies of `Y`, conditionally independent given `Q`, with the bound (12). -/
def Stage (e : ℝ) (m : ℕ) : Prop :=
  ∃ (β : Type) (ν : FinDist β) (K : β → ℚ) (W : β → Fin (m+1) → ℚ),
    (∀ i, SameLaw ν (fun b => (W b i, K b)) μ (fun a => (Y a, Q a))) ∧
    ν.H (fun b => (W b, K b)) = μ.H Q + (m+1) * c0 μ Q Y ∧
    (m:ℝ) * μ.H Y - ((m+1) * m / 2 : ℝ) * e ≤ ν.H (diffs W K)

lemma stage_zero (e : ℝ) : Stage μ Q Y e 0 := by
  refine ⟨α, μ, Q, fun a _ => Y a, fun i => SameLaw.refl' _ _, ?_, ?_⟩
  · have : μ.H (fun a => ((fun _ : Fin 1 => Y a), Q a)) = μ.H (fun a => (Y a, Q a)) :=
      μ.H_eq_of_det (X := fun a => ((fun _ : Fin 1 => Y a), Q a)) (Y := fun a => (Y a, Q a))
        (fun p : (Fin 1 → ℚ) × ℚ => (p.1 0, p.2)) (fun p : ℚ × ℚ => ((fun _ : Fin 1 => p.1), p.2))
        (fun _ _ => rfl) (fun _ _ => rfl)
    rw [this, c0]
    simp
  · simp only [CharP.cast_eq_zero, zero_mul, zero_add, one_mul, mul_zero, zero_div, sub_self]
    exact FinDist.H_nonneg _ _

/-- The coefficient of `K` in the `i`-th observation at step `m`. -/
def coef (m : ℕ) (i : Fin (m+1)) : ℚ := ((i : ℕ) : ℚ) - (m + 1)


lemma coef_zero (m : ℕ) : coef m 0 = -((m:ℚ) + 1) := by simp [coef]

lemma coef_sub (m : ℕ) (i : Fin (m+1)) : coef m i - coef m 0 = ((i : ℕ) : ℚ) := by
  simp [coef]; ring

lemma coef_int (m : ℕ) (i : Fin (m+1)) : coef m i = (((i : ℕ) : ℤ) - (m+1) : ℤ) := by
  simp [coef]

lemma snoc_zero' {m : ℕ} (w : Fin (m+1) → ℚ) (y : ℚ) : (Fin.snoc w y : Fin (m+2) → ℚ) 0 = w 0 := by
  have : (0 : Fin (m+2)) = Fin.castSucc 0 := rfl
  rw [this, Fin.snoc_castSucc]

end samples

section step
variable {α : Type} (μ : FinDist α) (Q Y : α → ℚ) {β : Type} (ν : FinDist β) (K : β → ℚ) {m : ℕ}
  (W : β → Fin (m+1) → ℚ)
  (hm : ∀ i, SameLaw ν (fun b => (W b i, K b)) μ (fun a => (Y a, Q a)))

include hm in
lemma key_mass : ∀ c, ν.mass K c = μ.mass Q c := fun c => by
  have := ((hm 0).comp Prod.snd) c
  simpa using this

/-- The glued space: one more copy of `Y` given `Q`. -/
abbrev gl : FinDist (β × α) := glue ν μ K Q (key_mass μ Q Y ν K W hm)

include hm in
lemma gl_key {z : β × α} (hz : z ∈ (gl μ Q Y ν K W hm).s) : K z.1 = Q z.2 := glue_key hz

include hm in
lemma gl_old (i : Fin (m+1)) :
    SameLaw (gl μ Q Y ν K W hm) (fun z => (W z.1 i, K z.1)) μ (fun a => (Y a, Q a)) :=
  (sameLaw_glue_fst (fun b => (W b i, K b))).trans (hm i)

include hm in
lemma gl_new :
    SameLaw (gl μ Q Y ν K W hm) (fun z => (Y z.2, K z.1)) μ (fun a => (Y a, Q a)) :=
  (sameLaw_glue_snd (fun a => (Y a, Q a))).congr_left
    (fun z hz => by rw [gl_key μ Q Y ν K W hm hz])

include hm in
lemma gl_HK : (gl μ Q Y ν K W hm).H (fun z => K z.1) = μ.H Q := by
  rw [(sameLaw_glue_fst K).H_eq]
  exact SameLaw.H_eq (fun c => key_mass μ Q Y ν K W hm c)

/-- The new tuple of copies. -/
def Wn (z : β × α) : Fin (m+2) → ℚ := Fin.snoc (W z.1) (Y z.2)

include hm in
lemma stage_inv :
    (gl μ Q Y ν K W hm).H (fun z => (Wn Y W z, K z.1)) =
      ν.H (fun b => (W b, K b)) + μ.H (fun a => (Y a, Q a)) - μ.H Q := by
  set π := gl μ Q Y ν K W hm
  have e1 : π.H (fun z => (Wn Y W z, K z.1)) = π.H (fun z => (W z.1, Y z.2, K z.1)) :=
    π.H_eq_of_det (X := fun z => (Wn Y W z, K z.1)) (Y := fun z => (W z.1, Y z.2, K z.1))
      (fun p => (Fin.init p.1, p.1 (Fin.last _), p.2)) (fun p => (Fin.snoc p.1 p.2.1, p.2.2))
      (fun z _ => by simp [Wn]) (fun z _ => by simp [Wn])
  have hci := glue_ci (μ := ν) (ν := μ) (f := K) (g := Q) (hfg := key_mass μ Q Y ν K W hm) W Y
  have e2 : π.H (fun z => (W z.1, K z.1)) = ν.H (fun b => (W b, K b)) :=
    (sameLaw_glue_fst (fun b => (W b, K b))).H_eq
  have e3 : π.H (fun z => (Y z.2, K z.1)) = μ.H (fun a => (Y a, Q a)) :=
    (gl_new μ Q Y ν K W hm).H_eq
  have e4 := gl_HK μ Q Y ν K W hm
  rw [e1]
  change π.H (fun z => (W z.1, Y z.2, K z.1)) + π.H (fun z => K z.1) =
    π.H (fun z => (W z.1, K z.1)) + π.H (fun z => (Y z.2, K z.1)) at hci
  linarith

include hm in
lemma stage_marg (i : Fin (m+2)) :
    SameLaw (gl μ Q Y ν K W hm) (fun z => (Wn Y W z i, K z.1)) μ (fun a => (Y a, Q a)) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact (gl_new μ Q Y ν K W hm).congr_left (fun z _ => by simp [Wn])
  · exact (gl_old μ Q Y ν K W hm j).congr_left (fun z _ => by simp [Wn])


/-- The observations `G_i = W_i + coef_i K` used at this step. -/
def Gobs (b : β) : Fin (m+1) → ℚ := fun i => W b i + coef m i * K b

include hm in
lemma stage_bound (e : ℝ) (he : ∀ i : Fin (m+1), Itr μ Q Y (coef m i) ≤ e)
    (hinv : ν.H (fun b => (W b, K b)) = μ.H Q + (m+1) * c0 μ Q Y) :
    (gl μ Q Y ν K W hm).H (diffs (Wn Y W) (fun z => K z.1)) ≥
      ν.H (diffs W K) + μ.H Y - (m+1) * e := by
  set π := gl μ Q Y ν K W hm
  -- names for the variables on the glued space
  let G : β × α → Fin (m+1) → ℚ := fun z => Gobs K W z.1
  let F1 : β × α → Fin (m+1) → ℚ := fun z => diffs W K z.1
  let Δ : β × α → ℚ := fun z => Y z.2 - G z 0
  let L : β × α → ℚ := fun z => Y z.2
  let Kn : β × α → ℚ := fun z => K z.1
  -- (a) the new differences are `(F1, Δ)`
  have hF1 : ∀ z, Fin.init (diffs (Wn Y W) Kn z) = F1 z := by
    intro z; funext i
    simp only [Fin.init, diffs, Wn, F1, Kn, Fin.snoc_castSucc, snoc_zero', Fin.val_castSucc]
  have hΔ : ∀ z, diffs (Wn Y W) Kn z (Fin.last _) = Δ z := by
    intro z
    simp only [diffs, Wn, Δ, G, Gobs, Fin.snoc_last, snoc_zero', Fin.val_last, coef_zero, Kn]
    push_cast; ring
  have a : π.H (diffs (Wn Y W) Kn) = π.H (fun z => (F1 z, Δ z)) :=
    π.H_eq_of_det (X := diffs (Wn Y W) Kn) (Y := fun z => (F1 z, Δ z))
      (fun v => (Fin.init v, v (Fin.last _))) (fun p => Fin.snoc p.1 p.2)
      (fun z _ => by simp only [hF1, hΔ])
      (fun z _ => by rw [← hF1, ← hΔ, Fin.snoc_init_self])
  -- (b) submodularity, with `F1` a function of `G`
  have hFG : ∀ z, F1 z = (fun g : Fin (m+1) → ℚ => fun i => g i - g 0) (G z) := by
    intro z; funext i
    simp only [F1, G, Gobs, diffs]
    have := coef_sub m i
    linear_combination (-(K z.1)) * this
  have b0 := π.H_submod Δ G F1
  have b1 : π.H (fun z => (Δ z, G z, F1 z)) = π.H (fun z => (Δ z, G z)) :=
    π.H_eq_of_det (X := fun z => (Δ z, G z, F1 z)) (Y := fun z => (Δ z, G z))
      (fun p => (p.1, p.2.1)) (fun p => (p.1, p.2, fun i => p.2 i - p.2 0))
      (fun _ _ => rfl) (fun z _ => by simp only [hFG])
  have b2 : π.H (fun z => (G z, F1 z)) = π.H G :=
    π.H_eq_of_det (X := fun z => (G z, F1 z)) (Y := G)
      (fun p => p.1) (fun g => (g, fun i => g i - g 0))
      (fun _ _ => rfl) (fun z _ => by simp only [hFG])
  -- (c) `(Δ, G)` is equivalent to `(G, L)`
  have c1 : π.H (fun z => (Δ z, G z)) = π.H (fun z => (G z, L z)) :=
    π.H_eq_of_det (X := fun z => (Δ z, G z)) (Y := fun z => (G z, L z))
      (fun p => (p.2, p.1 + p.2 0)) (fun p => (p.2 - p.1 0, p.1))
      (fun z _ => by simp [Δ, L]) (fun z _ => by simp [Δ, L])
  -- (d) Markov step
  have hci := glue_ci (μ := ν) (ν := μ) (f := K) (g := Q) (hfg := key_mass μ Q Y ν K W hm)
    (Gobs K W) Y
  change π.H (fun z => (G z, L z, Kn z)) + π.H Kn =
    π.H (fun z => (G z, Kn z)) + π.H (fun z => (L z, Kn z)) at hci
  have d0 := π.H_submod G Kn L
  have d1 : π.H (fun z => (G z, Kn z, L z)) = π.H (fun z => (G z, L z, Kn z)) :=
    π.H_eq_of_det (X := fun z => (G z, Kn z, L z)) (Y := fun z => (G z, L z, Kn z))
      (fun p => (p.1, p.2.2, p.2.1)) (fun p => (p.1, p.2.2, p.2.1)) (fun _ _ => rfl) (fun _ _ => rfl)
  have d2 : π.H (fun z => (Kn z, L z)) = π.H (fun z => (L z, Kn z)) :=
    π.H_eq_of_det (X := fun z => (Kn z, L z)) (Y := fun z => (L z, Kn z))
      (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) (fun _ _ => rfl) (fun _ _ => rfl)
  -- (e) `(G, K)` is equivalent to `(W, K)`
  have e1 : π.H (fun z => (G z, Kn z)) = ν.H (fun b => (W b, K b)) := by
    rw [← (sameLaw_glue_fst (μ := ν) (ν := μ) (f := K) (g := Q)
      (hfg := key_mass μ Q Y ν K W hm) (fun b => (W b, K b))).H_eq]
    exact π.H_eq_of_det (X := fun z => (G z, Kn z)) (Y := fun z => (W z.1, K z.1))
      (fun p => (fun i => p.1 i - coef m i * p.2, p.2))
      (fun p => (fun i => p.1 i + coef m i * p.2, p.2))
      (fun z _ => by simp [G, Gobs, Kn]) (fun z _ => rfl)
  -- (f) `H(G) ≤ (m+1)(c0 + e)`
  have f1 : π.H G ≤ (m+1) * (c0 μ Q Y + e) := by
    have hsub := H_pi_le_sum π (m+1) (fun i z => G z i)
    refine hsub.trans ?_
    have : ∀ i : Fin (m+1), π.H (fun z => G z i) ≤ c0 μ Q Y + e := by
      intro i
      have hl := ((gl_old μ Q Y ν K W hm i).comp (fun p : ℚ × ℚ => p.1 + coef m i * p.2)).H_eq
      simp only at hl
      have : π.H (fun z => G z i) = μ.H (fun a => Y a + coef m i * Q a) := hl
      rw [this, H_translate]
      linarith [he i]
    calc ∑ i, π.H (fun z => G z i) ≤ ∑ _i : Fin (m+1), (c0 μ Q Y + e) :=
          Finset.sum_le_sum (fun i _ => this i)
      _ = (m+1) * (c0 μ Q Y + e) := by simp; ring
  -- (g), (h) marginals
  have g1 : π.H F1 = ν.H (diffs W K) :=
    (sameLaw_glue_fst (μ := ν) (ν := μ) (f := K) (g := Q)
      (hfg := key_mass μ Q Y ν K W hm) (diffs W K)).H_eq
  have h1 : π.H L = μ.H Y := ((gl_new μ Q Y ν K W hm).comp Prod.fst).H_eq
  have hK := gl_HK μ Q Y ν K W hm
  have sw : π.H (fun z => (F1 z, Δ z)) = π.H (fun z => (Δ z, F1 z)) :=
    π.H_eq_of_det (X := fun z => (F1 z, Δ z)) (Y := fun z => (Δ z, F1 z))
      (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) (fun _ _ => rfl) (fun _ _ => rfl)
  change π.H (diffs (Wn Y W) Kn) ≥ _
  rw [a, sw]
  linarith


/-- One more copy. -/
lemma stage_succ (e : ℝ) (m : ℕ) (he : ∀ i : Fin (m+1), Itr μ Q Y (coef m i) ≤ e)
    (hS : Stage μ Q Y e m) : Stage μ Q Y e (m+1) := by
  obtain ⟨β, ν, K, W, hm, hinv, hF⟩ := hS
  refine ⟨β × α, gl μ Q Y ν K W hm, fun z => K z.1, Wn Y W, stage_marg μ Q Y ν K W hm, ?_, ?_⟩
  · rw [stage_inv μ Q Y ν K W hm, hinv, c0]; push_cast; ring
  · have := stage_bound μ Q Y ν K W hm e he hinv
    push_cast
    nlinarith

end step

section main
variable {α : Type} (μ : FinDist α) (Q Y : α → ℚ)

lemma stage_all (n : ℕ) (e : ℝ)
    (he : ∀ c : ℤ, c ≠ 0 → |c| ≤ n → Itr μ Q Y c ≤ e) :
    ∀ m, m + 1 ≤ n → Stage μ Q Y e m
  | 0, _ => stage_zero μ Q Y e
  | m+1, hmn => by
      refine stage_succ μ Q Y e m (fun i => ?_) (stage_all n e he m (by omega))
      rw [coef_int]
      have hi := i.isLt
      exact he _ (by omega) (by rw [abs_le]; constructor <;> omega)

/-- **Sample lemma**, (13) of Part I §4(a): `n·I(Q;Y) ≤ H(Y) + n(n+1)/2 · e`. -/
theorem sample_lemma (n : ℕ) (hn : 1 ≤ n) (e : ℝ)
    (he : ∀ c : ℤ, c ≠ 0 → |c| ≤ n → Itr μ Q Y c ≤ e) :
    (n : ℝ) * (μ.H Q + μ.H Y - μ.H (fun a => (Q a, Y a))) ≤
      μ.H Y + ((n : ℝ) * (n + 1) / 2) * e := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨β, ν, K, W, hm, hinv, hF⟩ := stage_all μ Q Y (m+1) e he m le_rfl
  -- upper bound: the differences are a function of the `U_i = W_i + (i+1) K`
  let U : β → Fin (m+1) → ℚ := fun b i => W b i + (((i : ℕ) : ℚ) + 1) * K b
  have hup : ν.H (diffs W K) ≤ ν.H U :=
    H_mono ν (fun u i => u i - u 0) (fun b _ => by funext i; simp [diffs, U]; ring)
  have hU : ν.H U ≤ (m+1) * (c0 μ Q Y + e) := by
    refine (H_pi_le_sum ν (m+1) (fun i b => U b i)).trans ?_
    have : ∀ i : Fin (m+1), ν.H (fun b => U b i) ≤ c0 μ Q Y + e := by
      intro i
      have hl := ((hm i).comp (fun p : ℚ × ℚ => p.1 + (((i : ℕ) : ℚ) + 1) * p.2)).H_eq
      simp only at hl
      have h2 : ν.H (fun b => U b i) = μ.H (fun a => Y a + (((i : ℕ) : ℚ) + 1) * Q a) := hl
      rw [h2, H_translate]
      have hi := i.isLt
      have := he ((i : ℕ) + 1) (by omega) (by rw [abs_le]; constructor <;> omega)
      push_cast at this
      linarith
    calc ∑ i, ν.H (fun b => U b i) ≤ ∑ _i : Fin (m+1), (c0 μ Q Y + e) :=
          Finset.sum_le_sum (fun i _ => this i)
      _ = (m+1) * (c0 μ Q Y + e) := by simp; ring
  have hsw : μ.H (fun a => (Q a, Y a)) = μ.H (fun a => (Y a, Q a)) :=
    μ.H_eq_of_det (X := fun a => (Q a, Y a)) (Y := fun a => (Y a, Q a))
      (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) (fun _ _ => rfl) (fun _ _ => rfl)
  rw [hsw]
  unfold c0 at hU
  push_cast at hF hU ⊢
  nlinarith

end main
end AK
