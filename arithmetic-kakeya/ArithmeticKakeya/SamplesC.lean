import ArithmeticKakeya.Glue
import ArithmeticKakeya.Samples

/-!
# The sample lemma (13), conditional and real-valued

For real `Q, Y` and a condition `W`: if `I(Q ; Y + cQ | W) ≤ e` for every nonzero integer
`|c| ≤ n`, then `n·I(Q;Y|W) ≤ H(Y|W) + n(n+1)/2 · e`. Same proof as `AK.sample_lemma`, with the
copies of `Y` drawn conditionally independently given `(W, Q)`.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace KT.FinDist
variable {α β γ δ ω : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq δ] [DecidableEq ω]

section markov
variable {α₂ : Type*} {μ : FinDist α} {ν : FinDist α₂} {f : α → γ} {g : α₂ → γ}
  {hfg : ∀ c, μ.mass f c = ν.mass g c}

/-- Given the key, the first factor is independent of the second. -/
lemma glue_markov1 (φ : α → δ) (ψ : α₂ → β) :
    (glue μ ν f g hfg).Hc (fun z => φ z.1) (fun z => (f z.1, ψ z.2)) =
      (glue μ ν f g hfg).Hc (fun z => φ z.1) (fun z => f z.1) := by
  set π := glue μ ν f g hfg
  have ci := glue_ci (hfg := hfg) φ ψ
  have e1 : π.H (fun z => (φ z.1, (f z.1, ψ z.2))) = π.H (fun z => (φ z.1, ψ z.2, f z.1)) :=
    π.H_eq_of_det (X := fun z => (φ z.1, (f z.1, ψ z.2))) (Y := fun z => (φ z.1, ψ z.2, f z.1))
      (fun p => (p.1, p.2.2, p.2.1)) (fun p => (p.1, p.2.2, p.2.1)) (fun _ _ => rfl)
      (fun _ _ => rfl)
  have e2 : π.H (fun z => (f z.1, ψ z.2)) = π.H (fun z => (ψ z.2, f z.1)) :=
    π.H_eq_of_det (X := fun z => (f z.1, ψ z.2)) (Y := fun z => (ψ z.2, f z.1))
      Prod.swap Prod.swap (fun _ _ => rfl) (fun _ _ => rfl)
  unfold Hc
  try simp only at ci
  linarith

lemma glue_markov2 (φ : α → δ) (ψ : α₂ → β) :
    (glue μ ν f g hfg).Hc (fun z => ψ z.2) (fun z => (f z.1, φ z.1)) =
      (glue μ ν f g hfg).Hc (fun z => ψ z.2) (fun z => f z.1) := by
  set π := glue μ ν f g hfg
  have ci := glue_ci (hfg := hfg) φ ψ
  have e1 : π.H (fun z => (ψ z.2, (f z.1, φ z.1))) = π.H (fun z => (φ z.1, ψ z.2, f z.1)) :=
    π.H_eq_of_det (X := fun z => (ψ z.2, (f z.1, φ z.1))) (Y := fun z => (φ z.1, ψ z.2, f z.1))
      (fun p => (p.2.2, p.1, p.2.1)) (fun p => (p.2.1, p.2.2, p.1)) (fun _ _ => rfl)
      (fun _ _ => rfl)
  have e2 : π.H (fun z => (f z.1, φ z.1)) = π.H (fun z => (φ z.1, f z.1)) :=
    π.H_eq_of_det (X := fun z => (f z.1, φ z.1)) (Y := fun z => (φ z.1, f z.1))
      Prod.swap Prod.swap (fun _ _ => rfl) (fun _ _ => rfl)
  unfold Hc
  try simp only at ci
  linarith

end markov

/-- Conditional subadditivity for a finite tuple of reals. -/
lemma Hc_pi_le_sum (μ : FinDist α) (W : α → ω) : ∀ (k : ℕ) (X : Fin k → α → ℝ),
    μ.Hc (fun x i => X i x) W ≤ ∑ i, μ.Hc (X i) W
  | 0, X => by
      rw [μ.Hc_of_det _ W (fun _ => (Fin.elim0 : Fin 0 → ℝ))
        (fun x _ => funext (fun i => i.elim0))]; simp
  | k+1, X => by
      have e : μ.Hc (fun x (i : Fin (k+1)) => X i x) W =
          μ.Hc (fun x => (X 0 x, fun i : Fin k => X i.succ x)) W :=
        μ.Hc_congr_of_det (X := fun x (i : Fin (k+1)) => X i x)
          (Y := fun x => (X 0 x, fun i : Fin k => X i.succ x)) W
          (fun p => Fin.cons p.1.1 p.1.2) (fun p => (p.1 0, Fin.tail p.1))
          (fun x _ => by funext i; refine Fin.cases ?_ ?_ i <;> simp) (fun _ _ => rfl)
      rw [e, Fin.sum_univ_succ]
      refine (μ.Hc_pair_le _ _ _).trans ?_
      gcongr
      exact Hc_pi_le_sum μ W k (fun i => X i.succ)

end KT.FinDist

namespace AK
open KT KT.FinDist

section samples
variable {α : Type} {ω : Type} [DecidableEq ω] (μ : FinDist α) (Q Y : α → ℝ) (Wc : α → ω)

/-- `H(Y | W, Q)`. -/
def c0C : ℝ := μ.Hc Y (fun a => (Wc a, Q a))

/-- `I(Q ; Y + c Q | W)`. -/
def ItrC (c : ℝ) : ℝ := μ.Ic Q (fun a => Y a + c * Q a) Wc

lemma Hc_translate (c : ℝ) :
    μ.Hc (fun a => Y a + c * Q a) Wc = c0C μ Q Y Wc + ItrC μ Q Y Wc c := by
  have e := μ.Ic_eq (fun a => Y a + c * Q a) Q Wc
  rw [μ.Ic_comm] at e
  have e2 : μ.Hc (fun a => Y a + c * Q a) (fun a => (Wc a, Q a)) = c0C μ Q Y Wc :=
    μ.Hc_congr_of_det (Y := Y) _ (fun p => p.1 + c * p.2.2) (fun p => p.1 - c * p.2.2)
      (fun _ _ => rfl) (fun _ _ => by ring)
  unfold ItrC; linarith

/-- The differences `U_i - U_0` with `U_i = W_i + i K`. -/
def diffsC {β : Type} {m : ℕ} (Wt : β → Fin (m+1) → ℝ) (K : β → ℝ) : β → Fin (m+1) → ℝ :=
  fun b i => Wt b i - Wt b 0 + ((i : ℕ) : ℝ) * K b

/-- `m+1` copies of `Y`, conditionally independent given `(W, Q)`, with the bound (12). -/
def StageC (e : ℝ) (m : ℕ) : Prop :=
  ∃ (β : Type) (ν : FinDist β) (K : β → ℝ) (Wt : β → Fin (m+1) → ℝ) (Wn : β → ω),
    (∀ i, SameLaw ν (fun b => (Wt b i, Wn b, K b)) μ (fun a => (Y a, Wc a, Q a))) ∧
    ν.Hc Wt (fun b => (Wn b, K b)) = (m+1) * c0C μ Q Y Wc ∧
    (m:ℝ) * μ.Hc Y Wc - ((m+1) * m / 2 : ℝ) * e ≤ ν.Hc (diffsC Wt K) Wn

lemma stageC_zero (e : ℝ) : StageC μ Q Y Wc e 0 := by
  refine ⟨α, μ, Q, fun a _ => Y a, Wc, fun i => SameLaw.refl' _ _, ?_, ?_⟩
  · rw [μ.Hc_congr_of_det (X := fun a (_ : Fin 1) => Y a) (Y := Y) _ (fun p _ => p.1)
      (fun p => p.1 0) (fun _ _ => rfl) (fun _ _ => rfl)]
    simp [c0C]
  · simp only [CharP.cast_eq_zero, zero_mul, zero_add, one_mul, mul_zero, zero_div, sub_self]
    exact μ.Hc_nonneg _ _

/-- The coefficient of `K` in the `i`-th observation at step `m`. -/
def coefC (m : ℕ) (i : Fin (m+1)) : ℝ := ((i : ℕ) : ℝ) - (m + 1)

lemma coefC_sub (m : ℕ) (i : Fin (m+1)) : coefC m i - coefC m 0 = ((i : ℕ) : ℝ) := by
  simp [coefC]; ring

lemma coefC_int (m : ℕ) (i : Fin (m+1)) : coefC m i = ((((i : ℕ) : ℤ) - (m+1) : ℤ) : ℝ) := by
  simp [coefC]

lemma snocC_zero {m : ℕ} (w : Fin (m+1) → ℝ) (y : ℝ) : (Fin.snoc w y : Fin (m+2) → ℝ) 0 = w 0 := by
  have : (0 : Fin (m+2)) = Fin.castSucc 0 := rfl
  rw [this, Fin.snoc_castSucc]

end samples

section step
variable {α : Type} {ω : Type} [DecidableEq ω] (μ : FinDist α) (Q Y : α → ℝ) (Wc : α → ω)
  {β : Type} (ν : FinDist β) (K : β → ℝ) {m : ℕ} (Wt : β → Fin (m+1) → ℝ) (Wn : β → ω)
  (hm : ∀ i, SameLaw ν (fun b => (Wt b i, Wn b, K b)) μ (fun a => (Y a, Wc a, Q a)))

include hm in
lemma keyC_mass : ∀ c, ν.mass (fun b => (Wn b, K b)) c = μ.mass (fun a => (Wc a, Q a)) c :=
  fun c => ((hm 0).comp Prod.snd) c

abbrev glC : FinDist (β × α) :=
  glue ν μ (fun b => (Wn b, K b)) (fun a => (Wc a, Q a)) (keyC_mass μ Q Y Wc ν K Wt Wn hm)

include hm in
lemma glC_key {z : β × α} (hz : z ∈ (glC μ Q Y Wc ν K Wt Wn hm).s) :
    Wn z.1 = Wc z.2 ∧ K z.1 = Q z.2 := by
  have := glue_key hz; simp only [Prod.mk.injEq] at this; exact this

include hm in
lemma glC_old (i : Fin (m+1)) : SameLaw (glC μ Q Y Wc ν K Wt Wn hm)
    (fun z => (Wt z.1 i, Wn z.1, K z.1)) μ (fun a => (Y a, Wc a, Q a)) :=
  (sameLaw_glue_fst (fun b => (Wt b i, Wn b, K b))).trans (hm i)

include hm in
lemma glC_new : SameLaw (glC μ Q Y Wc ν K Wt Wn hm) (fun z => (Y z.2, Wn z.1, K z.1))
    μ (fun a => (Y a, Wc a, Q a)) :=
  (sameLaw_glue_snd (fun a => (Y a, Wc a, Q a))).congr_left
    (fun z hz => by
      obtain ⟨h1, h2⟩ := glC_key μ Q Y Wc ν K Wt Wn hm hz
      rw [h1, h2])

def WnC (z : β × α) : Fin (m+2) → ℝ := Fin.snoc (Wt z.1) (Y z.2)

include hm in
lemma stageC_inv :
    (glC μ Q Y Wc ν K Wt Wn hm).Hc (WnC Y Wt) (fun z => (Wn z.1, K z.1)) =
      ν.Hc Wt (fun b => (Wn b, K b)) + c0C μ Q Y Wc := by
  set π := glC μ Q Y Wc ν K Wt Wn hm
  have e1 : π.Hc (WnC Y Wt) (fun z => (Wn z.1, K z.1)) =
      π.Hc (fun z => (Wt z.1, Y z.2)) (fun z => (Wn z.1, K z.1)) :=
    π.Hc_congr_of_det (X := WnC Y Wt) (Y := fun z => (Wt z.1, Y z.2)) _
      (fun p => Fin.snoc p.1.1 p.1.2) (fun p => (Fin.init p.1, p.1 (Fin.last _)))
      (fun z _ => rfl) (fun z _ => by simp [WnC])
  rw [e1, π.Hc_chain]
  have e2 := glue_markov2 (hfg := keyC_mass μ Q Y Wc ν K Wt Wn hm) Wt Y
  have e3 : π.Hc (fun z => Wt z.1) (fun z => (Wn z.1, K z.1)) = ν.Hc Wt (fun b => (Wn b, K b)) :=
    Hc_of_sameLaw (sameLaw_glue_fst (fun b => (Wt b, (Wn b, K b))))
  have e4 : π.Hc (fun z => Y z.2) (fun z => (Wn z.1, K z.1)) = c0C μ Q Y Wc :=
    Hc_of_sameLaw ((glC_new μ Q Y Wc ν K Wt Wn hm).comp (fun p => (p.1, p.2.1, p.2.2)))
  try simp only at e2
  rw [e2, e3, e4]

include hm in
lemma stageC_marg (i : Fin (m+2)) : SameLaw (glC μ Q Y Wc ν K Wt Wn hm)
    (fun z => (WnC Y Wt z i, Wn z.1, K z.1)) μ (fun a => (Y a, Wc a, Q a)) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact (glC_new μ Q Y Wc ν K Wt Wn hm).congr_left (fun z _ => by simp [WnC])
  · exact (glC_old μ Q Y Wc ν K Wt Wn hm j).congr_left (fun z _ => by simp [WnC])

/-- The observations `G_i = W_i + coef_i K`. -/
def GobsC (b : β) : Fin (m+1) → ℝ := fun i => Wt b i + coefC m i * K b

include hm in
lemma stageC_bound (e : ℝ) (he : ∀ i : Fin (m+1), ItrC μ Q Y Wc (coefC m i) ≤ e)
    (hinv : ν.Hc Wt (fun b => (Wn b, K b)) = (m+1) * c0C μ Q Y Wc) :
    (glC μ Q Y Wc ν K Wt Wn hm).Hc (diffsC (WnC Y Wt) (fun z => K z.1)) (fun z => Wn z.1) ≥
      ν.Hc (diffsC Wt K) Wn + μ.Hc Y Wc - (m+1) * e := by
  set π := glC μ Q Y Wc ν K Wt Wn hm
  let G : β × α → Fin (m+1) → ℝ := fun z => GobsC K Wt z.1
  let F1 : β × α → Fin (m+1) → ℝ := fun z => diffsC Wt K z.1
  let Δ : β × α → ℝ := fun z => Y z.2 - G z 0
  let L : β × α → ℝ := fun z => Y z.2
  let Wz : β × α → ω := fun z => Wn z.1
  let Kn : β × α → ℝ := fun z => K z.1
  have hF1 : ∀ z, Fin.init (diffsC (WnC Y Wt) Kn z) = F1 z := by
    intro z; funext i
    simp only [Fin.init, diffsC, WnC, F1, Kn, Fin.snoc_castSucc, snocC_zero, Fin.val_castSucc]
  have hΔ : ∀ z, diffsC (WnC Y Wt) Kn z (Fin.last _) = Δ z := by
    intro z
    simp only [diffsC, WnC, Δ, G, GobsC, Fin.snoc_last, snocC_zero, Fin.val_last, coefC, Kn]
    push_cast; simp; ring
  -- (a) new differences are `(F1, Δ)`
  have a : π.Hc (diffsC (WnC Y Wt) Kn) Wz = π.Hc (fun z => (F1 z, Δ z)) Wz :=
    π.Hc_congr_of_det (X := diffsC (WnC Y Wt) Kn) (Y := fun z => (F1 z, Δ z)) Wz
      (fun p => Fin.snoc p.1.1 p.1.2) (fun p => (Fin.init p.1, p.1 (Fin.last _)))
      (fun z _ => by rw [← hF1, ← hΔ, Fin.snoc_init_self])
      (fun z _ => by simp only [hF1, hΔ])
  rw [a, π.Hc_chain]
  -- (b) `F1` is a function of `G`
  have hFG : ∀ z, F1 z = (fun g : Fin (m+1) → ℝ => fun i => g i - g 0) (G z) := by
    intro z; funext i
    simp only [F1, G, GobsC, diffsC]
    have := coefC_sub m i
    linear_combination (-(K z.1)) * this
  have b1 : π.Hc Δ (fun z => (Wz z, G z)) ≤ π.Hc Δ (fun z => (Wz z, F1 z)) :=
    π.Hc_anti (fun p => (p.1, fun i => p.2 i - p.2 0)) (fun z _ => by simp only [hFG])
  -- (c) `Δ` and `L` agree given `G`
  have c1 : π.Hc Δ (fun z => (Wz z, G z)) = π.Hc L (fun z => (Wz z, G z)) :=
    π.Hc_congr_of_det _ (fun p => p.1 - p.2.2 0) (fun p => p.1 + p.2.2 0)
      (fun _ _ => rfl) (fun z _ => by simp [Δ, L])
  -- (d) data processing through the key
  have d1 := π.Ic_eq L G Wz
  have d2 := π.Ic_eq G L Wz
  have d3 : π.Hc G (fun z => (Wz z, L z)) ≥ π.Hc G (fun z => ((Wz z, Kn z), L z)) :=
    π.Hc_le_Hc G (fun z => (Wz z, L z)) Kn |>.trans_eq' (π.Hc_cond_congr
      (fun p => ((p.1.1, p.2), p.1.2)) (fun p => ((p.1.1, p.2), p.1.2))
      (fun _ _ => rfl) (fun _ _ => rfl))
  have d4 : π.Hc G (fun z => ((Wz z, Kn z), L z)) = π.Hc G (fun z => (Wz z, Kn z)) :=
    glue_markov1 (hfg := keyC_mass μ Q Y Wc ν K Wt Wn hm) (GobsC K Wt) Y
  have d5 := π.Ic_comm L G Wz
  -- (e) `H(G | W, K) = (m+1) c0`
  have e1 : π.Hc G (fun z => (Wz z, Kn z)) = (m+1) * c0C μ Q Y Wc := by
    rw [← hinv]
    refine (π.Hc_congr_of_det (X := G) (Y := fun z => Wt z.1) _
      (fun p => fun i => p.1 i + coefC m i * p.2.2)
      (fun p => fun i => p.1 i - coefC m i * p.2.2) (fun _ _ => rfl)
      (fun z _ => by funext i; simp [G, GobsC, Kn])).trans ?_
    exact Hc_of_sameLaw (sameLaw_glue_fst (fun b => (Wt b, (Wn b, K b))))
  -- (f) `H(G | W) ≤ (m+1)(c0 + e)`
  have f1 : π.Hc G Wz ≤ (m+1) * (c0C μ Q Y Wc + e) := by
    refine (Hc_pi_le_sum π Wz (m+1) (fun i z => G z i)).trans ?_
    have : ∀ i : Fin (m+1), π.Hc (fun z => G z i) Wz ≤ c0C μ Q Y Wc + e := by
      intro i
      have hl : π.Hc (fun z => G z i) Wz = μ.Hc (fun a => Y a + coefC m i * Q a) Wc :=
        Hc_of_sameLaw ((glC_old μ Q Y Wc ν K Wt Wn hm i).comp
          (fun p => (p.1 + coefC m i * p.2.2, p.2.1)))
      rw [hl, Hc_translate]
      linarith [he i]
    calc ∑ i, π.Hc (fun z => G z i) Wz ≤ ∑ _i : Fin (m+1), (c0C μ Q Y Wc + e) :=
          Finset.sum_le_sum (fun i _ => this i)
      _ = (m+1) * (c0C μ Q Y Wc + e) := by simp; ring
  have g1 : π.Hc F1 Wz = ν.Hc (diffsC Wt K) Wn :=
    Hc_of_sameLaw (sameLaw_glue_fst (fun b => (diffsC Wt K b, Wn b)))
  have h1 : π.Hc L Wz = μ.Hc Y Wc :=
    Hc_of_sameLaw ((glC_new μ Q Y Wc ν K Wt Wn hm).comp (fun p => (p.1, p.2.1)))
  change π.Hc F1 Wz + π.Hc Δ (fun z => (Wz z, F1 z)) ≥ _
  have := π.Hc_nonneg G (fun z => (Wz z, Kn z))
  linarith

lemma stageC_succ (e : ℝ) (m : ℕ) (he : ∀ i : Fin (m+1), ItrC μ Q Y Wc (coefC m i) ≤ e)
    (hS : StageC μ Q Y Wc e m) : StageC μ Q Y Wc e (m+1) := by
  obtain ⟨β, ν, K, Wt, Wn, hm, hinv, hF⟩ := hS
  refine ⟨β × α, glC μ Q Y Wc ν K Wt Wn hm, fun z => K z.1, WnC Y Wt, fun z => Wn z.1,
    stageC_marg μ Q Y Wc ν K Wt Wn hm, ?_, ?_⟩
  · rw [stageC_inv μ Q Y Wc ν K Wt Wn hm, hinv]; push_cast; ring
  · have := stageC_bound μ Q Y Wc ν K Wt Wn hm e he hinv
    push_cast
    nlinarith

end step

section main
variable {α : Type} {ω : Type} [DecidableEq ω] (μ : FinDist α) (Q Y : α → ℝ) (Wc : α → ω)

lemma stageC_all (n : ℕ) (e : ℝ)
    (he : ∀ c : ℤ, c ≠ 0 → |c| ≤ n → ItrC μ Q Y Wc c ≤ e) :
    ∀ m, m + 1 ≤ n → StageC μ Q Y Wc e m
  | 0, _ => stageC_zero μ Q Y Wc e
  | m+1, hmn => by
      refine stageC_succ μ Q Y Wc e m (fun i => ?_) (stageC_all n e he m (by omega))
      rw [coefC_int]
      have hi := i.isLt
      exact he _ (by omega) (by rw [abs_le]; constructor <;> omega)

/-- **Conditional sample lemma**: `n·I(Q;Y|W) ≤ H(Y|W) + n(n+1)/2 · e`. -/
theorem sample_lemmaC (n : ℕ) (hn : 1 ≤ n) (e : ℝ)
    (he : ∀ c : ℤ, c ≠ 0 → |c| ≤ n → μ.Ic Q (fun a => Y a + (c : ℝ) * Q a) Wc ≤ e) :
    (n : ℝ) * μ.Ic Q Y Wc ≤ μ.Hc Y Wc + ((n : ℝ) * (n + 1) / 2) * e := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨β, ν, K, Wt, Wn, hm, hinv, hF⟩ := stageC_all μ Q Y Wc (m+1) e he m le_rfl
  let U : β → Fin (m+1) → ℝ := fun b i => Wt b i + (((i : ℕ) : ℝ) + 1) * K b
  have hup : ν.Hc (diffsC Wt K) Wn ≤ ν.Hc U Wn :=
    ν.Hc_le_of_det Wn (fun p i => p.1 i - p.1 0) (fun b _ => by funext i; simp [diffsC, U]; ring)
  have hU : ν.Hc U Wn ≤ (m+1) * (c0C μ Q Y Wc + e) := by
    refine (Hc_pi_le_sum ν Wn (m+1) (fun i b => U b i)).trans ?_
    have : ∀ i : Fin (m+1), ν.Hc (fun b => U b i) Wn ≤ c0C μ Q Y Wc + e := by
      intro i
      have hl : ν.Hc (fun b => U b i) Wn = μ.Hc (fun a => Y a + (((i : ℕ) : ℝ) + 1) * Q a) Wc :=
        Hc_of_sameLaw ((hm i).comp (fun p => (p.1 + (((i : ℕ) : ℝ) + 1) * p.2.2, p.2.1)))
      rw [hl, Hc_translate]
      have := he ((i : ℕ) + 1) (by omega) (by
        rw [abs_le]; constructor <;> push_cast <;> omega)
      push_cast at this
      unfold ItrC; linarith
    calc ∑ i, ν.Hc (fun b => U b i) Wn ≤ ∑ _i : Fin (m+1), (c0C μ Q Y Wc + e) :=
          Finset.sum_le_sum (fun i _ => this i)
      _ = (m+1) * (c0C μ Q Y Wc + e) := by simp; ring
  have hc0 : c0C μ Q Y Wc = μ.Hc Y Wc - μ.Ic Q Y Wc := by
    have := μ.Ic_eq Y Q Wc; rw [μ.Ic_comm] at this; unfold c0C; linarith
  rw [hc0] at hU
  push_cast
  nlinarith

end main
end AK
