import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting positive eigenvalues by linear maps

An upper certificate consists of k linear equations whose common kernel
is nonpositive. A lower certificate parametrizes a strictly positive
subspace. Composing the two maps gives the necessary dimension inequality.
-/

noncomputable section
namespace ThresholdDistance
open Matrix Module

abbrev Vec (k : ℕ) := Fin k → ℝ

section Forms
variable {V W E : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup E] [Module ℝ E] {Q : V → ℝ} {R : W → ℝ} {k l : ℕ}

def Upper (Q : V → ℝ) (k : ℕ) : Prop :=
  ∃ L : V →ₗ[ℝ] Vec k, ∀ x, L x = 0 → Q x ≤ 0

def Lower (Q : V → ℝ) (k : ℕ) : Prop :=
  ∃ L : Vec k →ₗ[ℝ] V, ∀ x, x ≠ 0 → 0 < Q (L x)

structure HasIndex (Q : V → ℝ) (k : ℕ) : Prop where
  zero : Q 0 = 0
  upper : Upper Q k
  lower : Lower Q k

theorem Lower.le (hl : Lower Q k) (hu : Upper Q l) : k ≤ l := by
  obtain ⟨f, hf⟩ := hl
  obtain ⟨g, hg⟩ := hu
  have inj : Function.Injective (g.comp f) := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro x hx
    by_contra h
    exact (hf x h).not_ge (hg (f x) hx)
  simpa [Vec] using LinearMap.finrank_le_finrank_of_injective inj

theorem HasIndex.unique (h : HasIndex Q k) (h' : HasIndex Q l) : k = l :=
  le_antisymm (h.lower.le h'.upper) (h'.lower.le h.upper)

theorem Upper.of_map [FiniteDimensional ℝ E] (L : V →ₗ[ℝ] E)
    (h : ∀ x, L x = 0 → Q x ≤ 0) (hd : finrank ℝ E = k) : Upper Q k := by
  let e : E ≃ₗ[ℝ] Vec k := LinearEquiv.ofFinrankEq _ _ (by simp [Vec, hd])
  exact ⟨e.toLinearMap.comp L, fun x hx => h x (e.map_eq_zero_iff.mp hx)⟩

theorem Lower.of_map [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] V)
    (h : ∀ x, x ≠ 0 → 0 < Q (L x)) (hd : finrank ℝ E = k) : Lower Q k := by
  let e : Vec k ≃ₗ[ℝ] E := LinearEquiv.ofFinrankEq _ _ (by simp [Vec, hd])
  exact ⟨L.comp e.toLinearMap, fun x hx => h (e x) (e.map_ne_zero_iff.mpr hx)⟩

theorem Upper.pull (h : Upper Q k) (f : W →ₗ[ℝ] V)
    (he : ∀ x, R x ≤ Q (f x)) : Upper R k := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L.comp f, fun x hx => (he x).trans (hL _ hx)⟩

theorem Lower.push (h : Lower Q k) (f : V →ₗ[ℝ] W)
    (he : ∀ x, Q x ≤ R (f x)) : Lower R k := by
  obtain ⟨L, hL⟩ := h
  exact ⟨f.comp L, fun x hx => (hL x hx).trans_le (he _)⟩

/-- Two form-preserving maps suffice. This also handles redundant variables. -/
theorem HasIndex.transfer (h : HasIndex Q k) (f : W →ₗ[ℝ] V) (g : V →ₗ[ℝ] W)
    (hf : ∀ x, R x = Q (f x)) (hg : ∀ x, Q x = R (g x)) : HasIndex R k where
  zero := by rw [hf, map_zero, h.zero]
  upper := h.upper.pull f fun x => (hf x).le
  lower := h.lower.push g fun x => (hg x).le

theorem HasIndex.sum (h : HasIndex Q k) (h' : HasIndex R l) :
    HasIndex (fun x : V × W => Q x.1 + R x.2) (k + l) := by
  refine ⟨by simp [h.zero, h'.zero], ?_, ?_⟩
  · obtain ⟨f, hf⟩ := h.upper
    obtain ⟨g, hg⟩ := h'.upper
    apply Upper.of_map (f.prodMap g) _ (by simp [finrank_prod, Vec])
    intro x hx
    exact add_nonpos (hf x.1 (congrArg Prod.fst hx)) (hg x.2 (congrArg Prod.snd hx))
  · obtain ⟨f, hf⟩ := h.lower
    obtain ⟨g, hg⟩ := h'.lower
    apply Lower.of_map (f.prodMap g) _ (by simp [finrank_prod, Vec])
    rintro ⟨x, y⟩ hxy
    change 0 < Q (f x) + R (g y)
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by intro hy; exact hxy (Prod.ext hx hy)
      rw [hx, map_zero, h.zero, zero_add]
      exact hg y hy
    · by_cases hy : y = 0
      · rw [hy, map_zero, h'.zero, add_zero]
        exact hf x hx
      · exact add_pos (hf x hx) (hg y hy)

theorem HasIndex.nonpos (hz : Q 0 = 0) (h : ∀ x, Q x ≤ 0) : HasIndex Q 0 :=
  ⟨hz, ⟨0, fun x _ => h x⟩, ⟨0, fun _ hx => (hx (Subsingleton.elim _ _)).elim⟩⟩

theorem HasIndex.posDef [FiniteDimensional ℝ V] (hz : Q 0 = 0)
    (h : ∀ x, x ≠ 0 → 0 < Q x) : HasIndex Q (finrank ℝ V) :=
  ⟨hz, Upper.of_map LinearMap.id (fun x hx => by change x = 0 at hx; rw [hx, hz]) rfl,
    Lower.of_map LinearMap.id h rfl⟩

end Forms

variable {ι : Type*} [Fintype ι]

/-- Diagonal forms, with zero weights allowed. -/
def diagForm (w x : ι → ℝ) : ℝ := ∑ i, w i * x i ^ 2

theorem diag_index (w : ι → ℝ) :
    HasIndex (diagForm w) (Fintype.card {i // 0 < w i}) := by
  let P := {i // 0 < w i}
  refine ⟨by simp [diagForm], ?_, ?_⟩
  · apply Upper.of_map (LinearMap.funLeft ℝ ℝ (Subtype.val : P → ι)) _ (finrank_pi ℝ)
    intro x hx
    apply Finset.sum_nonpos
    intro i _
    by_cases hi : 0 < w i
    · have hx' : x i = 0 := congrFun hx (⟨i, hi⟩ : P)
      simp [hx']
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (sq_nonneg _)
  · let f : (P → ℝ) →ₗ[ℝ] (ι → ℝ) :=
      { toFun := fun x i => if hi : 0 < w i then x ⟨i, hi⟩ else 0
        map_add' := by intro x y; ext i; by_cases h : 0 < w i <;> simp [h]
        map_smul' := by intro c x; ext i; by_cases h : 0 < w i <;> simp [h] }
    apply Lower.of_map f _ (finrank_pi ℝ)
    intro x hx
    apply Finset.sum_pos'
    · intro i _
      by_cases hi : 0 < w i
      · exact mul_nonneg hi.le (sq_nonneg _)
      · simp [f, hi]
    · obtain ⟨i, hxi⟩ := Function.ne_iff.mp hx
      refine ⟨i.val, Finset.mem_univ _, mul_pos i.property (sq_pos_of_ne_zero ?_)⟩
      simpa [f, i.property] using hxi

/-- The real quadratic form of a matrix. -/
def qf (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := x ⬝ᵥ A *ᵥ x

theorem qf_congr {κ : Type*} [Fintype κ] (A : Matrix ι ι ℝ)
    (B : Matrix ι κ ℝ) (x : κ → ℝ) : qf (Bᵀ * A * B) x = qf A (B *ᵥ x) := by
  unfold qf
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

variable [DecidableEq ι]

theorem qf_diag (w x : ι → ℝ) : qf (diagonal w) x = diagForm w x := by
  unfold qf dotProduct diagForm
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal]
  ring

/-- Positive eigenvalues, counted with multiplicity. -/
def iPlus (A : Matrix ι ι ℝ) (hA : A.IsHermitian) : ℕ :=
  Fintype.card {i // 0 < hA.eigenvalues i}

theorem spectral_index (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    HasIndex (qf A) (iPlus A hA) := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  have hd : Uᵀ * A * U = diagonal hA.eigenvalues := by
    have e := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at e
    simpa [U, Function.comp_def] using e
  have hu : U * Uᵀ = 1 := by
    simpa [U, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have he (x : ι → ℝ) : diagForm hA.eigenvalues x = qf A (U *ᵥ x) := by
    rw [← qf_diag, ← hd, qf_congr]
  apply (diag_index hA.eigenvalues).transfer Uᵀ.mulVecLin U.mulVecLin _ he
  intro x
  rw [he, mulVecLin_apply, mulVec_mulVec, hu, one_mulVec]

theorem iPlus_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {k : ℕ}
    (h : Upper (qf A) k) : iPlus A hA ≤ k :=
  (spectral_index A hA).lower.le h

end ThresholdDistance
