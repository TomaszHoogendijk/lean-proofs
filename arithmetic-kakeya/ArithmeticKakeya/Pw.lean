import ArithmeticKakeya.Cond

/-!
# Independent copies: the `N`-fold product of a finite law

Masses and entropies of coordinatewise variables, and Chebyshev's inequality for sums of a
coordinatewise function (used for the limit argument of Part I §4(b)).
-/

open Finset

noncomputable section

set_option linter.unusedSectionVars false

namespace KT.FinDist

variable {α β : Type*} [DecidableEq β]

/-- `N` independent copies of `μ`. -/
def pw (μ : FinDist α) (N : ℕ) : FinDist (Fin N → α) where
  s := Fintype.piFinset (fun _ => μ.s)
  p f := ∏ i, μ.p (f i)
  pos := fun f hf => Finset.prod_pos fun i _ => μ.pos _ (Fintype.mem_piFinset.1 hf i)
  sum_one := by
    rw [← Finset.prod_univ_sum (t := fun _ => μ.s) (f := fun _ x => μ.p x)]
    simp [μ.sum_one]

variable (μ : FinDist α) (N : ℕ)

lemma pw_mem {f : Fin N → α} : f ∈ (μ.pw N).s ↔ ∀ i, f i ∈ μ.s := Fintype.mem_piFinset

/-- The vector of the values of `X` on the copies. -/
def vec (X : α → β) : (Fin N → α) → (Fin N → β) := fun f i => X (f i)

lemma pw_mass (X : α → β) (b : Fin N → β) :
    (μ.pw N).mass (vec N X) b = ∏ i, μ.mass X (b i) := by
  unfold mass
  have e : (μ.pw N).s.filter (fun f => vec N X f = b) =
      Fintype.piFinset (fun i => μ.s.filter (fun x => X x = b i)) := by
    ext f
    simp only [Finset.mem_filter, Fintype.mem_piFinset, pw, vec, funext_iff]
    constructor
    · rintro ⟨h1, h2⟩ i; exact ⟨h1 i, h2 i⟩
    · intro h; exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  rw [e, Finset.prod_univ_sum (t := fun i => μ.s.filter (fun x => X x = b i))
    (f := fun _ x => μ.p x)]
  rfl

lemma pw_sum_coord (g : α → ℝ) (i : Fin N) :
    ∑ f ∈ (μ.pw N).s, (μ.pw N).p f * g (f i) = ∑ x ∈ μ.s, μ.p x * g x := by
  have e : ∀ f : Fin N → α, (μ.pw N).p f * g (f i) =
      ∏ k, (μ.p (f k) * if k = i then g (f k) else 1) := by
    intro f
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i (fun k => g (f k))]
    simp [pw]
  simp_rw [e]
  rw [show (μ.pw N).s = Fintype.piFinset (fun _ => μ.s) from rfl,
    ← Finset.prod_univ_sum (t := fun _ => μ.s)
    (f := fun k x => μ.p x * if k = i then g x else 1)]
  have e2 : ∀ k, ∑ x ∈ μ.s, μ.p x * (if k = i then g x else 1) =
      if k = i then ∑ x ∈ μ.s, μ.p x * g x else 1 := by
    intro k
    split_ifs
    · rfl
    · simp [μ.sum_one]
  simp_rw [e2]
  rw [Finset.prod_ite_eq' Finset.univ i]
  simp

lemma pw_sum_coord2 (g h : α → ℝ) {i k : Fin N} (hik : i ≠ k) :
    ∑ f ∈ (μ.pw N).s, (μ.pw N).p f * (g (f i) * h (f k)) =
      (∑ x ∈ μ.s, μ.p x * g x) * ∑ x ∈ μ.s, μ.p x * h x := by
  have e : ∀ f : Fin N → α, (μ.pw N).p f * (g (f i) * h (f k)) =
      ∏ l, (μ.p (f l) * if l = i then g (f l) else if l = k then h (f l) else 1) := by
    intro f
    rw [Finset.prod_mul_distrib]
    have : ∏ l, (if l = i then g (f l) else if l = k then h (f l) else 1) = g (f i) * h (f k) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.2 ⟨hik.symm, Finset.mem_univ k⟩)]
      rw [Finset.prod_eq_one]
      · simp [hik.symm]
      · intro l hl
        simp only [Finset.mem_erase] at hl
        simp [hl.1, hl.2.1]
    rw [this]; rfl
  simp_rw [e]
  rw [show (μ.pw N).s = Fintype.piFinset (fun _ => μ.s) from rfl,
    ← Finset.prod_univ_sum (t := fun _ => μ.s)
    (f := fun l x => μ.p x * if l = i then g x else if l = k then h x else 1)]
  have e2 : ∀ l, ∑ x ∈ μ.s, μ.p x * (if l = i then g x else if l = k then h x else 1) =
      if l = i then ∑ x ∈ μ.s, μ.p x * g x else if l = k then ∑ x ∈ μ.s, μ.p x * h x else 1 := by
    intro l
    split_ifs
    · rfl
    · rfl
    · simp [μ.sum_one]
  simp_rw [e2]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) _
    (Finset.mem_erase.2 ⟨hik.symm, Finset.mem_univ k⟩)]
  rw [Finset.prod_eq_one]
  · simp [hik.symm]
  · intro l hl
    simp only [Finset.mem_erase] at hl
    simp [hl.1, hl.2.1]

/-- Entropy of the copies is additive. -/
lemma pw_H (X : α → β) : (μ.pw N).H (vec N X) = N * μ.H X := by
  rw [H_eq, H_eq]
  have e : ∀ f ∈ (μ.pw N).s, (μ.pw N).p f * Real.log ((μ.pw N).mass (vec N X) (vec N X f)) =
      ∑ i, (μ.pw N).p f * Real.log (μ.mass X (X (f i))) := by
    intro f hf
    rw [pw_mass, Real.log_prod, Finset.mul_sum]
    · rfl
    · intro i _
      exact (μ.mass_pos X ((pw_mem μ N).1 hf i)).ne'
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  simp_rw [pw_sum_coord μ N (fun x => Real.log (μ.mass X (X x)))]
  simp

/-- Chebyshev's inequality for a sum over the copies. -/
lemma pw_cheb (g : α → ℝ) {δ : ℝ} (hδ : 0 < δ) (hN : 0 < N) :
    ∑ f ∈ (μ.pw N).s.filter (fun f => ∑ i, g (f i) < N * ((∑ x ∈ μ.s, μ.p x * g x) - δ)),
        (μ.pw N).p f ≤
      (∑ x ∈ μ.s, μ.p x * (g x - ∑ y ∈ μ.s, μ.p y * g y) ^ 2) / (N * δ ^ 2) := by
  set E := ∑ x ∈ μ.s, μ.p x * g x with hE
  set h : α → ℝ := fun x => g x - E with hh
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hEh : ∑ x ∈ μ.s, μ.p x * h x = 0 := by
    simp only [hh, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, μ.sum_one, one_mul]
    ring
  -- second moment of the centred sum
  have hS2 : ∑ f ∈ (μ.pw N).s, (μ.pw N).p f * (∑ i, h (f i)) ^ 2 =
      N * ∑ x ∈ μ.s, μ.p x * h x ^ 2 := by
    have e1 : ∀ f, (μ.pw N).p f * (∑ i, h (f i)) ^ 2 =
        ∑ i, ∑ k, (μ.pw N).p f * (h (f i) * h (f k)) := by
      intro f
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
    simp_rw [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ i, ∑ f ∈ (μ.pw N).s, ∑ k, (μ.pw N).p f * (h (f i) * h (f k)) =
        ∑ x ∈ μ.s, μ.p x * h x ^ 2 := by
      intro i
      rw [Finset.sum_comm]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have e3 : ∀ k ∈ Finset.univ.erase i,
          ∑ f ∈ (μ.pw N).s, (μ.pw N).p f * (h (f i) * h (f k)) = 0 := by
        intro k hk
        rw [pw_sum_coord2 μ N h h (Finset.mem_erase.1 hk).1.symm, hEh, zero_mul]
      rw [Finset.sum_eq_zero e3, add_zero]
      have := pw_sum_coord μ N (fun x => h x ^ 2) i
      simp only [sq] at this ⊢
      exact this
    simp_rw [e2]
    simp
  -- Markov on the square
  have key : ∀ f ∈ (μ.pw N).s.filter (fun f => ∑ i, g (f i) < N * (E - δ)),
      (μ.pw N).p f ≤ (μ.pw N).p f * (∑ i, h (f i)) ^ 2 / (N * δ) ^ 2 := by
    intro f hf
    rw [Finset.mem_filter] at hf
    have hp := (μ.pw N).pos f hf.1
    have hs : ∑ i, h (f i) = ∑ i, g (f i) - N * E := by
      simp [hh, Finset.sum_sub_distrib]
    have hlt : N * δ < -(∑ i, h (f i)) := by rw [hs]; nlinarith [hf.2]
    have hsq : (N * δ) ^ 2 ≤ (∑ i, h (f i)) ^ 2 := by
      have h0 : 0 ≤ N * δ := by positivity
      nlinarith
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hsq hp.le |>.trans_eq' (by ring)
  calc _ ≤ ∑ f ∈ (μ.pw N).s.filter (fun f => ∑ i, g (f i) < N * (E - δ)),
        (μ.pw N).p f * (∑ i, h (f i)) ^ 2 / (N * δ) ^ 2 := Finset.sum_le_sum key
    _ ≤ ∑ f ∈ (μ.pw N).s, (μ.pw N).p f * (∑ i, h (f i)) ^ 2 / (N * δ) ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro f hf _
        have := (μ.pw N).pos f hf
        positivity
    _ = N * (∑ x ∈ μ.s, μ.p x * h x ^ 2) / (N * δ) ^ 2 := by rw [← Finset.sum_div, hS2]
    _ = (∑ x ∈ μ.s, μ.p x * h x ^ 2) / (N * δ ^ 2) := by field_simp

end KT.FinDist
