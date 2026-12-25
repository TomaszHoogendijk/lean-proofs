import ArithmeticKakeya.Hash
import ArithmeticKakeya.Sep
import ArithmeticKakeya.PartAFinal

/-!
# Inequality (14) by the hashing limit (Part I §4(b))

`d·H(D|W) + (a-1-d)·H(A|D,W) ≤ (a-1)·m` from the scalar output claim `Out n a d`.
This file: the deterministic step for one number of copies and one hash matrix.
-/

open Finset

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

section helpers
variable {α β γ ω : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq ω] (μ : FinDist α)

lemma Hc_swap (X : α → β) (Z : α → γ) (W : α → ω) :
    μ.Hc (fun x => (X x, Z x)) W = μ.Hc (fun x => (Z x, X x)) W :=
  μ.Hc_congr_of_det W (fun p => (p.1.2, p.1.1)) (fun p => (p.1.2, p.1.1))
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- `H(X | W, Z) = H(X | W) + H(Z | W, X) - H(Z | W)`. -/
lemma Hc_cond_split (X : α → β) (Z : α → γ) (W : α → ω) :
    μ.Hc X (fun x => (W x, Z x)) = μ.Hc X W + μ.Hc Z (fun x => (W x, X x)) - μ.Hc Z W := by
  have h1 := μ.Hc_chain X Z W
  have h2 := μ.Hc_chain Z X W
  rw [Hc_swap μ X Z W] at h1
  linarith

/-- Entropy of copies, conditional form. -/
lemma pw_Hc (N : ℕ) (X : α → β) (W : α → ω) :
    (μ.pw N).Hc (vec N X) (vec N W) = N * μ.Hc X W := by
  unfold Hc
  rw [(μ.pw N).H_eq_of_det (X := fun f => (vec N X f, vec N W f))
    (Y := vec N (fun x => (X x, W x))) (fun p i => (p.1 i, p.2 i))
    (fun v => (fun i => (v i).1, fun i => (v i).2)) (fun _ _ => rfl) (fun _ _ => rfl),
    pw_H, pw_H]
  ring

end helpers

section stepA
variable {n : ℕ} {a d : ℝ} {α ω : Type} [DecidableEq ω] (μ : FinDist α) (W : α → ω)
  (A D : α → ℝ) (j : ℕ) (m : ℝ)

/-- One number of copies `N` and one matrix `Φ`: the scalar estimate under the enlarged
condition. `L` is a lower bound for `H(Φ ψ(A^N) | D^N, W^N)`. -/
lemma step_one (hO : Out n a d) (hd : 0 ≤ d) (hcap : Cap μ W A D (Q n j) j m)
    {p0 : ℕ} [Fact p0.Prime] (ψ : ℝ → ZMod p0)
    (hφ : ∀ t : ℚ, t.den ≤ Q n j → ∃ φ : ℝ → ZMod p0, ∀ a ∈ μ.s.image A ∪ μ.s.image D,
      ∀ d ∈ μ.s.image A ∪ μ.s.image D,
        φ (a + (t : ℝ) * d) = ψ a + ((t.num : ZMod p0) * ((t.den : ℕ) : ZMod p0)⁻¹) * ψ d)
    (N r : ℕ) (Φ : Matrix (Fin r) (Fin N) (ZMod p0)) (L : ℝ)
    (hL : L ≤ (μ.pw N).Hc (fun f => Φ.mulVec (fun k => ψ (A (f k))))
      (fun f => (vec N D f, vec N W f))) :
    d * (N * μ.Hc D W + L - 2 * (r * Real.log p0)) ≤ (a - 1) * (N * m - L) := by
  classical
  set ν := μ.pw N with hν
  set S := μ.s.image A ∪ μ.s.image D with hS
  set A' : (Fin N → α) → (Fin N → ZMod p0) := fun f k => ψ (A (f k)) with hA'
  set D' : (Fin N → α) → (Fin N → ZMod p0) := fun f k => ψ (D (f k)) with hD'
  set Cn := fun f => (Φ.mulVec (A' f), Φ.mulVec (D' f)) with hCn
  set W' := fun f => (vec N W f, Cn f) with hW'
  -- the real encoding
  set Z : Finset (Fin N → ℝ) := ((ν.s.image (vec N D) ×ˢ ν.s.image (vec N D)).filter
    (fun p => p.1 ≠ p.2)).image (fun p => p.1 - p.2) with hZ
  obtain ⟨ℓ, hℓ⟩ := exists_sep (K := ℝ) Z (by
    intro z hz
    simp only [hZ, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hz
    obtain ⟨p, ⟨_, hp⟩, rfl⟩ := hz
    exact sub_ne_zero.2 hp)
  have hℓinj : Set.InjOn ℓ (ν.s.image (vec N D) : Set (Fin N → ℝ)) := by
    intro u hu u' hu' h
    by_contra hne
    apply hℓ (u - u') (by
      simp only [hZ, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
      exact ⟨(u, u'), ⟨⟨Finset.mem_image.1 (Finset.mem_coe.1 hu), Finset.mem_image.1 (Finset.mem_coe.1 hu')⟩, hne⟩, rfl⟩)
    rw [map_sub, h, sub_self]
  -- the bound `L` in the two orders of the condition
  have hL' : L ≤ ν.Hc (fun f => Φ.mulVec (A' f)) (fun f => (vec N W f, vec N D f)) := by
    refine hL.trans (le_of_eq ?_)
    exact ν.Hc_cond_congr (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) (fun _ _ => rfl)
      (fun _ _ => rfl)
  -- the cap for the encoded pair
  have hcap' : Cap ν W' (fun f => ℓ (vec N A f)) (fun f => ℓ (vec N D f)) (Q n j) j
      (N * m - L) := by
    obtain ⟨J, hJ, hc⟩ := hcap
    refine ⟨J, hJ, fun t ht htJ => ?_⟩
    have htd : t.den ≤ Q n j := (den_le_ht t).trans (mem_Qset.1 ht)
    obtain ⟨φ, hφt⟩ := hφ t htd
    set tb : ZMod p0 := (t.num : ZMod p0) * ((t.den : ℕ) : ZMod p0)⁻¹ with htb
    set Xt := vec N (Pt A D t) with hXt
    set Zt := fun f => Φ.mulVec (A' f) + tb • Φ.mulVec (D' f) with hZt
    have e1 : ν.Hc (Pt (fun f => ℓ (vec N A f)) (fun f => ℓ (vec N D f)) t) W' ≤
        ν.Hc Xt W' := by
      refine ν.Hc_le_of_det W' (fun p => ℓ p.1) (fun f _ => ?_)
      simp only [Pt, hXt]
      rw [show vec N (Pt A D t) f = vec N A f + (t : ℝ) • vec N D f from
        by ext i; simp [vec, Pt], map_add, map_smul, smul_eq_mul]
    have e2 : ν.Hc Xt W' ≤ ν.Hc Xt (fun f => (vec N W f, Zt f)) :=
      ν.Hc_anti (fun w => (w.1, w.2.1 + tb • w.2.2)) (fun _ _ => rfl)
    have e3 : ν.Hc Xt (fun f => (vec N W f, Zt f)) =
        ν.Hc Xt (vec N W) + ν.Hc Zt (fun f => (vec N W f, Xt f)) - ν.Hc Zt (vec N W) :=
      Hc_cond_split ν Xt Zt (vec N W)
    have e4 : ν.Hc Zt (fun f => (vec N W f, Xt f)) = 0 := by
      refine ν.Hc_of_det Zt _ (fun p => Φ.mulVec (fun k => φ (p.2 k))) (fun f hf => ?_)
      have hf' := (pw_mem μ N).1 hf
      simp only [hZt, hA', hD', hXt, vec, Pt]
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add]
      congr 1
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hφt (A (f k)) (Finset.mem_union_left _ (Finset.mem_image_of_mem A (hf' k)))
        (D (f k)) (Finset.mem_union_right _ (Finset.mem_image_of_mem D (hf' k)))]
    have e5 : L ≤ ν.Hc Zt (vec N W) := by
      refine hL'.trans (le_trans (le_of_eq ?_) (ν.Hc_le_Hc Zt (vec N W) (vec N D)))
      exact ν.Hc_congr_of_det _ (fun p => p.1 - tb • Φ.mulVec (fun k => ψ (p.2.2 k)))
        (fun p => p.1 + tb • Φ.mulVec (fun k => ψ (p.2.2 k)))
        (fun f _ => by simp [hZt, hD', vec]) (fun f _ => by simp [hZt, hD', vec])
    have e6 : ν.Hc Xt (vec N W) ≤ N * m := by
      rw [hν, hXt, pw_Hc]
      exact mul_le_mul_of_nonneg_left (hc t ht htJ) (Nat.cast_nonneg N)
    linarith
  have hout := out_any hO ν W' (fun f => ℓ (vec N A f)) (fun f => ℓ (vec N D f)) j _ hcap'
  -- lower bound for the direction
  have f1 : ν.Hc (fun f => ℓ (vec N D f)) W' = ν.Hc (vec N D) W' := by
    refine ν.Hc_congr_of_det W' (fun p => ℓ p.1)
      (fun p => Function.invFunOn ℓ (ν.s.image (vec N D) : Set (Fin N → ℝ)) p.1)
      (fun _ _ => rfl) (fun f hf => ?_)
    exact (hℓinj.leftInvOn_invFunOn (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hf))).symm
  have f2 : ν.Hc (vec N D) W' =
      ν.Hc (vec N D) (vec N W) + ν.Hc Cn (fun f => (vec N W f, vec N D f)) - ν.Hc Cn (vec N W) :=
    Hc_cond_split ν (vec N D) Cn (vec N W)
  have f3 : ν.Hc Cn (fun f => (vec N W f, vec N D f)) =
      ν.Hc (fun f => Φ.mulVec (A' f)) (fun f => (vec N W f, vec N D f)) :=
    ν.Hc_congr_of_det _ (fun p => (p.1, Φ.mulVec (fun k => ψ (p.2.2 k)))) (fun p => p.1.1)
      (fun _ _ => rfl) (fun _ _ => rfl)
  have f4 : ν.Hc Cn (vec N W) ≤ 2 * (r * Real.log p0) := by
    refine (ν.Hc_le_H Cn (vec N W)).trans ((ν.H_le_log_card Cn).trans ?_)
    have hc1 : ((ν.s.image Cn).card : ℝ) ≤ (p0 : ℝ) ^ r * (p0 : ℝ) ^ r := by
      have := Finset.card_le_univ (ν.s.image Cn)
      simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
      exact_mod_cast this
    have hpos : (0 : ℝ) < (ν.s.image Cn).card := by
      exact_mod_cast (ν.s_nonempty.image Cn).card_pos
    calc Real.log (ν.s.image Cn).card ≤ Real.log ((p0 : ℝ) ^ r * (p0 : ℝ) ^ r) :=
          Real.log_le_log hpos hc1
      _ = 2 * (r * Real.log p0) := by
          have : (0 : ℝ) < p0 := by exact_mod_cast (Fact.out : p0.Prime).pos
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring
  have f5 : ν.Hc (vec N D) (vec N W) = N * μ.Hc D W := pw_Hc μ N D W
  have hlow : N * μ.Hc D W + L - 2 * (r * Real.log p0) ≤
      ν.Hc (fun f => ℓ (vec N D f)) W' := by
    rw [f1, f2, f3, f5]; linarith
  exact (mul_le_mul_of_nonneg_left hlow hd).trans hout

end stepA

section stepB
variable {α β ω : Type*} [DecidableEq β] [DecidableEq ω] (μ : FinDist α)

/-- Conditional entropy as the mean of the information density. -/
lemma Hc_eq_dens (X : α → β) (W : α → ω) :
    μ.Hc X W = ∑ x ∈ μ.s, μ.p x *
      (-Real.log (μ.mass (fun y => (X y, W y)) (X x, W x) / μ.mass W (W x))) := by
  unfold Hc
  rw [μ.H_eq (fun y => (X y, W y)), μ.H_eq W]
  rw [neg_sub_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Real.log_div (μ.mass_pos (fun y => (X y, W y)) hx).ne' (μ.mass_pos W hx).ne']
  ring

end stepB

section stepB2
variable {α ω : Type} [DecidableEq ω] (μ : FinDist α) (W : α → ω) (A D : α → ℝ)

/-- The information density of `A` given `(D, W)`. -/
def dens (x : α) : ℝ :=
  -Real.log (μ.mass (fun y => (A y, (D y, W y))) (A x, (D x, W x)) /
    μ.mass (fun y => (D y, W y)) (D x, W x))

/-- Its variance. -/
def densVar : ℝ :=
  ∑ x ∈ μ.s, μ.p x * (dens μ W A D x - ∑ y ∈ μ.s, μ.p y * dens μ W A D y) ^ 2

lemma Hc_eq_sum_dens : μ.Hc A (fun x => (D x, W x)) = ∑ x ∈ μ.s, μ.p x * dens μ W A D x :=
  Hc_eq_dens μ A (fun x => (D x, W x))

/-- The hashing estimate for `N` copies. -/
lemma step_hash {p0 : ℕ} [Fact p0.Prime] (ψ : ℝ → ZMod p0)
    (hinj : Set.InjOn ψ (μ.s.image A : Set ℝ)) (N : ℕ) (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (r : ℕ) (hr : (r : ℝ) * Real.log p0 ≤ N * (μ.Hc A (fun x => (D x, W x)) - 2 * δ)) :
    ∃ Φ : Matrix (Fin r) (Fin N) (ZMod p0),
      (1 - densVar μ W A D / (N * δ ^ 2)) * (r * Real.log p0) - Real.exp (-(N * δ)) ≤
        (μ.pw N).Hc (fun f => Φ.mulVec (fun k => ψ (A (f k))))
          (fun f => (vec N D f, vec N W f)) := by
  classical
  set ν := μ.pw N with hν
  set ω0 := μ.Hc A (fun x => (D x, W x)) with hω0
  set i := dens μ W A D with hi
  set G : (Fin N → α) → Prop := fun f => ¬ (∑ k, i (f k) < N * (ω0 - δ)) with hG
  set κ := Real.exp (-(N * (ω0 - δ))) with hκ
  have hp1 : (1 : ℝ) < p0 := by exact_mod_cast (Fact.out : p0.Prime).one_lt
  have hlog : 0 < Real.log p0 := Real.log_pos hp1
  have hκε : κ * (p0 : ℝ) ^ r ≤ Real.exp (-(N * δ)) := by
    have e : (p0 : ℝ) ^ r = Real.exp (r * Real.log p0) := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
    rw [e, hκ, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hmassG : ∀ f ∈ ν.s, G f →
      ν.mass (fun y => ((fun k => ψ (A (y k))), (vec N D y, vec N W y)))
        ((fun k => ψ (A (f k))), (vec N D f, vec N W f)) ≤
      κ * ν.mass (fun y => (vec N D y, vec N W y)) (vec N D f, vec N W f) := by
    intro f hf hGf
    have hf' := (pw_mem μ N).1 hf
    -- rewrite both masses as products
    have m1 : ν.mass (fun y => ((fun k => ψ (A (y k))), (vec N D y, vec N W y)))
        ((fun k => ψ (A (f k))), (vec N D f, vec N W f)) =
        ∏ k, μ.mass (fun y => (A y, (D y, W y))) (A (f k), (D (f k), W (f k))) := by
      rw [ν.mass_eq_of_det (X := fun y => ((fun k => ψ (A (y k))), (vec N D y, vec N W y)))
        (Y := vec N (fun y => (A y, (D y, W y))))
        (F := fun p k => (Function.invFunOn ψ (μ.s.image A : Set ℝ) (p.1 k), (p.2.1 k, p.2.2 k)))
        (G := fun v => ((fun k => ψ (v k).1), (fun k => (v k).2.1, fun k => (v k).2.2)))
        (fun y hy => ?_) (fun y hy => rfl) hf, hν, pw_mass]
      · rfl
      · have hy' := (pw_mem μ N).1 hy
        ext k
        · exact (hinj.leftInvOn_invFunOn (Finset.mem_coe.2
            (Finset.mem_image_of_mem A (hy' k)))).symm
        · rfl
        · rfl
    have m2 : ν.mass (fun y => (vec N D y, vec N W y)) (vec N D f, vec N W f) =
        ∏ k, μ.mass (fun y => (D y, W y)) (D (f k), W (f k)) := by
      rw [ν.mass_eq_of_det (X := fun y => (vec N D y, vec N W y))
        (Y := vec N (fun y => (D y, W y))) (F := fun p k => (p.1 k, p.2 k))
        (G := fun v => (fun k => (v k).1, fun k => (v k).2))
        (fun y hy => rfl) (fun y hy => rfl) hf, hν, pw_mass]
      rfl
    rw [m1, m2]
    have hk : ∀ k, μ.mass (fun y => (A y, (D y, W y))) (A (f k), (D (f k), W (f k))) =
        μ.mass (fun y => (D y, W y)) (D (f k), W (f k)) * Real.exp (-i (f k)) := by
      intro k
      have h1 := μ.mass_pos (fun y => (A y, (D y, W y))) (hf' k)
      have h2 := μ.mass_pos (fun y => (D y, W y)) (hf' k)
      simp only [hi, dens, neg_neg]
      rw [Real.exp_log (div_pos h1 h2)]
      field_simp
    simp_rw [hk]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun k _ => μ.mass_nonneg _ _)
    rw [hκ, Finset.sum_neg_distrib]
    refine Real.exp_le_exp.2 ?_
    simp only [hG, not_lt] at hGf
    linarith
  obtain ⟨Φ, hΦ⟩ := hash_exists (r := r) ν (fun y k => ψ (A (y k)))
    (fun y => (vec N D y, vec N W y)) G (Real.exp_pos _).le (Real.exp_pos _).le hκε hmassG
  refine ⟨Φ, le_trans ?_ hΦ⟩
  -- the good set has probability at least `1 - Var/(N δ²)`
  have hcheb := pw_cheb μ N i hδ hN
  rw [← Hc_eq_sum_dens μ W A D] at hcheb
  have hsplit := Finset.sum_filter_add_sum_filter_not ν.s G ν.p
  rw [ν.sum_one] at hsplit
  have hbad : ∑ x ∈ ν.s.filter (fun f => ¬ G f), ν.p x ≤ densVar μ W A D / (N * δ ^ 2) := by
    have e : ν.s.filter (fun f => ¬ G f) =
        (μ.pw N).s.filter (fun f => ∑ k, i (f k) < N * (ω0 - δ)) := by
      ext f; simp [hG, hν]
    rw [e]
    refine hcheb.trans (le_of_eq ?_)
    simp only [densVar, hi]
    rw [← Hc_eq_sum_dens μ W A D]
  have hR : 0 ≤ (r : ℝ) * Real.log p0 := by positivity
  have : (1 - densVar μ W A D / (N * δ ^ 2)) ≤ ∑ x ∈ ν.s.filter G, ν.p x := by linarith
  have := mul_le_mul_of_nonneg_right this hR
  linarith

end stepB2

/-- **Inequality (14)** (Part I §4(b)): from the scalar output claim at height `Q n j`,
`d·H(D|W) + (a-1-d)·H(A|D,W) ≤ (a-1)·m`, i.e. `p H(D) + (1-p) H(A|D) ≤ m` with
`p = d/(a-1)`. -/
theorem ineq14 {n : ℕ} {a d : ℝ} (hO : Out n a d) (hd : 0 ≤ d) (hda : d ≤ a - 1)
    {α ω : Type} [DecidableEq ω] (μ : FinDist α) (W : α → ω) (A D : α → ℝ) (j : ℕ) (m : ℝ)
    (hcap : Cap μ W A D (Q n j) j m) :
    d * μ.Hc D W + (a - 1 - d) * μ.Hc A (fun x => (D x, W x)) ≤ (a - 1) * m := by
  classical
  set h := μ.Hc D W with hh
  set ω0 := μ.Hc A (fun x => (D x, W x)) with hω0
  set c := a - 1 - d with hc
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have hbase : d * h ≤ (a - 1) * m := out_any hO μ W A D j m hcap
  have hω0' : 0 ≤ ω0 := μ.Hc_nonneg _ _
  rcases hω0'.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, add_zero]; exact hbase
  obtain ⟨p0, hp0, ψ, hP, hinj, hφ⟩ := exists_hash (μ.s.image A ∪ μ.s.image D) (Q n j)
  haveI := Fact.mk hp0
  have hinjA : Set.InjOn ψ (μ.s.image A : Set ℝ) :=
    hinj.mono (by intro x hx; simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hx)
  have hp1 : (1 : ℝ) < p0 := by exact_mod_cast hp0.one_lt
  have hlog : 0 < Real.log p0 := Real.log_pos hp1
  set V := densVar μ W A D with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun x hx =>
    mul_nonneg (μ.pos x hx).le (sq_nonneg _)
  refine le_of_forall_pos_lt_add fun η hη => ?_
  set δ := min (ω0 / 4) (η / (8 * (c + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ1 : δ ≤ ω0 / 4 := min_le_left _ _
  have hδ2 : δ ≤ η / (8 * (c + 1)) := min_le_right _ _
  have hcδ : c * (2 * δ) ≤ η / 4 := by
    have : c * (2 * δ) ≤ (c + 1) * (2 * (η / (8 * (c + 1)))) := by
      apply mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have e : (c + 1) * (2 * (η / (8 * (c + 1)))) = η / 4 := by field_simp; ring
    linarith
  set K := (a - 1 + d) * (V * ω0 / δ ^ 2 + 1) + c * Real.log p0 with hK
  have hK0 : 0 ≤ K := by
    rw [hK]
    have : 0 ≤ a - 1 + d := by linarith
    positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * K / η)
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hN0 : 0 < N := by exact_mod_cast hNpos
  have hNK : K < N * (η / 4) := by
    rw [div_lt_iff₀ hη] at hN; linarith
  -- the number of rows
  set x := (N : ℝ) * (ω0 - 2 * δ) / Real.log p0 with hx
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg hNpos.le (by linarith)) hlog.le
  set r := ⌊x⌋₊ with hr
  set R := (r : ℝ) * Real.log p0 with hR
  have hR1 : R ≤ N * (ω0 - 2 * δ) := by
    have := Nat.floor_le hx0
    rw [hR, ← le_div_iff₀ hlog]; exact this
  have hR2 : N * (ω0 - 2 * δ) - Real.log p0 ≤ R := by
    have := Nat.lt_floor_add_one x
    rw [← hr] at this
    have h2 : x * Real.log p0 = N * (ω0 - 2 * δ) := by rw [hx]; field_simp
    nlinarith
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  obtain ⟨Φ, hΦ⟩ := step_hash μ W A D ψ hinjA N hN0 hδ0 r hR1
  have hA := step_one μ W A D j m hO hd hcap ψ hφ N r Φ _ hΦ
  rw [← hR] at hA
  -- bookkeeping
  set g := V / (N * δ ^ 2) with hg
  have hε1 : Real.exp (-(N * δ)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hε0 : 0 ≤ Real.exp (-(N * δ)) := (Real.exp_pos _).le
  have hgR : g * R ≤ V * ω0 / δ ^ 2 := by
    rw [hg]
    have : R ≤ N * ω0 := by nlinarith
    calc V / (N * δ ^ 2) * R ≤ V / (N * δ ^ 2) * (N * ω0) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = V * ω0 / δ ^ 2 := by field_simp
  have hg0 : 0 ≤ g := by positivity
  have had : 0 ≤ a - 1 + d := by linarith
  -- d (N h + L - 2R) ≤ (a-1)(N m - L) with L = (1-g)R - ε
  have key : N * (d * h + c * ω0) ≤ N * ((a - 1) * m) + N * (c * (2 * δ)) + K := by
    have e1 : (a - 1 + d) * (g * R + Real.exp (-(N * δ))) ≤ (a - 1 + d) * (V * ω0 / δ ^ 2 + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) had
    have e2 : c * (N * (ω0 - 2 * δ) - Real.log p0) ≤ c * R := mul_le_mul_of_nonneg_left hR2 hc0
    rw [hK]
    nlinarith
  have : N * (d * h + c * ω0) < N * ((a - 1) * m + η) := by nlinarith
  exact lt_of_mul_lt_mul_left this hNpos.le

end AK
