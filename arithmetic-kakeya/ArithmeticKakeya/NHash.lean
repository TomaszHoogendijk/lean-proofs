import ArithmeticKakeya.Ineq14

/-!
# The hashing estimates of Part I §4(b), summed over all hash matrices

Summed forms of `hash_exists` and `step_hash`, so that one matrix can serve two estimates at
once (Part II §3).
-/

open Finset

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

/-- The collision argument, summed over all matrices. -/
theorem hash_sum {Ω γ : Type*} [DecidableEq γ] {p0 r N : ℕ} [Fact p0.Prime] (ν : FinDist Ω)
    (A' : Ω → (Fin N → ZMod p0)) (C : Ω → γ) (G : Ω → Prop) [DecidablePred G] {κ ε : ℝ}
    (hε : 0 ≤ ε) (hκ0 : 0 ≤ κ) (hκ : κ * (p0 : ℝ) ^ r ≤ ε)
    (hG : ∀ x ∈ ν.s, G x → ν.mass (fun y => (A' y, C y)) (A' x, C x) ≤ κ * ν.mass C (C x)) :
    (Fintype.card (Matrix (Fin r) (Fin N) (ZMod p0)) : ℝ) *
        ((∑ x ∈ ν.s.filter G, ν.p x) * (r * Real.log p0) - ε) ≤
      ∑ Φ : Matrix (Fin r) (Fin N) (ZMod p0), ν.Hc (fun x => Φ.mulVec (A' x)) C := by
  classical
  set T : Matrix (Fin r) (Fin N) (ZMod p0) → ℝ := fun Φ =>
    ∑ c ∈ ν.s.image C, ∑ x ∈ ν.s.filter (fun x => C x = c ∧ G x), ν.p x *
      (-Real.log ((∑ y ∈ (ν.s.filter (fun x => C x = c ∧ G x)).filter
          (fun y => Φ.mulVec (A' y) = Φ.mulVec (A' x)), ν.p y) /
        ∑ y ∈ ν.s.filter (fun x => C x = c ∧ G x), ν.p y)) with hT
  have hTle : ∀ Φ, T Φ ≤ ν.Hc (fun x => Φ.mulVec (A' x)) C :=
    fun Φ => Hc_ge_good ν (fun x => Φ.mulVec (A' x)) C G
  set card : ℝ := (Fintype.card (Matrix (Fin r) (Fin N) (ZMod p0)) : ℝ) with hcard
  have hsum : card * ((∑ x ∈ ν.s.filter G, ν.p x) * (r * Real.log p0) - ε) ≤ ∑ Φ, T Φ := by
    simp only [hT]
    rw [Finset.sum_comm]
    have hc : ∀ c ∈ ν.s.image C,
        card * ((∑ x ∈ ν.s.filter (fun x => C x = c ∧ G x), ν.p x) * (r * Real.log p0) -
          ε * ν.mass C c) ≤ ∑ Φ : Matrix (Fin r) (Fin N) (ZMod p0),
          ∑ x ∈ ν.s.filter (fun x => C x = c ∧ G x), ν.p x *
            (-Real.log ((∑ y ∈ (ν.s.filter (fun x => C x = c ∧ G x)).filter
              (fun y => Φ.mulVec (A' y) = Φ.mulVec (A' x)), ν.p y) /
            ∑ y ∈ ν.s.filter (fun x => C x = c ∧ G x), ν.p y)) := by
      intro c _
      refine per_c _ ν.p (fun x hx => ν.pos x (Finset.mem_filter.1 hx).1) A' hε hκ0 hκ
        (ν.mass_nonneg C c) ?_
      intro x hx
      simp only [Finset.mem_filter] at hx
      obtain ⟨hxs, hxc, hxG⟩ := hx
      refine le_trans ?_ ((hG x hxs hxG).trans_eq (by rw [hxc]))
      unfold mass
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y hy _ => (ν.pos y (Finset.mem_filter.1 hy).1).le)
      intro y hy
      simp only [Finset.mem_filter, Prod.mk.injEq] at hy ⊢
      exact ⟨hy.1.1, hy.2, by rw [hy.1.2.1, hxc]⟩
    refine le_trans ?_ (Finset.sum_le_sum hc)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      ν.sum_mass C, mul_one]
    have e : ∑ c ∈ ν.s.image C, ∑ x ∈ ν.s.filter (fun x => C x = c ∧ G x), ν.p x =
        ∑ x ∈ ν.s.filter G, ν.p x := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := ν.s.filter G) (t := ν.s.image C) (g := C)
        (fun x hx => Finset.mem_image_of_mem C (Finset.mem_filter.1 hx).1)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.filter_filter]
      refine Finset.sum_congr (by ext x; simp only [Finset.mem_filter]; tauto) fun _ _ => rfl
    rw [e]
  exact hsum.trans (Finset.sum_le_sum fun Φ _ => hTle Φ)

section stepB2
variable {α ω : Type} [DecidableEq ω] (μ : FinDist α) (W : α → ω) (A D : α → ℝ)

/-- The hashing estimate for `N` copies, summed over all matrices. -/
lemma step_hash_sum {p0 : ℕ} [Fact p0.Prime] (ψ : ℝ → ZMod p0)
    (hinj : Set.InjOn ψ (μ.s.image A : Set ℝ)) (N : ℕ) (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (r : ℕ) (hr : (r : ℝ) * Real.log p0 ≤ N * (μ.Hc A (fun x => (D x, W x)) - 2 * δ)) :
    (Fintype.card (Matrix (Fin r) (Fin N) (ZMod p0)) : ℝ) *
      ((1 - densVar μ W A D / (N * δ ^ 2)) * (r * Real.log p0) - Real.exp (-(N * δ))) ≤
      ∑ Φ : Matrix (Fin r) (Fin N) (ZMod p0), (μ.pw N).Hc (fun f => Φ.mulVec (fun k => ψ (A (f k))))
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
  have hΦ := hash_sum (r := r) ν (fun y k => ψ (A (y k)))
    (fun y => (vec N D y, vec N W y)) G (Real.exp_pos _).le (Real.exp_pos _).le hκε hmassG
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hΦ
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

end AK
