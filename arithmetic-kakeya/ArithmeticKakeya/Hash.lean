import ArithmeticKakeya.Pw
import ArithmeticKakeya.HashCount

/-!
# The collision argument of Part I §4(b)

If, on a "good" event, every atom of `A'` given `C` has conditional mass at most `κ`, then some
linear map `Φ : 𝔽_p^N → 𝔽_p^r` keeps `H(Φ A' | C) ≥ P(good) · r log p - ε` when `κ p^r ≤ ε`.
-/

open Finset

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

lemma sum_mul_log_le {ι : Type*} (t : Finset ι) (w m : ι → ℝ) (hw : ∀ i ∈ t, 0 ≤ w i)
    (h1 : ∑ i ∈ t, w i = 1) (hm : ∀ i ∈ t, 0 < m i) :
    ∑ i ∈ t, w i * Real.log (m i) ≤ Real.log (∑ i ∈ t, w i * m i) := by
  have := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum hw h1 (fun i hi => Set.mem_Ioi.2 (hm i hi))
  simpa only [smul_eq_mul] using this

section drop
variable {Ω β γ : Type*} [DecidableEq β] [DecidableEq γ] (ν : FinDist Ω) (Z : Ω → β)
  (C : Ω → γ) (G : Ω → Prop) [DecidablePred G]

/-- Keeping only the good points in `H(Z | C)`. -/
lemma Hc_ge_good :
    ∑ c ∈ ν.s.image C, ∑ x ∈ ν.s.filter (fun x => C x = c ∧ G x), ν.p x *
      (-Real.log ((∑ y ∈ (ν.s.filter (fun x => C x = c ∧ G x)).filter (fun y => Z y = Z x),
          ν.p y) / ∑ y ∈ ν.s.filter (fun x => C x = c ∧ G x), ν.p y)) ≤ ν.Hc Z C := by
  classical
  set g : Ω → γ × Bool := fun x => (C x, decide (G x)) with hg
  have h1 : ν.Hc Z g ≤ ν.Hc Z C := ν.Hc_anti Prod.fst (fun _ _ => rfl)
  refine le_trans ?_ h1
  have mZW : ∀ x ∈ ν.s, 0 < ν.mass (fun y => (Z y, g y)) (Z x, g x) :=
    fun x hx => ν.mass_pos (fun y => (Z y, g y)) hx
  have mW : ∀ x ∈ ν.s, 0 < ν.mass g (g x) := fun x hx => ν.mass_pos g hx
  have hle : ∀ x ∈ ν.s, ν.mass (fun y => (Z y, g y)) (Z x, g x) ≤ ν.mass g (g x) := by
    intro x hx
    unfold mass
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y hy _ => (ν.pos y (Finset.mem_filter.1 hy).1).le)
    intro y hy
    simp only [Finset.mem_filter, Prod.mk.injEq] at hy ⊢
    exact ⟨hy.1, hy.2.2⟩
  have e2 : ν.Hc Z g = ∑ x ∈ ν.s, ν.p x *
      (-Real.log (ν.mass (fun y => (Z y, g y)) (Z x, g x) / ν.mass g (g x))) := by
    unfold Hc
    rw [H_eq, H_eq, neg_sub_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Real.log_div (mZW x hx).ne' (mW x hx).ne']
    ring
  rw [e2]
  have nn : ∀ x ∈ ν.s, 0 ≤ ν.p x *
      (-Real.log (ν.mass (fun y => (Z y, g y)) (Z x, g x) / ν.mass g (g x))) := by
    intro x hx
    refine mul_nonneg (ν.pos x hx).le ?_
    rw [neg_nonneg]
    exact Real.log_nonpos (div_nonneg (mZW x hx).le (mW x hx).le)
      ((div_le_one (mW x hx)).2 (hle x hx))
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset G ν.s)
    (fun x hx _ => nn x hx))
  rw [← Finset.sum_fiberwise_of_maps_to (s := ν.s.filter G) (t := ν.s.image C) (g := C)
    (fun x hx => Finset.mem_image_of_mem C (Finset.mem_filter.1 hx).1)]
  refine le_of_eq (Finset.sum_congr rfl fun c _ => ?_)
  rw [Finset.filter_filter]
  refine Finset.sum_congr (by ext x; simp only [Finset.mem_filter]; tauto) fun x hx => ?_
  simp only [Finset.mem_filter] at hx
  obtain ⟨hxs, hxG, hxc⟩ := hx
  have eA : ∑ y ∈ (ν.s.filter (fun x => C x = c ∧ G x)).filter (fun y => Z y = Z x), ν.p y =
      ν.mass (fun y => (Z y, g y)) (Z x, g x) := by
    unfold mass
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simp only [Finset.mem_filter, hg, Prod.mk.injEq, decide_eq_decide, hxc]
    constructor
    · rintro ⟨⟨hy, h2, h3⟩, h1⟩; exact ⟨hy, h1, h2, ⟨fun _ => hxG, fun _ => h3⟩⟩
    · rintro ⟨hy, h1, h2, h3⟩; exact ⟨⟨hy, h2, h3.2 hxG⟩, h1⟩
  have eB : ∑ y ∈ ν.s.filter (fun x => C x = c ∧ G x), ν.p y = ν.mass g (g x) := by
    unfold mass
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simp only [Finset.mem_filter, hg, Prod.mk.injEq, decide_eq_decide, hxc]
    constructor
    · rintro ⟨hy, h2, h3⟩; exact ⟨hy, h2, ⟨fun _ => hxG, fun _ => h3⟩⟩
    · rintro ⟨hy, h2, h3⟩; exact ⟨hy, h2, h3.2 hxG⟩
  rw [eA, eB]

end drop

section perc
variable {Ω : Type*} {p0 r N : ℕ} [Fact p0.Prime]

/-- The collision estimate for one value of the condition, averaged over all matrices. -/
lemma per_c (F : Finset Ω) (pp : Ω → ℝ) (hp : ∀ x ∈ F, 0 < pp x)
    (A' : Ω → (Fin N → ZMod p0)) {Mc κ ε : ℝ} (hε : 0 ≤ ε) (hκ0 : 0 ≤ κ)
    (hκ : κ * (p0 : ℝ) ^ r ≤ ε) (hMc : 0 ≤ Mc)
    (hA : ∀ x ∈ F, ∑ y ∈ F.filter (fun y => A' y = A' x), pp y ≤ κ * Mc) :
    (Fintype.card (Matrix (Fin r) (Fin N) (ZMod p0)) : ℝ) *
        ((∑ x ∈ F, pp x) * (r * Real.log p0) - ε * Mc) ≤
      ∑ Φ : Matrix (Fin r) (Fin N) (ZMod p0), ∑ x ∈ F, pp x *
        (-Real.log ((∑ y ∈ F.filter (fun y => Φ.mulVec (A' y) = Φ.mulVec (A' x)), pp y) /
          ∑ y ∈ F, pp y)) := by
  classical
  set card : ℝ := (Fintype.card (Matrix (Fin r) (Fin N) (ZMod p0)) : ℝ) with hcard
  have hc0 : 0 < card := by
    rw [hcard]; exact_mod_cast Fintype.card_pos
  rcases F.eq_empty_or_nonempty with hF | hF
  · subst hF
    simp only [Finset.sum_empty, zero_mul, zero_sub, mul_neg, Finset.sum_const_zero]
    have : 0 ≤ card * (ε * Mc) := by positivity
    linarith
  set P := ∑ x ∈ F, pp x with hP
  have hP0 : 0 < P := Finset.sum_pos hp hF
  set w : Ω → ℝ := fun x => pp x / P with hw
  have hw1 : ∑ x ∈ F, w x = 1 := by rw [hw, ← Finset.sum_div, div_self hP0.ne']
  have hw0 : ∀ x ∈ F, 0 ≤ w x := fun x hx => div_nonneg (hp x hx).le hP0.le
  set m : Matrix (Fin r) (Fin N) (ZMod p0) → Ω → ℝ := fun Φ x =>
    (∑ y ∈ F.filter (fun y => Φ.mulVec (A' y) = Φ.mulVec (A' x)), pp y) / P with hm
  have hmpos : ∀ Φ, ∀ x ∈ F, 0 < m Φ x := by
    intro Φ x hx
    refine div_pos ?_ hP0
    exact Finset.sum_pos (fun y hy => hp y (Finset.mem_filter.1 hy).1)
      ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  set coll : Matrix (Fin r) (Fin N) (ZMod p0) → ℝ := fun Φ => ∑ x ∈ F, w x * m Φ x with hcoll
  have hcollpos : ∀ Φ, 0 < coll Φ := by
    intro Φ
    obtain ⟨x, hx⟩ := hF
    exact Finset.sum_pos' (fun y hy => mul_nonneg (hw0 y hy) (hmpos Φ y hy).le)
      ⟨x, hx, mul_pos (div_pos (hp x hx) hP0) (hmpos Φ x hx)⟩
  -- step 1: Jensen for each matrix
  have s1 : ∀ Φ, P * (-Real.log (coll Φ)) ≤ ∑ x ∈ F, pp x * (-Real.log (m Φ x)) := by
    intro Φ
    have j := sum_mul_log_le F w (m Φ) hw0 hw1 (hmpos Φ)
    have e : ∑ x ∈ F, pp x * (-Real.log (m Φ x)) = P * (-∑ x ∈ F, w x * Real.log (m Φ x)) := by
      rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hw]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (neg_le_neg j) hP0.le
  -- step 2: Jensen over the matrices
  have s2 : card * (-Real.log ((∑ Φ, coll Φ) / card)) ≤ ∑ Φ, -Real.log (coll Φ) := by
    have j := sum_mul_log_le (Finset.univ : Finset (Matrix (Fin r) (Fin N) (ZMod p0)))
      (fun _ => 1 / card) coll (fun _ _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hcard]; field_simp)
      (fun Φ _ => hcollpos Φ)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at j
    rw [show (∑ Φ, coll Φ) / card = 1 / card * ∑ Φ, coll Φ by ring, Finset.sum_neg_distrib]
    have := mul_le_mul_of_nonneg_left j hc0.le
    rw [← mul_assoc, mul_one_div_cancel hc0.ne', one_mul] at this
    linarith
  -- step 3: the average collision
  set q : ℝ := ((p0 : ℝ) ^ r)⁻¹ with hq
  have hq0 : 0 < q := by
    have := (Fact.out : p0.Prime).pos
    positivity
  have s3 : (∑ Φ, coll Φ) / card ≤ κ * Mc / P + q := by
    have e1 : ∀ Φ, coll Φ = ∑ x ∈ F, ∑ y ∈ F, w x * w y *
        (if Φ.mulVec (A' y) = Φ.mulVec (A' x) then (1 : ℝ) else 0) := by
      intro Φ
      simp only [hcoll, hm, hw]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_filter, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    simp_rw [e1]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Matrix (Fin r) (Fin N) (ZMod p0))))
      (t := F), ← Finset.mul_sum, avg_collide]
    have e2 : ∀ x ∈ F, ∑ y ∈ F, w x * w y *
        ((Fintype.card (Matrix (Fin r) (Fin N) (ZMod p0)) : ℝ) *
          (if A' y = A' x then 1 else q)) ≤
        card * (w x * (∑ y ∈ F.filter (fun y => A' y = A' x), pp y) / P + q * w x) := by
      intro x hx
      have b : ∀ y ∈ F, w x * w y * ((Fintype.card (Matrix (Fin r) (Fin N) (ZMod p0)) : ℝ) *
          (if A' y = A' x then 1 else q)) ≤
          card * (w x * ((if A' y = A' x then pp y else 0) / P) + q * (w x * w y)) := by
        intro y hy
        have hwy := hw0 y hy
        have hwx := hw0 x hx
        split_ifs with h
        · rw [← hcard, hw]; have : 0 ≤ q * (pp x / P * (pp y / P)) := by positivity
          nlinarith [mul_nonneg hc0.le this]
        · rw [← hcard]; simp only [zero_div, mul_zero, zero_add]; nlinarith [hc0]
      refine (Finset.sum_le_sum b).trans (le_of_eq ?_)
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_filter, hw1]
      ring
    have hfin : ∑ x ∈ F, ∑ y ∈ F, w x * w y *
        ((Fintype.card (Matrix (Fin r) (Fin N) (ZMod p0)) : ℝ) *
          (if A' y = A' x then 1 else q)) ≤ card * (κ * Mc / P + q) := by
      refine (Finset.sum_le_sum e2).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hc0.le
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw1, mul_one]
      have : ∑ x ∈ F, w x * (∑ y ∈ F.filter (fun y => A' y = A' x), pp y) / P ≤
          ∑ x ∈ F, w x * (κ * Mc) / P := by
        refine Finset.sum_le_sum fun x hx => ?_
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hA x hx) (hw0 x hx)) hP0.le
      have e3 : ∑ x ∈ F, w x * (κ * Mc) / P = κ * Mc / P := by
        rw [← Finset.sum_div, ← Finset.sum_mul, hw1, one_mul]
      linarith
    rw [div_le_iff₀ hc0]
    have : (∑ x ∈ F, ∑ y ∈ F, w x * w y * ((Fintype.card (Matrix (Fin r) (Fin N) (ZMod p0)) : ℝ) *
          (if A' y = A' x then 1 else q))) = _ := rfl
    simpa [hq, mul_comm] using hfin
  -- step 4: the logarithm
  have s4 : (r * Real.log p0) - ε * Mc / P ≤ -Real.log (κ * Mc / P + q) := by
    have hp1 : (1 : ℝ) < p0 := by exact_mod_cast (Fact.out : p0.Prime).one_lt
    have hpr : 0 < (p0 : ℝ) ^ r := by positivity
    have e : κ * Mc / P + q = q * (1 + κ * (p0 : ℝ) ^ r * Mc / P) := by
      rw [hq]; field_simp; ring
    have hx : 0 ≤ κ * (p0 : ℝ) ^ r * Mc / P := by positivity
    rw [e, Real.log_mul hq0.ne' (by positivity), hq, Real.log_inv, Real.log_pow]
    have l1 := Real.log_le_sub_one_of_pos (show 0 < 1 + κ * (p0 : ℝ) ^ r * Mc / P by positivity)
    have l2 : κ * (p0 : ℝ) ^ r * Mc / P ≤ ε * Mc / P :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hκ hMc) hP0.le
    linarith
  -- combine
  have hpos_avg : 0 < (∑ Φ, coll Φ) / card := div_pos (Finset.sum_pos (fun Φ _ => hcollpos Φ)
    Finset.univ_nonempty) hc0
  have s34 : r * Real.log p0 - ε * Mc / P ≤ -Real.log ((∑ Φ, coll Φ) / card) :=
    s4.trans (neg_le_neg (Real.log_le_log hpos_avg s3))
  calc card * (P * (r * Real.log p0) - ε * Mc)
      = P * (card * (r * Real.log p0 - ε * Mc / P)) := by field_simp
    _ ≤ P * (card * (-Real.log ((∑ Φ, coll Φ) / card))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s34 hc0.le) hP0.le
    _ ≤ P * ∑ Φ, -Real.log (coll Φ) := mul_le_mul_of_nonneg_left s2 hP0.le
    _ = ∑ Φ, P * (-Real.log (coll Φ)) := Finset.mul_sum _ _ _
    _ ≤ ∑ Φ, ∑ x ∈ F, pp x * (-Real.log (m Φ x)) := Finset.sum_le_sum fun Φ _ => s1 Φ

end perc

/-- **The collision argument.** -/
theorem hash_exists {Ω γ : Type*} [DecidableEq γ] {p0 r N : ℕ} [Fact p0.Prime] (ν : FinDist Ω)
    (A' : Ω → (Fin N → ZMod p0)) (C : Ω → γ) (G : Ω → Prop) [DecidablePred G] {κ ε : ℝ}
    (hε : 0 ≤ ε) (hκ0 : 0 ≤ κ) (hκ : κ * (p0 : ℝ) ^ r ≤ ε)
    (hG : ∀ x ∈ ν.s, G x → ν.mass (fun y => (A' y, C y)) (A' x, C x) ≤ κ * ν.mass C (C x)) :
    ∃ Φ : Matrix (Fin r) (Fin N) (ZMod p0),
      (∑ x ∈ ν.s.filter G, ν.p x) * (r * Real.log p0) - ε ≤
        ν.Hc (fun x => Φ.mulVec (A' x)) C := by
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
  obtain ⟨Φ, -, hΦ⟩ := Finset.exists_le_of_sum_le (s := Finset.univ)
    (f := fun _ => (∑ x ∈ ν.s.filter G, ν.p x) * (r * Real.log p0) - ε) (g := T)
    Finset.univ_nonempty (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact hsum)
  exact ⟨Φ, hΦ.trans (hTle Φ)⟩

end AK
