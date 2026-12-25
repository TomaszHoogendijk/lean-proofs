import ArithmeticKakeya.CornerPack
import ArithmeticKakeya.ObsStep

/-!
# Scalar, observation and (C) outputs of the minimising corner with an abstract `z` bound
(Part I §3 "Obtaining the scalar output and an observation", (8); §8 second paragraph)
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

section outs
variable {α ω : Type} [DecidableEq ω] {μ : FinDist α} {W : α → ω} {A D : α → ℝ}
  {φ : ℝ × ω → ℝ} (hφ : ∀ x ∈ μ.s, A x = φ (D x, W x))
  {n j : ℕ} {m : ℝ} {J0 : Finset ℚ} (hJ0 : J0.card ≤ j + 1) (h0J : (0 : ℚ) ∈ J0)
  {P Hmax C0 Lh : ℕ} (hPQ : Q n (2 * j + 6) ≤ P)
  (hH1 : 2 * P * P ≤ Hmax) (hH2 : 3 * P ^ 3 * (2 * Lh * P) ≤ C0)
  (hH3 : 3 * C0 * P ^ 2 ≤ Hmax) (hH4 : P ≤ Hmax) (hPC : P ≤ C0) (hjP : j + 3 ≤ P)
  (hadm : ∀ t : ℚ, ht t ≤ Hmax → t ∉ J0 → μ.Hc (Pt A D t) W ≤ m)
  {Ds E Z1 Z2 τ a d : ℝ} (h1 : Row1 n Ds E) (hE : 0 ≤ E) (hk1 : 0 < Ds - E - 1)
  (hZP : ZProv μ W A D J0 m P C0 Lh Z1 Z2 τ)
  (ha : 1 + Ds + 2 * E + Ds * Z1 ≤ (a - 1) * (Ds - E - 1))
  (hd : d * (Ds - E - 1) ≤ (Ds - E - 1) + (Ds * Z2 + 3 * E + 2)) (hm : 0 ≤ m)

include hφ hJ0 hPQ hH1 hH2 hH3 hH4 hPC hjP hadm h1 hE hk1 hZP ha hd hm in
/-- The scalar output. -/
theorem out_graph (hLh : 1 ≤ Lh) (hτ : Ds - E ≤ Ds * τ) : d * μ.Hc D W ≤ (a - 1) * m := by
  obtain ⟨w, c, b, ρ, hc, hcJ, hℓρ, hpk⟩ :=
    corner_pack hφ hJ0 hPQ hH1 hH2 hH3 hH4 hPC hjP hadm h1 hE hZP
  obtain ⟨SA, SB⟩ := hpk 1 one_ne_zero (by simp [ht]; omega)
  set h := μ.Hc D W
  set y := (three μ W A D w b).Hc (fun ζ => Pt A D c ζ.1.1 + ((1 : ℚ) : ℝ) * D ζ.2)
    (fun ζ => W ζ.1.2)
  set ℓ := (three μ W A D w b).Ic (fun ζ => Pt A D c ζ.1.1) (fun ζ => D ζ.2) (fun ζ => W ζ.1.2)
  have hℓ0 : 0 ≤ ℓ := Ic_nonneg _ _ _ _
  have hρ0 : 0 ≤ ρ := hℓ0.trans hℓρ
  have hh0 : 0 ≤ h := μ.Hc_nonneg D W
  have S4 : (Ds - E) * ℓ ≤ Ds * τ * ρ :=
    (mul_le_mul_of_nonneg_left hℓρ (by linarith)).trans (mul_le_mul_of_nonneg_right hτ hρ0)
  have s1 := mul_le_mul_of_nonneg_right hd hh0
  have s2 := mul_le_mul_of_nonneg_right ha hm
  have fin : h * (Ds - E - 1) ≤ ((a - 1) * m - (d - 1) * h) * (Ds - E - 1) := by
    nlinarith
  have := le_of_mul_le_mul_right fin hk1
  linarith

include hφ hJ0 h0J hPQ hH1 hH2 hH3 hH4 hPC hjP hadm h1 hE hk1 hZP ha hd hm in
/-- The observation output (claim (2)). -/
theorem obs_graph (K : ℕ) (hK : 2 ≤ K) (hLh : Lh = 2 * K ^ 2) (hCH : 2 * C0 * K ≤ Hmax)
    [DecidableEq α] (hτ : Ds - E ≤ Ds * τ) (xA : Bool) :
    ∃ (β : Type) (ν : FinDist β) (π : β → α) (N : β → ℝ) (c : ℚ),
      SameLaw ν π μ id ∧ SameLaw ν (fun y => (W (π y), N y)) μ (fun x => (W x, D x)) ∧
      (xA = true → c ≠ 0) ∧
      ∀ κ ∈ Qset K, κ ≠ 0 →
        Cap ν (fun y => (W (π y), N y + (κ : ℝ) * readX xA A D (π y)))
          (newA xA (A ∘ π) (D ∘ π) c) (newD xA (A ∘ π) (D ∘ π) c) K (j + 3)
          (a * m - d * μ.Hc D W -
            ν.Ic (D ∘ π) (fun y => N y + (κ : ℝ) * readX xA A D (π y)) (W ∘ π)) := by
  subst hLh
  obtain ⟨w, c, b, ρ, hc, hcJ, hℓρ, hpk⟩ :=
    corner_pack (Lh := 2 * K ^ 2) hφ hJ0 hPQ hH1 hH2 hH3 hH4 hPC hjP hadm h1 hE hZP
  have hc0 : c ≠ 0 := fun h => hcJ (by rw [h]; exact h0J)
  refine ⟨_, four μ W A D w b c, Prod.snd, fun ξ => D ξ.1.2, c,
    sameLaw_glue_snd (fun x => x), ?_, fun _ => hc0, ?_⟩
  · refine SameLaw.congr_left (X := fun ξ => (W ξ.1.2, D ξ.1.2)) ?_ ?_
    · exact (sameLaw_glue_fst (fun ζ : (α × α) × α => (W ζ.2, D ζ.2))).trans (law_s3 μ W A D (fun x => (W x, D x)))
    · intro ξ hξ
      obtain ⟨h1, h2, h3, h4⟩ := four_mem hξ
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := three_mem h1
      simp only [← h3, g4, g5]
  intro κ hκ hκ0
  set ν := four μ W A D w b c with hν
  have mem := fun ξ (hξ : ξ ∈ ν.s) => four_mem hξ
  set h := μ.Hc D W with hh
  set V : (((α × α) × α) × α) → ℝ := fun ξ => D ξ.1.2 + (κ : ℝ) * readX xA A D ξ.2 with hV
  show Cap ν (fun ξ => (W ξ.2, V ξ)) (newA xA (A ∘ Prod.snd) (D ∘ Prod.snd) c)
    (newD xA (A ∘ Prod.snd) (D ∘ Prod.snd) c) K (j + 3)
    (a * m - d * h - ν.Ic (fun ξ => D ξ.2) V (fun ξ => W ξ.2))
  set T := ν.Ic (fun ξ => D ξ.2) V (fun ξ => W ξ.2) with hT
  set Jt : Finset ℚ := ({0, 1} : Finset ℚ) ∪ J0.image (fun v => if xA then v / c else v - c)
    with hJtdef
  refine ⟨Jt, ?_, fun t htK htJ => ?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    have := Finset.card_le_two (a := (0 : ℚ)) (b := 1)
    have := Finset.card_image_le (s := J0) (f := fun v => if xA then v / c else v - c)
    omega
  simp only [hJtdef, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    not_or, not_exists, not_and] at htJ
  obtain ⟨⟨ht0, ht1⟩, himg⟩ := htJ
  have htK' := mem_Qset.1 htK
  have hκK := mem_Qset.1 hκ
  set v : ℚ := if xA then c * t else c + t with hvdef
  have hvJ : v ∉ J0 := by
    intro hv
    apply himg v hv
    cases xA
    · simp [hvdef]
    · simp only [hvdef, ite_true]; field_simp
  have hvH : ht v ≤ Hmax := by
    refine le_trans ?_ hCH
    cases xA
    · simp only [hvdef]
      exact (ht_add_le hc htK').trans (le_refl _)
    · simp only [hvdef, ite_true]
      refine (ht_mul c t).trans ?_
      calc ht c * ht t ≤ C0 * K := Nat.mul_le_mul hc htK'
        _ ≤ 2 * C0 * K := by nlinarith
  set l : ℚ := if xA then (t - 1) / (κ * t) else -t / κ with hldef
  have ht1' : t - 1 ≠ 0 := sub_ne_zero.2 ht1
  have hl0 : l ≠ 0 := by
    cases xA
    · simp only [hldef]; exact div_ne_zero (neg_ne_zero.2 ht0) hκ0
    · simp only [hldef, ite_true]; exact div_ne_zero ht1' (mul_ne_zero hκ0 ht0)
  have hlh : ht l ≤ 2 * K ^ 2 := by
    cases xA
    · simp only [hldef]; exact ht_lD htK' hκK
    · simp only [hldef, ite_true]; exact ht_lA ht0 hκ0 htK' hκK
  obtain ⟨SA, -⟩ := hpk l hl0 hlh
  set L : ((α × α) × α) → ℝ := fun ζ => Pt A D c ζ.1.1 + (l : ℝ) * D ζ.2 with hL
  set y := (three μ W A D w b).Hc L (fun ζ => W ζ.1.2) with hy
  set ℓ := (three μ W A D w b).Ic (fun ζ => Pt A D c ζ.1.1) (fun ζ => D ζ.2) (fun ζ => W ζ.1.2)
    with hℓ
  set cf : ℚ := if xA then -κ / (t - 1) else κ / t with hcf
  have hl0' : (l : ℝ) ≠ 0 := by exact_mod_cast hl0
  have hcf0 : (cf : ℝ) ≠ 0 := by
    have : cf ≠ 0 := by
      cases xA
      · simp only [hcf]; exact div_ne_zero hκ0 ht0
      · simp only [hcf, ite_true]; exact div_ne_zero (neg_ne_zero.2 hκ0) ht1'
    exact_mod_cast this
  -- the key pointwise identity V = L / l + cf P_{v0}
  have hid : ∀ ξ ∈ ν.s, V ξ = L ξ.1 / (l : ℝ) + (cf : ℝ) * Pt A D v ξ.2 := by
    intro ξ hξ
    obtain ⟨h1, h2, h3, h4⟩ := mem ξ hξ
    simp only [hV, hL, h4]
    have ht0' : (t : ℝ) ≠ 0 := by exact_mod_cast ht0
    have ht1'' : (t : ℝ) - 1 ≠ 0 := by exact_mod_cast ht1'
    have hκ0' : (κ : ℝ) ≠ 0 := by exact_mod_cast hκ0
    cases xA
    · simp only [readX, hldef, hcf, hvdef, Pt, Bool.false_eq_true, ite_false]
      push_cast
      field_simp
      ring
    · simp only [readX, hldef, hcf, hvdef, Pt, ite_true]
      push_cast
      field_simp
      ring
  have hnew : Pt (newA xA (A ∘ Prod.snd) (D ∘ Prod.snd) c) (newD xA (A ∘ Prod.snd) (D ∘ Prod.snd) c)
      t = fun ξ : ((α × α) × α) × α => Pt A D v ξ.2 := by
    funext ξ
    cases xA
    · simp only [newA, newD, Pt, hvdef, Bool.false_eq_true, ite_false, Function.comp]
      push_cast; ring
    · simp only [newA, newD, Pt, hvdef, ite_true, Function.comp]
      push_cast; ring
  rw [hnew]
  -- entropy bookkeeping
  have W0 : ∀ ξ ∈ ν.s, W ξ.2 = W ξ.1.1.2 := fun ξ hξ => by
    obtain ⟨h1, h2, h3, h4⟩ := mem ξ hξ
    rw [← h3, (three_mem h1).2.2.2.1]
  have E1 := ν.Hc_cond_pair (fun ξ => Pt A D v ξ.2) (fun ξ => W ξ.2) V
  have E2 : ν.Hc (fun ξ => (V ξ, Pt A D v ξ.2)) (fun ξ => W ξ.2) =
      ν.Hc (fun ξ => (L ξ.1, Pt A D v ξ.2)) (fun ξ => W ξ.2) :=
    ν.Hc_congr_of_det _ (fun p => (p.1.1 / (l : ℝ) + (cf : ℝ) * p.1.2, p.1.2))
      (fun p => ((l : ℝ) * (p.1.1 - (cf : ℝ) * p.1.2), p.1.2))
      (fun ξ hξ => by rw [hid ξ hξ])
      (fun ξ hξ => by rw [hid ξ hξ]; simp only [Prod.mk.injEq, and_true]; field_simp; ring)
  have E3 := ν.Hc_pair_le (fun ξ => L ξ.1) (fun ξ => Pt A D v ξ.2) (fun ξ => W ξ.2)
  have E4 : ν.Hc (fun ξ => L ξ.1) (fun ξ => W ξ.2) = y := by
    rw [hy, ← Hc_of_sameLaw (sameLaw_glue_fst
      (hfg := fun e => law_s1 μ W A D (fun x => (W x, Pt A D c x)) e) (fun ζ => (L ζ, W ζ.1.2)))]
    exact ν.Hc_cond_congr id id (fun ξ hξ => W0 ξ hξ) (fun ξ hξ => (W0 ξ hξ).symm)
  have E5 : ν.Hc (fun ξ => Pt A D v ξ.2) (fun ξ => W ξ.2) ≤ m := by
    rw [Hc_of_sameLaw (sameLaw_glue_snd
      (hfg := fun e => law_s1 μ W A D (fun x => (W x, Pt A D c x)) e) (fun x => (Pt A D v x, W x)))]
    exact hadm v hvH hvJ
  have E6 : T = ν.Hc V (fun ξ => W ξ.2) - ν.Hc V (fun ξ => (W ξ.2, D ξ.2)) := by
    rw [hT, Ic_comm, Ic_eq]
  have E7 : ν.Hc V (fun ξ => (W ξ.2, D ξ.2)) = ν.Hc (fun ξ => D ξ.1.2) (fun ξ => (W ξ.2, D ξ.2)) :=
    ν.Hc_congr_of_det _
      (fun p => p.1 + (κ : ℝ) * (if xA then φ (p.2.2, p.2.1) else p.2.2))
      (fun p => p.1 - (κ : ℝ) * (if xA then φ (p.2.2, p.2.1) else p.2.2))
      (fun ξ hξ => by
        obtain ⟨h1, h2, h3, h4⟩ := mem ξ hξ
        cases xA <;> simp [hV, readX, hφ _ h2])
      (fun ξ hξ => by
        obtain ⟨h1, h2, h3, h4⟩ := mem ξ hξ
        cases xA <;> simp [hV, readX, hφ _ h2])
  have E8 := ν.Ic_eq (fun ξ => D ξ.1.2) (fun ξ => D ξ.2) (fun ξ => W ξ.2)
  have E9 : ν.Ic (fun ξ => D ξ.1.2) (fun ξ => D ξ.2) (fun ξ => W ξ.2) = ℓ := by
    rw [Ic_comm]; exact four_ell hφ w b c
  have E10 : ν.Hc (fun ξ => D ξ.1.2) (fun ξ => W ξ.2) = h := by
    rw [hh, ← Hc_of_sameLaw ((sameLaw_glue_fst
      (hfg := fun e => law_s1 μ W A D (fun x => (W x, Pt A D c x)) e)
      (fun ζ => (D ζ.2, W ζ.2))).trans (law_s3 μ W A D (fun x => (D x, W x))))]
    refine ν.Hc_cond_congr id id (fun ξ hξ => ?_) (fun ξ hξ => ?_)
    · obtain ⟨h1, h2, h3, h4⟩ := mem ξ hξ
      simp only [id, W0 ξ hξ, (three_mem h1).2.2.2.2.1]
    · obtain ⟨h1, h2, h3, h4⟩ := mem ξ hξ
      simp only [id, W0 ξ hξ, (three_mem h1).2.2.2.2.1]
  -- the cap value
  have hcap : ν.Hc (fun ξ => Pt A D v ξ.2) (fun ξ => (W ξ.2, V ξ)) ≤ m + y + ℓ - h - T := by
    rw [E1, E2]; linarith
  -- the numbers: y + ℓ ≤ (a - 1) m - (d - 1) h
  have hℓ0 : 0 ≤ ℓ := Ic_nonneg _ _ _ _
  have hρ0 : 0 ≤ ρ := hℓ0.trans hℓρ
  have hh0 : 0 ≤ h := μ.Hc_nonneg D W
  have S4 : (Ds - E) * ℓ ≤ Ds * τ * ρ :=
    (mul_le_mul_of_nonneg_left hℓρ (by linarith)).trans (mul_le_mul_of_nonneg_right hτ hρ0)
  have s1 := mul_le_mul_of_nonneg_right hd hh0
  have s2 := mul_le_mul_of_nonneg_right ha hm
  have fin : (y + ℓ) * (Ds - E - 1) ≤ ((a - 1) * m - (d - 1) * h) * (Ds - E - 1) := by
    nlinarith
  have := le_of_mul_le_mul_right fin hk1
  linarith

include hφ hJ0 h0J hPQ hH1 hH2 hH3 hH4 hPC hjP hadm h1 hE hk1 hZP ha hd hm in
/-- The extra output (8) = claim (C). -/
theorem claimC_graph (K : ℕ) (hK : 2 ≤ K) (hLh : Lh = 2 * K ^ 2) (hCH : 2 * C0 * K ≤ Hmax)
    [DecidableEq α] (hτ6 : 6 * (Ds - E - 1) + 1 ≤ Ds * τ) :
    ∃ (β : Type) (ν : FinDist β) (π : β → α) (N : β → ℝ) (c : ℚ),
      SameLaw ν π μ id ∧ SameLaw ν (fun y => (W (π y), N y)) μ (fun x => (W x, D x)) ∧
      Cap μ W (Pt A D c) D K (j + 1) m ∧
      ∀ al ∈ Qset (2 * K ^ 2), al ≠ 0 →
        ν.Hc (fun y => N y + (al : ℝ) * Pt A D c (π y)) (fun y => W (π y)) ≤
          μ.Hc D W + (a * m - d * μ.Hc D W) - m - 6 * ν.Ic (fun y => D (π y)) N (fun y => W (π y)) := by
  subst hLh
  obtain ⟨w, c, b, ρ, hc, hcJ, hℓρ, hpk⟩ :=
    corner_pack (Lh := 2 * K ^ 2) hφ hJ0 hPQ hH1 hH2 hH3 hH4 hPC hjP hadm h1 hE hZP
  refine ⟨_, four μ W A D w b c, Prod.snd, fun ξ => D ξ.1.2, c,
    sameLaw_glue_snd (fun x => x), ?_, ?_, ?_⟩
  · refine SameLaw.congr_left (X := fun ξ => (W ξ.1.2, D ξ.1.2)) ?_ ?_
    · exact (sameLaw_glue_fst (fun ζ : (α × α) × α => (W ζ.2, D ζ.2))).trans
        (law_s3 μ W A D (fun x => (W x, D x)))
    · intro ξ hξ
      obtain ⟨h1, h2, h3, h4⟩ := four_mem hξ
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := three_mem h1
      simp only [← h3, g4, g5]
  · refine ⟨J0.image (fun v => v - c), Finset.card_image_le.trans hJ0, fun t htK htJ => ?_⟩
    have e : Pt (Pt A D c) D t = Pt A D (c + t) := by
      funext x; simp only [Pt]; push_cast; ring
    rw [e]
    refine hadm _ ((ht_add_le hc (mem_Qset.1 htK)).trans hCH) (fun h => htJ ?_)
    exact Finset.mem_image.2 ⟨c + t, h, by ring⟩
  intro al hal hal0
  set ν := four μ W A D w b c with hν
  have mem := fun ξ (hξ : ξ ∈ ν.s) => four_mem hξ
  set h := μ.Hc D W with hh
  set l : ℚ := 1 / al with hl
  have hl0 : l ≠ 0 := one_div_ne_zero hal0
  have hlh : ht l ≤ 2 * K ^ 2 := by
    rw [hl, one_div]; exact (ht_inv al).trans (mem_Qset.1 hal)
  obtain ⟨SA, -⟩ := hpk l hl0 hlh
  set L : ((α × α) × α) → ℝ := fun ζ => Pt A D c ζ.1.1 + (l : ℝ) * D ζ.2 with hL
  set y := (three μ W A D w b).Hc L (fun ζ => W ζ.1.2) with hy
  set ℓ := (three μ W A D w b).Ic (fun ζ => Pt A D c ζ.1.1) (fun ζ => D ζ.2) (fun ζ => W ζ.1.2)
    with hℓ
  have hal' : (al : ℝ) ≠ 0 := by exact_mod_cast hal0
  have W0 : ∀ ξ ∈ ν.s, W ξ.2 = W ξ.1.1.2 := fun ξ hξ => by
    obtain ⟨h1, h2, h3, h4⟩ := mem ξ hξ
    rw [← h3, (three_mem h1).2.2.2.1]
  have E1 : ν.Hc (fun ξ => D ξ.1.2 + (al : ℝ) * Pt A D c ξ.2) (fun ξ => W ξ.2) =
      ν.Hc (fun ξ => L ξ.1) (fun ξ => W ξ.2) :=
    ν.Hc_congr_of_det _ (fun p => (al : ℝ) * p.1) (fun p => p.1 / (al : ℝ))
      (fun ξ hξ => by
        obtain ⟨h1, h2, h3, h4⟩ := mem ξ hξ
        simp only [hL, hl, ← h4]; push_cast; field_simp; ring)
      (fun ξ hξ => by
        obtain ⟨h1, h2, h3, h4⟩ := mem ξ hξ
        simp only [hL, hl, ← h4]; push_cast; field_simp; ring)
  have E4 : ν.Hc (fun ξ => L ξ.1) (fun ξ => W ξ.2) = y := by
    rw [hy, ← Hc_of_sameLaw (sameLaw_glue_fst
      (hfg := fun e => law_s1 μ W A D (fun x => (W x, Pt A D c x)) e) (fun ζ => (L ζ, W ζ.1.2)))]
    exact ν.Hc_cond_congr id id (fun ξ hξ => W0 ξ hξ) (fun ξ hξ => (W0 ξ hξ).symm)
  have E9 : ν.Ic (fun ξ => D ξ.2) (fun ξ => D ξ.1.2) (fun ξ => W ξ.2) = ℓ := four_ell hφ w b c
  show ν.Hc (fun ξ => D ξ.1.2 + (al : ℝ) * Pt A D c ξ.2) (fun ξ => W ξ.2) ≤
    h + (a * m - d * h) - m - 6 * ν.Ic (fun ξ => D ξ.2) (fun ξ => D ξ.1.2) (fun ξ => W ξ.2)
  rw [E1, E4, E9]
  have hℓ0 : 0 ≤ ℓ := Ic_nonneg _ _ _ _
  have hρ0 : 0 ≤ ρ := hℓ0.trans hℓρ
  have hh0 : 0 ≤ h := μ.Hc_nonneg D W
  have S4 : (6 * (Ds - E - 1) + 1) * ℓ ≤ Ds * τ * ρ :=
    (mul_le_mul_of_nonneg_left hℓρ (by linarith)).trans (mul_le_mul_of_nonneg_right hτ6 hρ0)
  have s1 := mul_le_mul_of_nonneg_right hd hh0
  have s2 := mul_le_mul_of_nonneg_right ha hm
  have fin : (y + 6 * ℓ) * (Ds - E - 1) ≤ ((a - 1) * m - (d - 1) * h) * (Ds - E - 1) := by
    nlinarith
  have := le_of_mul_le_mul_right fin hk1
  linarith

end outs
end AK
