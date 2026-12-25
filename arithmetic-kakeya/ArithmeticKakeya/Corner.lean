import ArithmeticKakeya.CornerFacts
import ArithmeticKakeya.CornerAlg

/-!
# The corner (Masumoto, MANUSCRIPT.md §§2–3): rows 0, 1 at stage `n` give the output at stage `n+1`

Equations (5)–(8).
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

lemma id5b (a2 d2 a3 d3 w b g lam : ℝ) (hb : a3 + b*d3 = a2 + b*d2) (hgb : g - b ≠ 0)
    (hden : g - b - lam ≠ 0) (hwb : w - b ≠ 0) :
    a2 + w*d2 + lam*d3 = (w-b)/((w*(g-b) - lam*b)/(g-b-lam)-b) * (a2 + ((w*(g-b) - lam*b)/(g-b-lam))*d2)
      + ((w*(g-b) - lam*b)/(g-b-lam)-w)/((w*(g-b) - lam*b)/(g-b-lam)-b) * (a3 + g*d3) := by
  have ha3 : a3 = a2 + b*d2 - b*d3 := by linarith
  subst ha3
  have htb : (w*(g-b) - lam*b)/(g-b-lam) - b = (w-b)*(g-b)/(g-b-lam) := by field_simp; ring
  rw [htb]
  have : (w-b)*(g-b) ≠ 0 := mul_ne_zero hwb hgb
  field_simp
  ring

lemma id5a (a1 d1 d3 c w s l : ℝ) (hs : s ≠ 0) (hs1 : 1 + s ≠ 0) :
    a1 + c*d1 + l*d3 = 1/(1+s) * (a1 + (c + (c-w)*s)*d1) + s/(1+s) * (a1 + w*d1 + l*(1+1/s)*d3) := by
  field_simp; ring

lemma card_union_le3 (X Y Z : Finset ℚ) : (X ∪ Y ∪ Z).card ≤ X.card + Y.card + Z.card := by
  have := Finset.card_union_le (X ∪ Y) Z
  have := Finset.card_union_le X Y
  omega

section corner
variable {α ω : Type} [DecidableEq ω] {μ : FinDist α} {W : α → ω} {A D : α → ℝ}
  {φ : ℝ × ω → ℝ} (hφ : ∀ x ∈ μ.s, A x = φ (D x, W x))
  {n j : ℕ} {m : ℝ} {J0 : Finset ℚ} (hJ0 : J0.card ≤ j + 1)
  {Hmax C0 Lh : ℕ} (hH1 : 2 * Q n (2 * j + 6) * Q n (2 * j + 6) ≤ Hmax)
  (hH2 : 3 * Q n (2 * j + 6) ^ 3 * (2 * Lh * Q n (2 * j + 6)) ≤ C0)
  (hH3 : 3 * C0 * Q n (2 * j + 6) ^ 2 ≤ Hmax) (hH4 : Q n (2 * j + 6) ≤ Hmax)
  (hadm : ∀ t : ℚ, ht t ≤ Hmax → t ∉ J0 → μ.Hc (Pt A D t) W ≤ m)
  {w c b : ℚ} (hw : ht w ≤ Q n (2 * j + 6)) (hb : ht b ≤ Q n (2 * j + 6))
  (hc : ht c ≤ C0)
  (hwJ : w ∉ J0) (hbJ : b ∉ J0) (hcJ : c ∉ J0) (hwb : w ≠ b) (hwc : w ≠ c)
  {ρ : ℝ}
  (hmin : ∀ t g : ℚ, ht t ≤ C0 → ht g ≤ Q n (2 * j + 6) → t ∉ J0 →
    g ∉ J0 → b ≠ g → b ≠ t →
    ρ ≤ 2 * m - (two μ W A D b).Hc (fun z => (Pt A D t z.1, Pt A D g z.2)) (fun z => W z.2))
include hφ hJ0 hH1 hH2 hH3 hH4 hadm hw hb hc hwJ hbJ hcJ hwb hwc hmin

/-- Outer caps along a translated line `P_w + t D`, at height `Q_n(2j+6)`. -/
lemma outer_cap_shift (w0 : ℚ) (hw0 : ht w0 ≤ Q n (2 * j + 6)) :
    Cap μ W (Pt A D w0) D (Q n (2 * j + 6)) (2 * j + 6) m := by
  set P := Q n (2 * j + 6)
  refine ⟨J0.image (fun t0 => t0 - w0), (Finset.card_image_le).trans (by omega), fun t htq htJ => ?_⟩
  have e : Pt (Pt A D w0) D t = Pt A D (w0 + t) := by
    funext x; simp only [Pt]; push_cast; ring
  rw [e]
  refine hadm _ ?_ ?_
  · exact (ht_add_le hw0 (mem_Qset.1 htq)).trans hH1
  · intro h
    apply htJ
    exact Finset.mem_image.2 ⟨w0 + t, h, by ring⟩

/-- The first half of the corner (8): for every allowed `s`, `k₀ z ≤ k₀ z̄ - B ρ`. -/
theorem corner_z {B C : ℝ} (h0 : Row0 n B C) (hC : 0 ≤ C) (l : ℚ) (hl0 : l ≠ 0) (hlh : ht l ≤ Lh)
    (s : ℚ) (hs : ht s ≤ Q n (2 * j + 6)) (hs0 : s ≠ 0) (hs1 : s ≠ -1) :
    (B - C - 1) * (three μ W A D w b).Hc
        (fun ζ => Pt A D w ζ.1.2 + ((l * (1 + 1 / s) : ℚ) : ℝ) * D ζ.2) (fun ζ => W ζ.1.2) ≤
      (3 + 2 * B + C) * m - (3 + 2 * C) * μ.Hc D W - B * ρ := by
  classical
  set P := Q n (2 * j + 6) with hPdef
  set lamq : ℚ := l * (1 + 1 / s) with hlamq
  set lam : ℝ := (lamq : ℝ) with hlam
  have hlam0 : lamq ≠ 0 := by
    rw [hlamq]
    refine mul_ne_zero hl0 ?_
    intro h
    have : 1 / s = -1 := by linarith
    have : s = -1 := by
      have := congrArg (fun x => 1 / x) this; simp at this; linarith
    exact hs1 this
  have hlam0' : lam ≠ 0 := by rw [hlam]; exact_mod_cast hlam0
  have hlamht : ht lamq ≤ 2 * Lh * P := ht_lam hlh hs hs0
  set ν := three μ W A D w b with hν
  set W2 : (α × α) × α → ω := fun ζ => W ζ.1.2 with hW2
  set Zs : (α × α) × α → ℝ := fun ζ => Pt A D w ζ.1.2 + lam * D ζ.2 with hZs
  set z := ν.Hc Zs W2 with hz
  have mem := fun ζ (hζ : ζ ∈ ν.s) => three_mem hζ
  obtain ⟨fZ1, fZ2⟩ := fact_Z hφ w b hwb lam hlam0'
  -- the outer graph (P_w, D) redrawn under (W, Z)
  have hlaw : SameLaw μ (fun x => (W x, Pt A D w x)) ν (fun ζ => (W2 ζ, Pt A D w ζ.1.2)) :=
    (law_s2 μ W A D (fun x => (W x, Pt A D w x))).symm
  have hgo : IsGraph μ W (Pt A D w) D :=
    ⟨fun p => φ (p.1, p.2) + (w : ℝ) * p.1, fun x hx => pt_eq hφ hx w⟩
  obtain ⟨μ', W', X', Y', hg', hc', hl', hH'⟩ :=
    reglue μ W (Pt A D w) D ν W2 (fun ζ => Pt A D w ζ.1.2) Zs hlaw hgo
      (outer_cap_shift hφ hJ0 hH1 hH2 hH3 hH4 hadm hw hb hc hwJ hbJ hcJ hwb hwc hmin w hw)
  -- the inner graph (A₃, D₃) under (W, Z)
  have hgi : IsGraph ν (fun ζ => (W2 ζ, Zs ζ)) (fun ζ => A ζ.2) (fun ζ => D ζ.2) :=
    ⟨fun p => φ (p.1, p.2.1), fun ζ hζ => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem ζ hζ
      simp only [W2]; rw [hφ _ h3, h5]⟩
  have hci : Cap ν (fun ζ => (W2 ζ, Zs ζ)) (fun ζ => A ζ.2) (fun ζ => D ζ.2) P (2 * j + 6)
      (2 * m - ρ - z) := by
    refine ⟨({b, b + lamq} : Finset ℚ) ∪ J0 ∪ J0.image (fun t0 => b + lamq * (t0 - b) / (t0 - w)),
      ?_, fun g hg hgJ => ?_⟩
    · refine (card_union_le3 _ _ _).trans ?_
      have := Finset.card_le_two (a := b) (b := b + lamq)
      have := (Finset.card_image_le (s := J0) (f := fun t0 => b + lamq * (t0 - b) / (t0 - w)))
      omega
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      not_or, not_exists, not_and] at hgJ
    obtain ⟨⟨⟨hgb, hgbl⟩, hgJ0⟩, hgimg⟩ := hgJ
    have hgP := mem_Qset.1 hg
    set t : ℚ := (w * (g - b) - lamq * b) / (g - b - lamq) with ht_def
    have hden : g - b - lamq ≠ 0 := by intro h; apply hgbl; linarith
    have hgb' : g - b ≠ 0 := sub_ne_zero.2 hgb
    have hwb' : w - b ≠ 0 := sub_ne_zero.2 hwb
    have htb : t ≠ b := by
      intro h
      have : (w * (g - b) - lamq * b) = b * (g - b - lamq) := by
        rw [ht_def, div_eq_iff hden] at h; linarith
      have : (w - b) * (g - b) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact hwb' h
      · exact hgb' h
    have htw : t ≠ w := by
      intro h
      have : (w * (g - b) - lamq * b) = w * (g - b - lamq) := by
        rw [ht_def, div_eq_iff hden] at h; linarith
      have : lamq * (w - b) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact hlam0 h
      · exact hwb' h
    have htJ : t ∉ J0 := by
      intro htJ
      apply hgimg t htJ
      have htw' : t - w ≠ 0 := sub_ne_zero.2 htw
      have e : t * (g - b - lamq) = w * (g - b) - lamq * b := by
        rw [ht_def]; field_simp
      field_simp
      linarith
    have htht : ht t ≤ C0 :=
      (ht_tsol (w := w) (g := g) (b := b) (lam := lamq) hw hgP hb hlamht hden).trans hH2
    have hρ := hmin t g htht hgP htJ hgJ0 (Ne.symm hgb) (Ne.symm htb)
    -- the pair (P_t of sample 2, P_g of sample 3)
    have hpair : ν.Hc (fun ζ => (Pt A D t ζ.1.2, Pt A D g ζ.2)) W2 =
        (two μ W A D b).Hc (fun z => (Pt A D t z.1, Pt A D g z.2)) (fun z => W z.2) := by
      have e1 := Hc_of_sameLaw (law_23 μ W A D (w := w) (b := b)
        (fun z => ((Pt A D t z.1, Pt A D g z.2), W z.1)))
      rw [show ν.Hc (fun ζ => (Pt A D t ζ.1.2, Pt A D g ζ.2)) W2 =
        ν.Hc (fun ζ => (Pt A D t ζ.1.2, Pt A D g ζ.2)) (fun ζ => W ζ.1.2) from rfl, e1]
      exact (two μ W A D b).Hc_cond_congr id id (fun z hz => (two_mem μ W A D hz).2.2.1)
        (fun z hz => (two_mem μ W A D hz).2.2.1.symm)
    have tb' : ((t : ℝ) - b) ≠ 0 := by exact_mod_cast sub_ne_zero.2 htb
    have key := ν.Hc_cond_le (X := fun ζ => Pt A D t ζ.1.2) (fun ζ => Pt A D g ζ.2) W2 (Z := Zs)
      (fun p => ((w : ℝ) - b) / ((t : ℝ) - b) * p.1.1 + ((t : ℝ) - w) / ((t : ℝ) - b) * p.1.2)
      (fun ζ hζ => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem ζ hζ
        simp only [Zs, Pt]
        have h7' := h7
        simp only [Pt] at h7'
        have := id5b (A ζ.1.2) (D ζ.1.2) (A ζ.2) (D ζ.2) w b g lam h7'
          (by exact_mod_cast hgb') (by rw [hlam]; exact_mod_cast hden)
          (by exact_mod_cast hwb')
        rw [this]
        have et : (t : ℝ) = ((w : ℝ) * (g - b) - lam * b) / (g - b - lam) := by
          rw [ht_def, hlam]; push_cast; ring
        rw [et])
    have e2 : Pt (fun ζ : (α × α) × α => A ζ.2) (fun ζ => D ζ.2) g = fun ζ => Pt A D g ζ.2 := rfl
    rw [e2]
    linarith
  -- apply row 0
  have hlaw' : SameLaw μ' (fun x => (W' x, X' x)) ν
      (fun ζ => ((W2 ζ, Zs ζ), -lam * D ζ.2 + ((W2 ζ, Zs ζ)).2)) :=
    hl'.congr_right (fun ζ _ => by simp only [Zs]; ring)
  have hr := h0 μ' W' X' Y' ν (fun ζ => (W2 ζ, Zs ζ)) (fun ζ => A ζ.2) (fun ζ => D ζ.2)
    (2 * j + 6) m (2 * m - ρ - z) (-lam) (fun p => p.2) hg' hc' hgi hci (neg_ne_zero.2 hlam0')
    hlaw'
  have hxw := hadm w (hw.trans hH4) hwJ
  have hxb := hadm b (hb.trans hH4) hbJ
  rw [hH', fZ2, fZ1] at hr
  have := mul_le_mul_of_nonneg_left hxb hC
  nlinarith

/-- The second half of the corner (8): the bound on `y = H(L_l)`, `L_l = P_{c1} + l D_3`. -/
theorem corner_y {B C Ds E : ℝ} (h0 : Row0 n B C) (h1 : Row1 n Ds E)
    (hk0 : 0 < B - C - 1) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (l : ℚ) (hl0 : l ≠ 0) (hlh : ht l ≤ Lh) :
    (Ds - E - 1) * (three μ W A D w b).Hc (fun ζ => Pt A D c ζ.1.1 + (l : ℝ) * D ζ.2)
        (fun ζ => W ζ.1.2) ≤
      (1 + Ds + 2 * E) * m + Ds * (((3 + 2 * B + C) * m - (3 + 2 * C) * μ.Hc D W - B * ρ) /
        (B - C - 1)) - (3 * E + 2) * μ.Hc D W +
        (three μ W A D w b).Ic (fun ζ => Pt A D c ζ.1.1) (fun ζ => D ζ.2) (fun ζ => W ζ.1.2) ∧
    μ.Hc D W ≤ (three μ W A D w b).Hc (fun ζ => Pt A D c ζ.1.1 + (l : ℝ) * D ζ.2)
        (fun ζ => W ζ.1.2) +
      (three μ W A D w b).Ic (fun ζ => Pt A D c ζ.1.1) (fun ζ => D ζ.2) (fun ζ => W ζ.1.2) := by
  classical
  set P := Q n (2 * j + 6) with hPdef
  have hP1 : 1 ≤ P := by have := Q_pos n (2 * j + 6); omega
  set h := μ.Hc D W with hh
  set ν := three μ W A D w b with hν
  set W2 : (α × α) × α → ω := fun ζ => W ζ.1.2 with hW2
  have mem := fun ζ (hζ : ζ ∈ ν.s) => three_mem hζ
  have hl0' : (l : ℝ) ≠ 0 := by exact_mod_cast hl0
  set L : (α × α) × α → ℝ := fun ζ => Pt A D c ζ.1.1 + (l : ℝ) * D ζ.2 with hL
  set y := ν.Hc L W2 with hy
  set ℓ := ν.Ic (fun ζ => Pt A D c ζ.1.1) (fun ζ => D ζ.2) W2 with hℓ
  obtain ⟨fL1, fL2⟩ := fact_L hφ w b c hwb (l : ℝ) hl0'
  have hI0 := ν.Ic_nonneg (fun ζ => Pt A D c ζ.1.1) L W2
  set zbar := ((3 + 2 * B + C) * m - (3 + 2 * C) * h - B * ρ) / (B - C - 1) with hzbar
  have hcw : ((c : ℝ) - w) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (Ne.symm hwc))
  have hcw' : c - w ≠ 0 := sub_ne_zero.2 (Ne.symm hwc)
  -- exceptions for s
  set Js : Finset ℚ := ({0, -1} : Finset ℚ) ∪ J0.image (fun r => (r - c) / (c - w)) with hJsdef
  have hJsc : Js.card ≤ j + 3 := by
    refine (Finset.card_union_le _ _).trans ?_
    have := Finset.card_le_two (a := (0 : ℚ)) (b := -1)
    have := (Finset.card_image_le (s := J0) (f := fun r => (r - c) / (c - w)))
    omega
  have sgood : ∀ s ∈ Qset P, s ∉ Js → s ≠ 0 ∧ s ≠ -1 ∧ c + (c - w) * s ∉ J0 ∧
      ht (c + (c - w) * s) ≤ Hmax := by
    intro s hs hsJ
    simp only [hJsdef, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      not_or, not_exists, not_and] at hsJ
    obtain ⟨⟨hs0, hs1⟩, himg⟩ := hsJ
    refine ⟨hs0, hs1, fun hr => himg _ hr (by field_simp; ring), ?_⟩
    exact (ht_rstar (C := C0) hc hw (mem_Qset.1 hs)).trans hH3
  -- outer graph (P_c, (c-w) D)
  have hgo : IsGraph μ W (Pt A D c) (fun x => ((c : ℝ) - w) * D x) :=
    ⟨fun p => φ (p.1 / ((c : ℝ) - w), p.2) + (c : ℝ) * (p.1 / ((c : ℝ) - w)), fun x hx => by
      rw [pt_eq hφ hx]; field_simp⟩
  have hco : Cap μ W (Pt A D c) (fun x => ((c : ℝ) - w) * D x) P (2 * j + 6) m := by
    refine ⟨Js, by omega, fun s hs hsJ => ?_⟩
    obtain ⟨hs0, hs1, hrJ, hrht⟩ := sgood s hs hsJ
    have e : Pt (Pt A D c) (fun x => ((c : ℝ) - w) * D x) s = Pt A D (c + (c - w) * s) := by
      funext x; simp only [Pt]; push_cast; ring
    rw [e]; exact hadm _ hrht hrJ
  have hlaw : SameLaw μ (fun x => (W x, Pt A D c x)) ν (fun ζ => (W2 ζ, Pt A D c ζ.1.1)) := by
    refine (law_s1 μ W A D (fun x => (W x, Pt A D c x))).symm.congr_right ?_
    intro ζ hζ; simp only [W2, (mem ζ hζ).2.2.2.1]
  obtain ⟨μ', W', X', Y', hg', hc', hl', hH'⟩ :=
    reglue μ W (Pt A D c) (fun x => ((c : ℝ) - w) * D x) ν W2 (fun ζ => Pt A D c ζ.1.1) L
      hlaw hgo hco
  -- inner graph (P_{c1}, (c-w) D_1) under (W, L)
  have hgi : IsGraph ν (fun ζ => (W2 ζ, L ζ)) (fun ζ => Pt A D c ζ.1.1)
      (fun ζ => ((c : ℝ) - w) * D ζ.1.1) :=
    ⟨fun p => φ (p.1 / ((c : ℝ) - w), p.2.1) + (c : ℝ) * (p.1 / ((c : ℝ) - w)), fun ζ hζ => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem ζ hζ
      simp only [W2]; rw [pt_eq hφ h1, h4]; field_simp⟩
  have hci : Cap ν (fun ζ => (W2 ζ, L ζ)) (fun ζ => Pt A D c ζ.1.1)
      (fun ζ => ((c : ℝ) - w) * D ζ.1.1) P (2 * j + 6) (m + zbar - y) := by
    refine ⟨Js, by omega, fun s hs hsJ => ?_⟩
    obtain ⟨hs0, hs1, hrJ, hrht⟩ := sgood s hs hsJ
    have hzs := corner_z hφ hJ0 hH1 hH2 hH3 hH4 hadm hw hb hc hwJ hbJ hcJ hwb hwc hmin h0 hC l hl0
      hlh s (mem_Qset.1 hs) hs0 hs1
    set Zs : (α × α) × α → ℝ :=
      fun ζ => Pt A D w ζ.1.2 + ((l * (1 + 1 / s) : ℚ) : ℝ) * D ζ.2 with hZs
    have hzs' : ν.Hc Zs W2 ≤ zbar := by
      rw [hzbar, le_div_iff₀ hk0]; linarith
    have e : Pt (fun ζ : (α × α) × α => Pt A D c ζ.1.1) (fun ζ => ((c : ℝ) - w) * D ζ.1.1) s =
        fun ζ => Pt A D (c + (c - w) * s) ζ.1.1 := by
      funext ζ; simp only [Pt]; push_cast; ring
    rw [e]
    have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs0
    have hs1' : 1 + (s : ℝ) ≠ 0 := by
      intro h; apply hs1; have : (s : ℝ) = -1 := by linarith
      exact_mod_cast this
    have key := ν.Hc_cond_le' (Z := Zs) (fun ζ => Pt A D (c + (c - w) * s) ζ.1.1) W2 (L := L)
      (fun p => 1 / (1 + (s : ℝ)) * p.1.1 + (s : ℝ) / (1 + s) * p.1.2)
      (fun ζ hζ => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem ζ hζ
        simp only [L, Zs]
        rw [← h6]
        simp only [Pt]
        push_cast
        have := id5a (A ζ.1.1) (D ζ.1.1) (D ζ.2) c w s l hs' hs1'
        rw [this])
    have hxr : ν.Hc (fun ζ => Pt A D (c + (c - w) * s) ζ.1.1) W2 =
        μ.Hc (Pt A D (c + (c - w) * s)) W := by
      rw [← Hc_of_sameLaw (law_s1 μ W A D (w := w) (b := b)
        (fun x => (Pt A D (c + (c - w) * s) x, W x)))]
      exact ν.Hc_cond_congr id id (fun ζ hζ => (mem ζ hζ).2.2.2.1.symm)
        (fun ζ hζ => (mem ζ hζ).2.2.2.1)
    have := hadm _ hrht hrJ
    linarith
  have hr := h1 μ' W' X' Y' ν (fun ζ => (W2 ζ, L ζ)) (fun ζ => Pt A D c ζ.1.1)
    (fun ζ => ((c : ℝ) - w) * D ζ.1.1) (2 * j + 6) m (m + zbar - y) hg' hc' hgi hci hl'
  have eu : ν.Hc (fun ζ => ((c : ℝ) - w) * D ζ.1.1) (fun ζ => (W2 ζ, L ζ)) =
      ν.Hc (fun ζ => D ζ.1.1) (fun ζ => (W2 ζ, L ζ)) :=
    ν.Hc_congr_of_det _ (fun p => ((c : ℝ) - w) * p.1) (fun p => p.1 / ((c : ℝ) - w))
      (fun _ _ => rfl) (fun _ _ => by field_simp)
  have eh : μ.Hc (fun x => ((c : ℝ) - w) * D x) W = h :=
    μ.Hc_congr_of_det _ (fun p => ((c : ℝ) - w) * p.1) (fun p => p.1 / ((c : ℝ) - w))
      (fun _ _ => rfl) (fun _ _ => by field_simp)
  rw [hH', eh, eu, fL1, fL2] at hr
  have hxw := hadm w (hw.trans hH4) hwJ
  have hxb := hadm b (hb.trans hH4) hbJ
  have hEw := mul_le_mul_of_nonneg_left hxw hE
  have hEb := mul_le_mul_of_nonneg_left hxb hE
  have hI0 := ν.Ic_nonneg (fun ζ => Pt A D c ζ.1.1) L W2
  rw [fL2] at hI0
  refine ⟨?_, by linarith⟩
  nlinarith

/-- The new output from the corner with `l = 1`. -/
theorem corner_out {B C Ds E : ℝ} (h0 : Row0 n B C) (h1 : Row1 n Ds E) (hLh : 1 ≤ Lh)
    (hk0 : 0 < B - C - 1) (hk1 : 0 < Ds - E - 1) (hC : 0 ≤ C) (hE : 0 ≤ E) (hD : 0 ≤ Ds)
    (hB : 0 ≤ B) (hBD : (Ds - E - 1 + 1) * (B - C - 1) ≤ B * Ds) (hm : 0 ≤ m)
    (hℓρ : (three μ W A D w b).Ic (fun ζ => Pt A D c ζ.1.1) (fun ζ => D ζ.2)
      (fun ζ => W ζ.1.2) ≤ ρ) :
    (Ds - E - 1) * (B - C - 1) * μ.Hc D W + (Ds * (3 + 2 * C) + (3 * E + 2) * (B - C - 1)) *
      μ.Hc D W ≤ ((1 + Ds + 2 * E) * (B - C - 1) + Ds * (3 + 2 * B + C)) * m := by
  obtain ⟨SA, hhy⟩ := corner_y hφ hJ0 hH1 hH2 hH3 hH4 hadm hw hb hc hwJ hbJ hcJ hwb hwc hmin h0 h1
    hk0 hC hE 1 one_ne_zero (by simp [ht]; omega)
  set h := μ.Hc D W
  set y := (three μ W A D w b).Hc (fun ζ => Pt A D c ζ.1.1 + ((1 : ℚ) : ℝ) * D ζ.2)
    (fun ζ => W ζ.1.2)
  set ℓ := (three μ W A D w b).Ic (fun ζ => Pt A D c ζ.1.1) (fun ζ => D ζ.2) (fun ζ => W ζ.1.2)
  set zbar := ((3 + 2 * B + C) * m - (3 + 2 * C) * h - B * ρ) / (B - C - 1) with hzbar
  have hℓ0 : 0 ≤ ℓ := Ic_nonneg _ _ _ _
  have hρ0 : 0 ≤ ρ := hℓ0.trans hℓρ
  have SB := mul_le_mul_of_nonneg_left hhy hk1.le
  have S1 : (Ds - E - 1) * h + (3 * E + 2) * h ≤ (1 + Ds + 2 * E) * m + Ds * zbar +
      (Ds - E - 1 + 1) * ℓ := by nlinarith
  have S2 := mul_le_mul_of_nonneg_left S1 hk0.le
  have S3 : (B - C - 1) * (Ds * zbar) = Ds * ((3 + 2 * B + C) * m - (3 + 2 * C) * h - B * ρ) := by
    rw [hzbar]; field_simp
  have S4 : (Ds - E - 1 + 1) * (B - C - 1) * ℓ ≤ B * Ds * ρ := by
    have h1 : (Ds - E - 1 + 1) * (B - C - 1) * ℓ ≤ (Ds - E - 1 + 1) * (B - C - 1) * ρ :=
      mul_le_mul_of_nonneg_left hℓρ (by nlinarith)
    have h2 : (Ds - E - 1 + 1) * (B - C - 1) * ρ ≤ B * Ds * ρ :=
      mul_le_mul_of_nonneg_right hBD hρ0
    linarith
  nlinarith

end corner
end AK
