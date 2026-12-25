import ArithmeticKakeya.CornerG

/-!
# The corner with the direction row (Part III §3, (C1)–(C4))

The same corner as `corner_yG`, but the bound on `y = H(P_{c,1} + l D_3)` comes from row 0 applied
to line 1 under `L`, with a separate outer law `(X_o, Y_o)` whose `X_o` has the law of the
direction `D`. The outer law is reglued onto line 1 (Part III (C2)).
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace AK
open KT KT.FinDist

section cornerR
variable {α ω : Type} [DecidableEq ω] {μ : FinDist α} {W : α → ω} {A D : α → ℝ}
  {φ : ℝ × ω → ℝ} (hφ : ∀ x ∈ μ.s, A x = φ (D x, W x))
  {n j : ℕ} {m : ℝ} {J0 : Finset ℚ} (hJ0 : J0.card ≤ j + 1)
  {P Hmax C0 Lh : ℕ} (hPQ : Q n (2 * j + 6) ≤ P) (hH1 : 2 * P * P ≤ Hmax)
  (hH2 : 3 * P ^ 3 * (2 * Lh * P) ≤ C0)
  (hH3 : 3 * C0 * P ^ 2 ≤ Hmax) (hH4 : P ≤ Hmax)
  (hadm : ∀ t : ℚ, ht t ≤ Hmax → t ∉ J0 → μ.Hc (Pt A D t) W ≤ m)
  {w c b : ℚ} (hw : ht w ≤ P) (hb : ht b ≤ P)
  (hc : ht c ≤ C0)
  (hwJ : w ∉ J0) (hbJ : b ∉ J0) (hcJ : c ∉ J0) (hwb : w ≠ b) (hwc : w ≠ c)
include hφ hJ0 hPQ hH1 hH2 hH3 hH4 hadm hw hb hc hwJ hbJ hcJ hwb hwc

/-- (C4) before inserting the bound on `z`: row 0 on line 1 under `L`, with the outer law. -/
theorem corner_yR {f g : ℝ} (h0 : Row0 n f g) (hg1 : 0 ≤ 1 + g)
    {αo : Type} {μo : FinDist αo} {Wo : αo → ω} {Xo Yo : αo → ℝ} {Po jo : ℕ} {mo : ℝ}
    (hgO : IsGraph μo Wo Xo Yo) (hcO : Cap μo Wo Xo Yo Po jo mo)
    (hPo : Q n (2 * j + 6) ≤ Po) (hjo : jo ≤ 2 * j + 6)
    (hlawO : SameLaw μo (fun x => (Wo x, Xo x)) μ (fun x => (W x, D x)))
    (l : ℚ) (hl0 : l ≠ 0) (hlh : ht l ≤ Lh) (Zb : ℝ)
    (hZ : ∀ s : ℚ, ht s ≤ P → s ≠ 0 → s ≠ -1 → (three μ W A D w b).Hc
      (fun ζ => Pt A D w ζ.1.2 + ((l * (1 + 1 / s) : ℚ) : ℝ) * D ζ.2) (fun ζ => W ζ.1.2) ≤ Zb) :
    (f - 1 - g) * (three μ W A D w b).Hc (fun ζ => Pt A D c ζ.1.1 + (l : ℝ) * D ζ.2)
        (fun ζ => W ζ.1.2) ≤
      f * (m + Zb) - (1 + g) * (3 * μ.Hc D W - 2 * m) + (mo - (μo.Hc Yo Wo - μ.Hc D W)) := by
  classical
  set P := P with hPdef
  have hP1 : 1 ≤ P := by have := Q_pos n (2 * j + 6); omega
  set h := μ.Hc D W with hh
  set ν := three μ W A D w b with hν
  set W2 : (α × α) × α → ω := fun ζ => W ζ.1.2 with hW2
  have mem := fun ζ (hζ : ζ ∈ ν.s) => three_mem hζ
  have hl0' : (l : ℝ) ≠ 0 := by exact_mod_cast hl0
  set L : (α × α) × α → ℝ := fun ζ => Pt A D c ζ.1.1 + (l : ℝ) * D ζ.2 with hL
  set y := ν.Hc L W2 with hy
  obtain ⟨fL1, fL2⟩ := fact_L hφ w b c hwb (l : ℝ) hl0'
  set zbar := Zb with hzbar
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
  -- the outer law reglued onto line 1 under `L`
  have hlaw : SameLaw μo (fun x => (Wo x, Xo x)) ν (fun ζ => (W2 ζ, D ζ.1.1)) := by
    refine hlawO.trans ((law_s1 μ W A D (fun x => (W x, D x))).symm.congr_right ?_)
    intro ζ hζ; simp only [W2, (mem ζ hζ).2.2.2.1]
  obtain ⟨μ', W', X', Y', hg', hc', hl', hH'⟩ :=
    reglue μo Wo Xo Yo ν W2 (fun ζ => D ζ.1.1) L hlaw hgO hcO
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
    have hzs := hZ s (mem_Qset.1 hs) hs0 hs1
    set Zs : (α × α) × α → ℝ :=
      fun ζ => Pt A D w ζ.1.2 + ((l * (1 + 1 / s) : ℚ) : ℝ) * D ζ.2 with hZs
    have hzs' : ν.Hc Zs W2 ≤ zbar := hzs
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
  have hlaw2 : SameLaw μ' (fun z => (W' z, X' z)) ν
      (fun ζ => ((W2 ζ, L ζ), 1 / ((c : ℝ) - w) * (((c : ℝ) - w) * D ζ.1.1) + 0)) :=
    hl'.congr_right (fun ζ _ => by field_simp; simp)
  have hr := h0 μ' W' X' Y' ν (fun ζ => (W2 ζ, L ζ)) (fun ζ => Pt A D c ζ.1.1)
    (fun ζ => ((c : ℝ) - w) * D ζ.1.1) (2 * j + 6) mo (m + zbar - y) (1 / ((c : ℝ) - w))
    (fun _ => 0) hg' ((hc'.mono_height hPo).mono_exc hjo) hgi (hci.mono_height hPQ)
    (one_div_ne_zero hcw) hlaw2
  have eu : ν.Hc (fun ζ => ((c : ℝ) - w) * D ζ.1.1) (fun ζ => (W2 ζ, L ζ)) =
      ν.Hc (fun ζ => D ζ.1.1) (fun ζ => (W2 ζ, L ζ)) :=
    ν.Hc_congr_of_det _ (fun p => ((c : ℝ) - w) * p.1) (fun p => p.1 / ((c : ℝ) - w))
      (fun _ _ => rfl) (fun _ _ => by field_simp)
  have hD1 : ν.Hc (fun ζ => D ζ.1.1) W2 = h := by
    rw [hh, ← Hc_of_sameLaw (law_s1 μ W A D (w := w) (b := b) (fun x => (D x, W x)))]
    exact ν.Hc_cond_congr id id (fun ζ hζ => (mem ζ hζ).2.2.2.1.symm)
      (fun ζ hζ => (mem ζ hζ).2.2.2.1)
  have hIc := ν.Ic_eq (fun ζ => D ζ.1.1) L W2
  rw [hH', eu, fL1, hIc, hD1, fL1] at hr
  have hxw := hadm w (hw.trans hH4) hwJ
  have hxb := hadm b (hb.trans hH4) hbJ
  have p1 := mul_le_mul_of_nonneg_left (show 3 * h - 2 * m ≤ 3 * h - μ.Hc (Pt A D w) W -
    μ.Hc (Pt A D b) W by linarith) hg1
  nlinarith

end cornerR
end AK
