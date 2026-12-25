import ArithmeticKakeya.DoubleBad

/-!
# Part VI §4: the uniform bound (D7) on `z = H(P_{w,2} + λ D₃)`.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace AK
open KT KT.FinDist

/-- `A₀` and `A₁` of (D7). -/
def A0D (M B h q : ℝ) : ℝ := 3 * M + 2 * B - 2 * h - 2 * q
def A1D (M B h q : ℝ) : ℝ := (38 * M + 18 * B - 24 * h - 18 * q) / 10

section
variable {α ω : Type} [DecidableEq α] [DecidableEq ω] {μ : FinDist α} {W : α → ω} {A D : α → ℝ}

lemma two_cond21 (w : ℚ) {β : Type} [DecidableEq β] (X : α × α → β) :
    (two μ W A D w).Hc X (fun z => W z.2) = (two μ W A D w).Hc X (fun z => W z.1) :=
  (two μ W A D w).Hc_cond_congr (fun p => p) (fun p => p)
    (fun z hz => ((two_mem μ W A D hz).2.2.1).symm) (fun z hz => (two_mem μ W A D hz).2.2.1)

lemma two_swap (w s t : ℚ) :
    (two μ W A D w).Hc (fun z => (Pt A D s z.1, Pt A D t z.2)) (fun z => W z.1) =
      (two μ W A D w).Hc (fun z => (Pt A D t z.1, Pt A D s z.2)) (fun z => W z.1) := by
  have e : (two μ W A D w).Hc (fun z => (Pt A D s z.1, Pt A D t z.2)) (fun z => W z.2) =
      (two μ W A D w).Hc (fun z => (Pt A D s z.2, Pt A D t z.1)) (fun z => W z.1) :=
    Hc_of_sameLaw (glue_swap μ (fun x => (W x, Pt A D w x))
      (fun z => ((Pt A D s z.2, Pt A D t z.1), W z.1)))
  rw [← two_cond21]
  refine e.trans ?_
  exact (two μ W A D w).Hc_congr_of_det _ (fun p => p.1.swap) (fun p => p.1.swap)
    (fun _ _ => rfl) (fun _ _ => rfl)

end

theorem zup_triple {α ω : Type} [DecidableEq α] [DecidableEq ω] {μ : FinDist α} {W : α → ω}
    {A D : α → ℝ} (hg : IsGraph μ W A D) {n j : ℕ} {a f z1 z2 zb an bn cn : ℝ}
    (hD : DC n a f) (hZ : ZC n z1 z2 zb) {Hs : ℕ} (hS : SampleRule an bn cn Hs)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (han : an < 1) (hanc : 0 ≤ 1 - an - cn) (hzb : 0 ≤ zb)
    {Jx : Finset ℚ} (hJx : Jx.card ≤ j) {Hbox Kw : ℕ} (hKw : 2 ≤ Kw)
    (hb1 : Q n j * Kw ^ 2 ≤ Hbox)
    (hb2 : 3 * Kw * Q n j * Kw * (Hs * (2 * (Q n (j + 2) * Kw) * (2 * (Q n (j + 2) * Kw)))) ≤ Hbox)
    (hb3 : Q n (j + 2) ≤ Hbox) {M B : ℝ}
    (hcap : ∀ t : ℚ, ht t ≤ Hbox → t ∉ Jx → μ.Hc (Pt A D t) W ≤ M)
    (hmark : μ.Hc (Pt A D 0) W ≤ B) (hBM : B ≤ M)
    {w b lam : ℚ} (hwb : w ≠ b) (hb0 : b ≠ 0) (hw0 : w ≠ 0) (hbJ : b ∉ Jx) (hbK : ht b ≤ Kw)
    (hl : lam ∉ badL w b Jx) (htK : ht (tS w b lam) ≤ Kw) (hgK : ht (gS w b lam) ≤ Kw) :
    (two μ W A D b).Hc (fun z => Pt A D w z.1 + (lam : ℝ) * D z.2) (fun z => W z.1) ≤
        A0D M B (μ.Hc D W) (qD a f z1 z2 zb an bn cn M (μ.Hc D W) (M - B)) ∧
      ∀ ρ' : ℝ, ρ' ≤ rhoT μ W A D b (tM w b lam) (gM w b lam) M →
      (two μ W A D b).Hc (fun z => Pt A D w z.1 + (lam : ℝ) * D z.2) (fun z => W z.1) ≤
        A1D M B (μ.Hc D W) (qD a f z1 z2 zb an bn cn M (μ.Hc D W) (M - B)) - 2 / 5 * ρ' := by
  have hg0 := hg
  obtain ⟨φ, hφ⟩ := hg
  have ok := badL_ok hwb hb0 hw0 hl
  set q := qD a f z1 z2 zb an bn cn M (μ.Hc D W) (M - B) with hq
  have nE : ∀ {v : ℚ}, v ∉ excE b Jx → v ≠ 0 ∧ v ≠ b ∧ v ∉ Jx := fun {v} hv => by
    unfold excE at hv
    simp only [Finset.mem_insert, not_or] at hv
    exact hv
  obtain ⟨t0, tb, tJ⟩ := nE ok.t
  obtain ⟨g0, gb, gJ⟩ := nE ok.g
  -- (D3) at the two pairs `(t_*, 0)` and `(0, g_*)`, meeting at `b`
  have p1 := pair_mark hg0 hD hZ hS ha0 ha1 han hanc hzb hJx hKw hb1 hb2 hb3 hcap hmark hBM
    hb0 t0 tb hbJ tJ hbK htK
  have p2 := pair_mark hg0 hD hZ hS ha0 ha1 han hanc hzb hJx hKw hb1 hb2 hb3 hcap hmark hBM
    hb0 g0 gb hbJ gJ hbK hgK
  rw [two_cond21] at p1 p2
  rw [two_swap] at p2
  have hxb : μ.Hc (Pt A D b) W ≤ M := hcap b (hbK.trans (by
    have := Q_pos n j; nlinarith)) hbJ
  have hm1 : b * (w + lam) / w / 2 - b ≠ 0 := by
    intro e; apply ok.lw'
    have : b * (w + lam) - 2 * w * b = 0 := by field_simp at e; linarith
    have : b * (lam - w) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hb0
    · linarith
  have hm2 : b * (w + lam) / w / 2 - b - lam ≠ 0 := by
    intro e; apply ok.lr
    have : b * (w + lam) - 2 * w * b - 2 * w * lam = 0 := by field_simp at e; linarith
    linarith
  have h1 : (two μ W A D b).Hc (fun z => (Pt A D (tf w b lam 0) z.1, Pt A D 0 z.2))
      (fun z => W z.1) ≤ M + B - q := by rw [tf_zero ok.lb]; exact p1
  have h2 : (two μ W A D b).Hc (fun z => (Pt A D (tf w b lam (b * (w + lam) / w)) z.1,
      Pt A D (b * (w + lam) / w) z.2)) (fun z => W z.1) ≤ M + B - q := by
    have := tf_gS (b := b) (lam := lam) hw0
    unfold gS at this p2
    rw [this]; exact p2
  have hmain := fun Xm (h3 : (two μ W A D b).Hc
      (fun z => (Pt A D (tf w b lam (b * (w + lam) / w / 2)) z.1,
        Pt A D (b * (w + lam) / w / 2) z.2)) (fun z => W z.1) ≤ Xm) =>
    mid_core hφ w b lam hwb hb0 hw0 ok.l0 ok.lw ok.lb hm1 hm2 h1 h2 h3
  set z := (two μ W A D b).Hc (fun z => Pt A D w z.1 + (lam : ℝ) * D z.2) (fun z => W z.1)
    with hzd
  have hmid : (two μ W A D b).Hc
      (fun z => (Pt A D (tf w b lam (b * (w + lam) / w / 2)) z.1,
        Pt A D (b * (w + lam) / w / 2) z.2)) (fun z => W z.1) =
      2 * M - rhoT μ W A D b (tM w b lam) (gM w b lam) M := by
    have := tf_gM hw0 hb0 ok.lr
    unfold gM gS at this
    unfold rhoT gM gS
    rw [this]; ring
  obtain ⟨r1, -⟩ := hmain _ hmid.le
  constructor
  · unfold A0D; linarith
  · intro ρ' hρ'
    obtain ⟨-, r2⟩ := hmain (2 * M - ρ') (by rw [hmid]; linarith)
    unfold A1D; linarith

end AK
