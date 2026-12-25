import ArithmeticKakeya.DoubleFinal

/-! One stage of **double**: (D10) for a fixed triple `(w; c, b)` of height `≤ F`. -/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace AK
attribute [local irreducible] Q
open KT KT.FinDist

theorem double_stage {α ω : Type} [DecidableEq α] [DecidableEq ω] {μ : FinDist α} {W : α → ω}
    {A D : α → ℝ} (hg : IsGraph μ W A D) {n j : ℕ}
    {a f z1 z2 zb l c0 an bn cn ak bk ck : ℝ}
    (hD : DC n a f) (hZ : ZC n z1 z2 zb) (hDt : DC n l c0) {Hs : ℕ}
    (hSn : SampleRule an bn cn Hs) (hSk : SampleRule ak bk ck Hs)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (han : an < 1) (hanc : 0 ≤ 1 - an - cn) (hzb : 0 ≤ zb)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hak : ak ≤ 1) (hakc : 0 ≤ 1 - ak - ck)
    {Jx : Finset ℚ} (hJx : Jx.card ≤ j) {Hbox X Y F : ℕ} {M B : ℝ}
    (hcap : ∀ t : ℚ, ht t ≤ Hbox → t ∉ Jx → μ.Hc (Pt A D t) W ≤ M)
    (hmark : μ.Hc (Pt A D 0) W ≤ B) (hBM : B ≤ M)
    (hXj : 5 * j + 36 ≤ X) (hY4 : 32 * X ≤ Y) (hXY : X ≤ Y) (hHsY : Hs ≤ Y)
    (hQjD : Q n (5 * j + 15) ≤ Y) (hQj : Q n j ≤ Y) (hQj2 : Q n (j + 2) ≤ Y)
    (hFY : Y ≤ F) (hF2 : F ^ 1024 ≤ Hbox)
    {w c b : ℚ} (hwF : ht w ≤ F) (hcF : ht c ≤ F) (hbF : ht b ≤ F) (hw0 : w ≠ 0) (hwJ : w ∉ Jx)
    (hc0 : c ≠ 0) (hcJ : c ∉ Jx) (hb0 : b ≠ 0) (hbJ : b ∉ Jx) (hcw : c ≠ w) (hbw : b ≠ w)
    {ρn : ℝ}
    (hnext : ∀ t g : ℚ, ht t ≤ F ^ 31 → ht g ≤ F ^ 31 → t ≠ 0 → t ∉ Jx → g ≠ 0 → g ∉ Jx →
      t ≠ b → g ≠ b → ρn ≤ rhoT μ W A D b t g M) :
    T0D l c0 ak bk ck M (μ.Hc D W) (M - B) ≤
        A0D M B (μ.Hc D W) (qD a f z1 z2 zb an bn cn M (μ.Hc D W) (M - B)) +
          (1 - l) * (1 - ak) * rhoT μ W A D w c b M ∧
      T0D l c0 ak bk ck M (μ.Hc D W) (M - B) ≤
        A1D M B (μ.Hc D W) (qD a f z1 z2 zb an bn cn M (μ.Hc D W) (M - B)) - 2 / 5 * ρn +
          (1 - l) * (1 - ak) * rhoT μ W A D w c b M := by
  set h := μ.Hc D W with hhd
  set q := qD a f z1 z2 zb an bn cn M h (M - B) with hq
  have F1 : 1 ≤ F := by omega
  have hF31 : F ≤ F ^ 31 := by
    calc F = F ^ 1 := (pow_one F).symm
      _ ≤ F ^ 31 := Nat.pow_le_pow_right F1 (by norm_num)
  have hFb : F ≤ Hbox := (hF31.trans (Nat.pow_le_pow_right F1 (by norm_num))).trans hF2
  have hBc := badL_card w b Jx
  obtain ⟨T, hT1, hTle, hT⟩ := exists_T (badL w b Jx) hw0 hc0 Hs
  have hTY : T ≤ Y ^ 4 := by
    have e1 : (badL w b Jx).card * ((2 * Hs + 1) * Hs) ≤ X * ((2 * Y + 1) * Y) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hHsY)
    have h4 : 4 * X ≤ Y := by omega
    have e2 : X * ((2 * Y + 1) * Y) + 1 ≤ Y ^ 4 := by
      have : X * ((2 * Y + 1) * Y) + 1 ≤ X * (4 * Y * Y) := by nlinarith
      calc X * ((2 * Y + 1) * Y) + 1 ≤ X * (4 * Y * Y) := this
        _ = (4 * X) * Y * Y := by ring
        _ ≤ Y * Y * Y := by gcongr
        _ ≤ Y * Y * Y * Y := Nat.le_mul_of_pos_right _ (by omega)
        _ = Y ^ 4 := by ring
    omega
  have hKl := hgen_Kl hTY hHsY hQjD (by omega) hFY
  obtain ⟨pb1, pb2, pb3⟩ := hgen_pm hQj hQj2 hHsY (by omega) hFY
  have hbx : ht b ≤ F ^ 31 := hbF.trans hF31
  have hK2 : 2 ≤ F ^ 31 := by omega
  have zup : ∀ lam : ℚ, lam ∉ badL w b Jx → ht lam ≤ F ^ 10 →
      (two μ W A D b).Hc (fun z => Pt A D w z.1 + (lam : ℝ) * D z.2) (fun z => W z.1) ≤
        A0D M B h q ∧
      ∀ ρ' : ℝ, ρ' ≤ rhoT μ W A D b (tM w b lam) (gM w b lam) M →
      (two μ W A D b).Hc (fun z => Pt A D w z.1 + (lam : ℝ) * D z.2) (fun z => W z.1) ≤
        A1D M B h q - 2 / 5 * ρ' := by
    intro lam hl hlK
    obtain ⟨g1, g2, -, -⟩ := ht_four (by omega) hwF hbF hlK
    exact zup_triple hg hD hZ hSn ha0 ha1 han hanc hzb hJx hK2
      (pb1.trans hF2) (pb2.trans hF2) (pb3.trans hF2) hcap hmark hBM (Ne.symm hbw) hb0 hw0
      hbJ hbx hl g2 g1
  have hJe : Jx.card + (badL w b Jx).card + 2 ≤ 5 * j + 15 := by omega
  have hQb : Q n (5 * j + 15) ≤ Hbox := (hQjD.trans hFY).trans hFb
  have s0 := stage_lower hg hDt hSk hl0 hl1 hak hakc hT1 hJe hQb hKl hcap hmark hBM hw0 hc0 hcw
    (Ne.symm hbw) ⟨hwF.trans hFb, hwJ⟩ ⟨hbF.trans hFb, hbJ⟩ ⟨hcF.trans hFb, hcJ⟩ hwF hcF hT
    (fun lam hl hlK => (zup lam hl hlK).1)
  have s1 := stage_lower hg hDt hSk hl0 hl1 hak hakc hT1 hJe hQb hKl hcap hmark hBM hw0 hc0 hcw
    (Ne.symm hbw) ⟨hwF.trans hFb, hwJ⟩ ⟨hbF.trans hFb, hbJ⟩ ⟨hcF.trans hFb, hcJ⟩ hwF hcF hT
    (Zup := A1D M B h q - 2 / 5 * ρn) (fun lam hl hlK => by
      refine (zup lam hl hlK).2 _ ?_
      obtain ⟨g1, g2, g3, g4⟩ := ht_four (by omega) hwF hbF hlK
      have ok := badL_ok (Ne.symm hbw) hb0 hw0 hl
      have nE : ∀ {v : ℚ}, v ∉ excE b Jx → v ≠ 0 ∧ v ≠ b ∧ v ∉ Jx := fun {v} hv => by
        unfold excE at hv
        simp only [Finset.mem_insert, not_or] at hv
        exact hv
      obtain ⟨tm0, tmb, tmJ⟩ := nE ok.tm
      obtain ⟨gm0, gmb, gmJ⟩ := nE ok.gm
      exact hnext _ _ g4 g3 tm0 tmJ gm0 gmJ tmb gmb)
  constructor
  · linarith
  · linarith

end AK
