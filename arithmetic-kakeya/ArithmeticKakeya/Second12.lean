import ArithmeticKakeya.RowCommon

/-!
# The second bound (10)–(12) for rows 1 and 2 (Masumoto, MANUSCRIPT.md §4)

The outer is redrawn over the inner readout `Xν` (a function of `Dν` given the condition),
the new inner graph is `(-X, N)` under `(W, Y + N)`, the new readout is `ψ(N, W)` and the
auxiliary graph is `(ψ(N, W), N)`; old row 2 then gives the bound.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

theorem second12 {n : ℕ} {f2 g2 r2 : ℝ} (hR2 : Row2 n f2 g2 r2) (hk2 : 0 < f2 - g2 - 1)
    (hf2 : 0 ≤ f2) {αo β ω : Type} [DecidableEq ω] (μo : FinDist αo) (Wo : αo → ω)
    (X Y : αo → ℝ) (ν : FinDist β) (Wν : β → ω) (Dν Xν N : β → ℝ) (j : ℕ) (m mν J : ℝ)
    (hgo : IsGraph μo Wo X Y) (hco : Cap μo Wo X Y (Q (n + 1) j) j m)
    {ψ : ℝ × ω → ℝ} (hψ : ∀ y ∈ ν.s, Xν y = ψ (Dν y, Wν y))
    (hcν : Cap ν Wν Xν Dν (Q (n + 1) j) j mν)
    (hN : SameLaw ν (fun y => (Wν y, N y)) ν (fun y => (Wν y, Dν y)))
    (hlaw1 : SameLaw μo (fun x => (Wo x, X x)) ν (fun y => (Wν y, Xν y)))
    (hJ : ∀ s ∈ Qset (Q n (2 * j + 6)), s ≠ 0 →
      ν.Ic Xν (fun y => N y - Xν y / (s : ℝ)) Wν ≤ J) :
    (1 + f2) * (μo.Hc Y Wo - m) ≤ f2 * J + (f2 - g2) * ν.Hc Dν Wν + r2 * mν := by
  classical
  obtain ⟨-, -, -, hPQ⟩ := row_heights n j
  set P := Q n (2 * j + 6) with hPdef
  set u := ν.Hc Dν Wν with hudef
  obtain ⟨φo, hφo⟩ := hgo
  set μγ := glue μo ν (fun x => (Wo x, X x)) (fun y => (Wν y, Xν y)) hlaw1 with hμγ
  have key : ∀ z ∈ μγ.s, Wo z.1 = Wν z.2 ∧ X z.1 = Xν z.2 := fun z hz => by
    have := glue_key hz; simp only [Prod.mk.injEq] at this; exact this
  set No : αo × β → ℝ := fun z => N z.2 with hNo
  set U : αo × β → ℝ := fun z => Y z.1 + No z with hU
  set Δ := μγ.Ic No U (fun z => Wo z.1) with hΔ
  have hΔ0 : 0 ≤ Δ := μγ.Ic_nonneg _ _ _
  have hM := glue_markov μo ν Wo X Y Wν Xν hlaw1 hφo N
  have hY : μγ.Hc (fun z => Y z.1) (fun z => Wo z.1) = μo.Hc Y Wo :=
    Hc_of_sameLaw (sameLaw_glue_fst (hfg := hlaw1) (fun x => (Y x, Wo x)))
  have hNoW : μγ.Hc No (fun z => Wo z.1) = u := by
    refine (μγ.Hc_congr (X' := No) (W' := fun z => Wν z.2) (fun _ _ => rfl)
      (fun z hz => (key z hz).1)).trans ?_
    refine (Hc_of_sameLaw (sameLaw_glue_snd (hfg := hlaw1) (fun y => (N y, Wν y)))).trans ?_
    exact Hc_of_sameLaw (hN.comp Prod.swap)
  obtain ⟨Jo, hJo, hcJo⟩ := hco
  have htr : ∀ s ∈ Qset P, s ∉ insert 0 Jo →
      μγ.Hc (Pt (fun z => -X z.1) No s) (fun z => (Wo z.1, U z)) ≤
        J - (μo.Hc Y Wo - m) + u - Δ := by
    intro s hs hsJ
    rw [Finset.mem_insert, not_or] at hsJ
    have hcap : μγ.Hc (Pt (fun z => X z.1) (fun z => Y z.1) s) (fun z => Wo z.1) ≤ m :=
      (Hc_of_sameLaw (sameLaw_glue_fst (hfg := hlaw1)
        (fun x => (Pt X Y s x, Wo x)))).trans_le (hcJo s (Qset_mono hPQ hs) hsJ.2)
    have hJs : μγ.Ic (fun z => X z.1) (fun z => No z - X z.1 / (s : ℝ)) (fun z => Wo z.1) ≤ J := by
      rw [μγ.Ic_congr (X' := fun z => Xν z.2) (Y' := fun z => N z.2 - Xν z.2 / (s : ℝ))
        (W' := fun z => Wν z.2) (fun z hz => (key z hz).2)
        (fun z hz => by rw [(key z hz).2]) (fun z hz => (key z hz).1)]
      refine (Ic_of_sameLaw (sameLaw_glue_snd (hfg := hlaw1) (fun y => (Xν y,
        N y - Xν y / (s : ℝ), Wν y)))).trans_le ?_
      exact hJ s hs hsJ.1
    have := transfer μγ (fun z => Wo z.1) (fun z => X z.1) (fun z => Y z.1) No
      (φo := φo) (fun z hz => hφo z.1 (glue_mem hz).1) hM s hsJ.1 hcap hJs
    rw [hY, hNoW] at this
    exact this
  have hgi2 : IsGraph μγ (fun z => (Wo z.1, U z)) (fun z => -X z.1) No :=
    ⟨fun p => -φo (p.2.2 - p.1, p.2.1), fun z hz => by
      simp only [hU]; rw [hφo z.1 (glue_mem hz).1]; ring_nf⟩
  have hci2 : Cap μγ (fun z => (Wo z.1, U z)) (fun z => -X z.1) No P (2 * j + 6)
      (J - (μo.Hc Y Wo - m) + u - Δ) :=
    ⟨insert 0 Jo, (Finset.card_insert_le _ _).trans (by omega), htr⟩
  -- the auxiliary graph `(ψ(N, W), N)`
  set A2 : αo × β → ℝ := fun z => ψ (No z, Wo z.1) with hA2
  have hgaux : IsGraph μγ (fun z => (Wo z.1, U z)) A2 No :=
    ⟨fun p => ψ (p.1, p.2.1), fun _ _ => rfl⟩
  have hcaux : Cap μγ (fun z => (Wo z.1, U z)) A2 No P (2 * j + 6) mν := by
    obtain ⟨Ji, hJi, hci⟩ := hcν
    refine ⟨Ji, hJi.trans (by omega), fun t ht htJ => ?_⟩
    refine (μγ.Hc_anti (X := Pt A2 No t) (W := fun z => Wo z.1)
      (W' := fun z => (Wo z.1, U z)) Prod.fst (fun _ _ => rfl)).trans ?_
    refine le_of_eq_of_le (μγ.Hc_congr (X' := fun z => ψ (N z.2, Wν z.2) + (t : ℝ) * N z.2)
      (W' := fun z => Wν z.2) (fun z hz => by simp only [Pt, hA2, hNo, (key z hz).1])
      (fun z hz => (key z hz).1)) ?_
    refine le_of_eq_of_le (Hc_of_sameLaw (sameLaw_glue_snd (hfg := hlaw1)
      (fun y => (ψ (N y, Wν y) + (t : ℝ) * N y, Wν y)))) ?_
    refine le_of_eq_of_le (Hc_of_sameLaw (hN.comp
      (fun p => (ψ (p.2, p.1) + (t : ℝ) * p.2, p.1)))) ?_
    refine le_of_eq_of_le (ν.Hc_congr (X' := Pt Xν Dν t) (W' := Wν)
      (fun y hy => by simp only [Pt, hψ y hy]) (fun _ _ => rfl)) ?_
    exact hci t (Qset_mono hPQ ht) htJ
  have hlaw2 : SameLaw μo (fun x => (Wo x, X x)) μγ (fun z => (Wo z.1, A2 z)) := by
    refine hlaw1.trans ?_
    have h1 : SameLaw ν (fun y => (Wν y, Xν y)) ν (fun y => (Wν y, ψ (Dν y, Wν y))) :=
      (SameLaw.refl' ν _).congr_right (fun y hy => by rw [hψ y hy])
    refine h1.trans ?_
    have h2 := (hN.comp (fun p => (p.1, ψ (p.2, p.1)))).symm
    refine h2.trans ?_
    refine (sameLaw_glue_snd (hfg := hlaw1) (fun y => (Wν y, ψ (N y, Wν y)))).symm.congr_right ?_
    intro z hz; simp only [hA2, hNo, (key z hz).1]
  obtain ⟨μ2, W2, X2, Y2, hg2, hc2, hl2, hH2⟩ :=
    reglue μo Wo X Y μγ (fun z => Wo z.1) A2 U hlaw2 ⟨φo, hφo⟩ ⟨Jo, hJo, hcJo⟩
  have r := hR2 μ2 W2 X2 Y2 μγ (fun z => (Wo z.1, U z)) (fun z => -X z.1) A2 No (2 * j + 6) m
    (J - (μo.Hc Y Wo - m) + u - Δ) mν hg2 ((hc2.mono_height hPQ).mono_exc (by omega))
    hgi2 hci2 hgaux hcaux hl2
  have hNoU : μγ.Hc No (fun z => (Wo z.1, U z)) = u - Δ := by
    have := μγ.Ic_eq No U (fun z => Wo z.1); rw [hNoW] at this; linarith
  have hΔ' : μγ.Ic A2 U (fun z => Wo z.1) ≤ Δ :=
    μγ.Ic_le_of_det_left (X := A2) (X' := No) (fun z => Wo z.1) ψ (fun _ _ => rfl)
  rw [hH2, hNoU] at r
  have hkΔ : 0 ≤ (f2 - g2 - 1) * Δ := mul_nonneg hk2.le hΔ0
  linarith

end AK
