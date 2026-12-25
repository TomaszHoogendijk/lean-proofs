import ArithmeticKakeya.RowCommon
import ArithmeticKakeya.Row0Step

/-!
# Row 0 at stage `n+1`, with separate direct and return rows (renew0) (Masumoto, MANUSCRIPT.md §4, (9)–(12), (14), `V₀⁺ = C(V₀; A₀(V₀))`)
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

theorem row0_stepG {n : ℕ} {a d f g fR gR f' g' : ℝ} (hO : Obs n a d) (hR : Row0 n f g)
    (hRR : Row0 n fR gR) (hk : 0 < f - g - 1) (hf : 0 ≤ f) (hkR : 0 < fR - gR - 1) (hfR : 0 ≤ fR)
    (hf' : (fR / (1 + fR) * (f * a) + (f - g - 1) * 0) / (fR / (1 + fR) + (f - g - 1)) ≤ f')
    (hg' : g' ≤ (fR / (1 + fR) * (f * d + g) + (f - g - 1) * (-(fR - gR) / (1 + fR))) /
      (fR / (1 + fR) + (f - g - 1))) :
    Row0 (n + 1) f' g' := by
  classical
  intro αo αi ω _ μo Wo X Y μi Wi A D j m mu lam ξ hgo hco hgi hci hlam hlaw
  obtain ⟨hK2, hQK, hPK, hPQ⟩ := row_heights n j
  set P := Q n (2 * j + 6) with hPdef
  set K := P ^ 2 with hKdef
  have hmu : 0 ≤ mu := hci.m_nonneg (by have := Q_ge (n + 1) j; omega)
  have hm : 0 ≤ m := hco.m_nonneg (by have := Q_ge (n + 1) j; omega)
  set u := μi.Hc D Wi with hudef
  have hu0 : 0 ≤ u := μi.Hc_nonneg D Wi
  obtain ⟨β, ν, π, N, c, hπ, hN, -, hobs⟩ :=
    hO K hK2 μi Wi A D j mu hgi (hci.mono_height hQK) false
  have memπ : ∀ y ∈ ν.s, π y ∈ μi.s := fun y hy => hπ.mem_id hy
  obtain ⟨φ, hφ⟩ := hgi
  obtain ⟨φo, hφo⟩ := hgo
  set Tf : ℚ → ℝ := fun κ =>
    ν.Ic (D ∘ π) (fun y => N y + (κ : ℝ) * readX false A D (π y)) (Wi ∘ π) with hTf
  obtain ⟨κs, hκs, hκs0, hTmax⟩ := exists_max_T K (by omega) Tf
  set T := Tf κs with hTdef
  have hu : ν.Hc (D ∘ π) (Wi ∘ π) = u := Hc_of_sameLaw (hπ.comp (fun x => (D x, Wi x)))
  set Xi : β → ℝ := fun y => lam * D (π y) + ξ (Wi (π y)) with hXi
  have hlaw1 : SameLaw μo (fun x => (Wo x, X x)) ν (fun y => (Wi (π y), Xi y)) :=
    hlaw.trans (hπ.comp (fun x => (Wi x, lam * D x + ξ (Wi x)))).symm
  ------------------------------------------------------------------ (9)
  have h9 : μo.Hc Y Wo - m ≤ -(f - g - 1) * T + (f * a) * mu - (f * d + g) * u + 0 * 0 := by
    set V : β → ℝ := fun y => N y + (κs : ℝ) * readX false A D (π y) with hV
    have hcapV := hobs κs hκs hκs0
    obtain ⟨μ1, W1, X1, Y1, hg1, hc1, hl1, hH1⟩ :=
      reglue μo Wo X Y ν (Wi ∘ π) Xi V hlaw1 ⟨φo, hφo⟩ hco
    have hgi1 : IsGraph ν (fun y => (Wi (π y), V y)) (newA false (A ∘ π) (D ∘ π) c)
        (newD false (A ∘ π) (D ∘ π) c) :=
      ⟨fun p => φ (p.1, p.2.1) + (c : ℝ) * p.1, fun y hy => by
        simp only [newA, newD, Bool.false_eq_true, ite_false, Function.comp, hφ _ (memπ y hy)]⟩
    have hl1' : SameLaw μ1 (fun x => (W1 x, X1 x)) ν
        (fun y => ((Wi (π y), V y), lam * newD false (A ∘ π) (D ∘ π) c y +
          (fun p : ω × ℝ => ξ p.1) (Wi (π y), V y))) := hl1
    have r := hR μ1 W1 X1 Y1 ν (fun y => (Wi (π y), V y)) _ _ (2 * j + 6) m
      (a * mu - d * u - T) lam (fun p => ξ p.1) hg1
      ((hc1.mono_height hPQ).mono_exc (by omega)) hgi1
      ((hcapV.mono_height hPK).mono_exc (by omega)) hlam hl1'
    have hI : ν.Ic Xi V (Wi ∘ π) ≤ T :=
      ν.Ic_le_of_det_left (X := Xi) (X' := D ∘ π) (Wi ∘ π) (fun p => lam * p.1 + ξ p.2)
        (fun _ _ => rfl)
    have hD' : ν.Hc (newD false (A ∘ π) (D ∘ π) c) (fun y => (Wi (π y), V y)) = u - T := by
      have := ν.Ic_eq (D ∘ π) V (Wi ∘ π)
      have e : newD false (A ∘ π) (D ∘ π) c = D ∘ π := by
        funext y; simp [newD]
      rw [e, ← hu]
      simp only [hTdef, hTf, Function.comp_apply] at this ⊢
      linarith
    rw [hH1, hD'] at r
    nlinarith
  ------------------------------------------------------------------ second bound (10)–(12)
  have h2 : μo.Hc Y Wo - m ≤ fR / (1 + fR) * T + 0 * mu - (-(fR - gR) / (1 + fR)) * u + 0 * 0 := by
    set μγ := glue μo ν (fun x => (Wo x, X x)) (fun y => (Wi (π y), Xi y)) hlaw1 with hμγ
    have key : ∀ z ∈ μγ.s, Wo z.1 = Wi (π z.2) ∧ X z.1 = Xi z.2 := fun z hz => by
      have := glue_key hz; simp only [Prod.mk.injEq] at this; exact this
    set No : αo × β → ℝ := fun z => lam * N z.2 + ξ (Wi (π z.2)) with hNo
    set U : αo × β → ℝ := fun z => Y z.1 + No z with hU
    set Δ := μγ.Ic No U (fun z => Wo z.1) with hΔ
    have hΔ0 : 0 ≤ Δ := μγ.Ic_nonneg _ _ _
    have hM := glue_markov μo ν Wo X Y (fun y => Wi (π y)) Xi hlaw1 hφo
      (fun y => lam * N y + ξ (Wi (π y)))
    have hY : μγ.Hc (fun z => Y z.1) (fun z => Wo z.1) = μo.Hc Y Wo :=
      Hc_of_sameLaw (sameLaw_glue_fst (fun x => (Y x, Wo x)))
    have hNo : μγ.Hc No (fun z => Wo z.1) = u := by
      refine (μγ.Hc_congr (X' := No) (W' := fun z => Wi (π z.2)) (fun _ _ => rfl)
        (fun z hz => (key z hz).1)).trans ?_
      refine (Hc_of_sameLaw (sameLaw_glue_snd (hfg := hlaw1)
        (fun y => (lam * N y + ξ (Wi (π y)), Wi (π y))))).trans ?_
      refine (ν.Hc_congr_of_det (X := fun y => lam * N y + ξ (Wi (π y))) (Y := N) _
        (fun p => lam * p.1 + ξ p.2) (fun p => (p.1 - ξ p.2) / lam) (fun _ _ => rfl)
        (fun _ _ => by field_simp; ring)).trans ?_
      exact Hc_of_sameLaw (hN.comp Prod.swap)
    obtain ⟨Jo, hJo, hcJo⟩ := hco
    -- the transfer at every allowed s
    have htr : ∀ s ∈ Qset P, s ∉ insert 0 Jo →
        μγ.Hc (Pt (fun z => -X z.1) No s) (fun z => (Wo z.1, U z)) ≤
          T - (μo.Hc Y Wo - m) + u - Δ := by
      intro s hs hsJ
      rw [Finset.mem_insert, not_or] at hsJ
      have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast hsJ.1
      have hcap : μγ.Hc (Pt (fun z => X z.1) (fun z => Y z.1) s) (fun z => Wo z.1) ≤ m := by
        exact (Hc_of_sameLaw (sameLaw_glue_fst (hfg := hlaw1)
          (fun x => (Pt X Y s x, Wo x)))).trans_le (hcJo s (Qset_mono hPQ hs) hsJ.2)
      have hJ : μγ.Ic (fun z => X z.1) (fun z => No z - X z.1 / (s : ℝ)) (fun z => Wo z.1) ≤ T := by
        have e1 : μγ.Ic (fun z => X z.1) (fun z => No z - X z.1 / (s : ℝ)) (fun z => Wo z.1) =
            μγ.Ic (fun z => D (π z.2)) (fun z => N z.2 + ((-1 / s : ℚ) : ℝ) * D (π z.2))
              (fun z => Wi (π z.2)) := by
          rw [μγ.Ic_congr (X' := fun z => Xi z.2) (Y' := fun z => No z - Xi z.2 / (s : ℝ))
            (W' := fun z => Wi (π z.2)) (fun z hz => (key z hz).2)
            (fun z hz => by rw [(key z hz).2]) (fun z hz => (key z hz).1)]
          refine μγ.Ic_congr_of_det _ (fun p => (p.1 - ξ p.2) / lam) (fun p => lam * p.1 + ξ p.2)
            (fun p => (p.1 - ξ p.2 * (1 - 1 / (s : ℝ))) / lam)
            (fun p => lam * p.1 + ξ p.2 * (1 - 1 / (s : ℝ)))
            (fun z _ => by simp only [hXi]; field_simp; ring) (fun z _ => by simp only [hXi])
            (fun z _ => by simp only [hNo, hXi]; push_cast; field_simp; ring)
            (fun z _ => by simp only [hNo, hXi]; push_cast; field_simp; ring)
        rw [e1]
        refine (Ic_of_sameLaw (sameLaw_glue_snd (hfg := hlaw1) (fun y => (D (π y),
          N y + ((-1 / s : ℚ) : ℝ) * D (π y), Wi (π y))))).trans_le ?_
        have hκ : (-1 / s : ℚ) ∈ Qset K := mem_Qset.2 ((ht_neg_inv s).trans
          ((mem_Qset.1 hs).trans hPK))
        have hκ0 : (-1 / s : ℚ) ≠ 0 := div_ne_zero (by norm_num) hsJ.1
        exact hTmax _ hκ hκ0
      have := transfer μγ (fun z => Wo z.1) (fun z => X z.1) (fun z => Y z.1) No
        (φo := φo) (fun z hz => hφo z.1 (glue_mem hz).1) hM s hsJ.1 hcap hJ
      rw [hY, hNo] at this
      exact this
    -- the new inner graph (-X, N_o) under (W, U); its readout N_o
    have hgi2 : IsGraph μγ (fun z => (Wo z.1, U z)) (fun z => -X z.1) No :=
      ⟨fun p => -φo (p.2.2 - p.1, p.2.1), fun z hz => by
        simp only [hU]; rw [hφo z.1 (glue_mem hz).1]; ring_nf⟩
    have hci2 : Cap μγ (fun z => (Wo z.1, U z)) (fun z => -X z.1) No P (2 * j + 6)
        (T - (μo.Hc Y Wo - m) + u - Δ) :=
      ⟨insert 0 Jo, (Finset.card_insert_le _ _).trans (by omega), htr⟩
    have hlaw2 : SameLaw μo (fun x => (Wo x, X x)) μγ (fun z => (Wo z.1, No z)) := by
      refine hlaw.trans (SameLaw.symm ?_)
      refine SameLaw.congr_left (X := fun z => (Wi (π z.2), lam * N z.2 + ξ (Wi (π z.2)))) ?_
        (fun z hz => by rw [(key z hz).1])
      refine (sameLaw_glue_snd (fun y => (Wi (π y), lam * N y + ξ (Wi (π y))))).trans ?_
      exact hN.comp (fun p => (p.1, lam * p.2 + ξ p.1))
    obtain ⟨μ2, W2, X2, Y2, hg2, hc2, hl2, hH2⟩ :=
      reglue μo Wo X Y μγ (fun z => Wo z.1) No U hlaw2 ⟨φo, hφo⟩
        ⟨Jo, hJo, hcJo⟩
    have hl2' : SameLaw μ2 (fun x => (W2 x, X2 x)) μγ
        (fun z => ((Wo z.1, U z), 1 * No z + (fun _ : ω × ℝ => (0 : ℝ)) (Wo z.1, U z))) :=
      hl2.congr_right (fun z _ => by simp)
    have r := hRR μ2 W2 X2 Y2 μγ (fun z => (Wo z.1, U z)) (fun z => -X z.1) No (2 * j + 6) m
      (T - (μo.Hc Y Wo - m) + u - Δ) 1 (fun _ => 0) hg2
      ((hc2.mono_height hPQ).mono_exc (by omega)) hgi2 hci2 one_ne_zero hl2'
    have hNoU : μγ.Hc No (fun z => (Wo z.1, U z)) = u - Δ := by
      have := μγ.Ic_eq No U (fun z => Wo z.1); rw [hNo] at this; linarith
    rw [hH2, hNoU] at r
    have h1f : 0 < 1 + fR := by linarith
    have hkΔ : 0 ≤ (fR - gR - 1) * Δ := mul_nonneg hkR.le hΔ0
    have key2 : (1 + fR) * (μo.Hc Y Wo - m) ≤ fR * T + (fR - gR) * u := by linarith
    have e : fR / (1 + fR) * T + 0 * mu - -(fR - gR) / (1 + fR) * u + 0 * 0 =
        (fR * T + (fR - gR) * u) / (1 + fR) := by field_simp; ring
    rw [e, le_div_iff₀ h1f]; linarith
  ------------------------------------------------------------------ (14)
  have hc := combine (k := f - g - 1) (w := fR / (1 + fR)) hk (by positivity) h9 h2
  have hwk : 0 < fR / (1 + fR) + (f - g - 1) := by positivity
  have := mul_le_mul_of_nonneg_right hf' hmu
  have := mul_le_mul_of_nonneg_right hg' hu0
  nlinarith

end AK
