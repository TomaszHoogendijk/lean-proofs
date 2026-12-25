import ArithmeticKakeya.Second12

/-!
# Row 2 (separate direct and return rows, renew2) at stage `n+1`: `V₂⁺ = C(V₂; B(V₂))`, with (13) through old row 1
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

/-- (13): the information of the auxiliary readout with `N - A'/s`, through old row 1. -/
lemma row2_J {n : ℕ} {Ds E : ℝ} (hR1 : Row1 n Ds E) (hk1 : 0 < Ds - E - 1)
    {αo β ω : Type} [DecidableEq ω] (μo : FinDist αo) (Wo : αo → ω) (X Y : αo → ℝ)
    (ν : FinDist β) (Wν : β → ω) (Dν Xν N : β → ℝ) (j : ℕ) (m mν T : ℝ)
    (hgo : IsGraph μo Wo X Y) (hco : Cap μo Wo X Y (Q (n + 1) j) j m)
    {ψ : ℝ × ω → ℝ} (hψ : ∀ y ∈ ν.s, Xν y = ψ (Dν y, Wν y))
    (hcν : Cap ν Wν Xν Dν (Q (n + 1) j) j mν)
    (hlaw1 : SameLaw μo (fun x => (Wo x, X x)) ν (fun y => (Wν y, Xν y)))
    (hT : ∀ κ ∈ Qset (Q n (2 * j + 6) ^ 2), κ ≠ 0 →
      ν.Ic Dν (fun y => N y + (κ : ℝ) * Dν y) Wν ≤ T)
    (s : ℚ) (hs : s ∈ Qset (Q n (2 * j + 6))) (hs0 : s ≠ 0) :
    ν.Ic Xν (fun y => N y - Xν y / (s : ℝ)) Wν ≤
      (Ds * (T + mν) - E * ν.Hc Dν Wν - (μo.Hc Y Wo - m)) / (Ds - E - 1) := by
  classical
  obtain ⟨-, -, -, hPQ⟩ := row_heights n j
  set P := Q n (2 * j + 6) with hPdef
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs0
  set V : β → ℝ := fun y => N y - Xν y / (s : ℝ) with hV
  set Js := ν.Ic Dν V Wν with hJs
  have hXJ : ν.Ic Xν V Wν ≤ Js := ν.Ic_le_of_det_left (X := Xν) (X' := Dν) Wν ψ hψ
  -- entropy of `N - Xν/s` and of `N + κ Dν` beyond the information with `Dν`
  set h0 := ν.Hc N (fun y => (Wν y, Dν y)) with hh0
  have hVW : ν.Hc V Wν = Js + h0 := by
    have e := ν.Ic_eq V Dν Wν
    rw [ν.Ic_comm] at e
    have e2 : ν.Hc V (fun y => (Wν y, Dν y)) = h0 :=
      ν.Hc_congr_of_det (X := V) (Y := N) _ (fun p => p.1 - ψ (p.2.2, p.2.1) / s)
        (fun p => p.1 + ψ (p.2.2, p.2.1) / s) (fun y hy => by simp only [hV, hψ y hy])
        (fun y hy => by simp only [hV, hψ y hy]; ring)
    linarith
  have hNk : ∀ κ : ℚ, κ ∈ Qset (P ^ 2) → κ ≠ 0 →
      ν.Hc (fun y => N y + (κ : ℝ) * Dν y) Wν ≤ T + h0 := by
    intro κ hκ hκ0
    have e := ν.Ic_eq (fun y => N y + (κ : ℝ) * Dν y) Dν Wν
    rw [ν.Ic_comm] at e
    have e2 : ν.Hc (fun y => N y + (κ : ℝ) * Dν y) (fun y => (Wν y, Dν y)) = h0 :=
      ν.Hc_congr_of_det (Y := N) _ (fun p => p.1 + (κ : ℝ) * p.2.2)
        (fun p => p.1 - (κ : ℝ) * p.2.2) (fun _ _ => rfl) (fun _ _ => by ring)
    have := hT κ hκ hκ0
    linarith
  -- the auxiliary graph under `(W, V)`
  obtain ⟨Ja, hJa, hca⟩ := hcν
  have hcap : Cap ν (fun y => (Wν y, V y)) Xν Dν P (2 * j + 6) (mν + T - Js) := by
    refine ⟨insert 0 Ja, (Finset.card_insert_le _ _).trans (by omega), fun t ht htJ => ?_⟩
    rw [Finset.mem_insert, not_or] at htJ
    have ch := ν.Hc_chain V (Pt Xν Dν t) Wν
    have e1 : ν.Hc (fun y => (V y, Pt Xν Dν t y)) Wν =
        ν.Hc (fun y => (Pt Xν Dν t y, N y + ((t / s : ℚ) : ℝ) * Dν y)) Wν :=
      ν.Hc_congr_of_det (X := fun y => (V y, Pt Xν Dν t y))
        (Y := fun y => (Pt Xν Dν t y, N y + ((t / s : ℚ) : ℝ) * Dν y)) _
        (fun p => (p.1.2 - p.1.1 / s, p.1.1)) (fun p => (p.1.2, p.1.1 + p.1.2 / s))
        (fun y _ => by simp only [hV, Pt]; push_cast; field_simp; ring)
        (fun y _ => by simp only [hV, Pt]; push_cast; field_simp; ring)
    have hpair := ν.Hc_pair_le (Pt Xν Dν t) (fun y => N y + ((t / s : ℚ) : ℝ) * Dν y) Wν
    have hts : (t / s : ℚ) ∈ Qset (P ^ 2) := mem_Qset.2 ((ht_div t s).trans (by
      rw [pow_two]; exact Nat.mul_le_mul (mem_Qset.1 ht) (mem_Qset.1 hs)))
    have hts0 : (t / s : ℚ) ≠ 0 := div_ne_zero htJ.1 hs0
    have h1 := hNk _ hts hts0
    have h2 := hca t (Qset_mono hPQ ht) htJ.2
    linarith
  have hgV : IsGraph ν (fun y => (Wν y, V y)) Xν Dν :=
    ⟨fun p => ψ (p.1, p.2.1), fun y hy => hψ y hy⟩
  obtain ⟨μ3, W3, X3, Y3, hg3, hc3, hl3, hH3⟩ :=
    reglue μo Wo X Y ν Wν Xν V hlaw1 hgo hco
  have r := hR1 μ3 W3 X3 Y3 ν (fun y => (Wν y, V y)) Xν Dν (2 * j + 6) m (mν + T - Js) hg3
    ((hc3.mono_height hPQ).mono_exc (by omega)) hgV hcap hl3
  have hDV : ν.Hc Dν (fun y => (Wν y, V y)) = ν.Hc Dν Wν - Js := by
    have := ν.Ic_eq Dν V Wν; linarith
  rw [hH3, hDV] at r
  rw [le_div_iff₀ hk1]
  nlinarith

theorem row2_stepG {n : ℕ} {a d f g r fR gR rR Ds E f' g' r' : ℝ} (hO : Obs n a d)
    (hR1 : Row1 n Ds E) (hR2 : Row2 n f g r) (hR2R : Row2 n fR gR rR) (hk : 0 < f - g - 1)
    (hkR : 0 < fR - gR - 1) (hk1 : 0 < Ds - E - 1) (hf : 0 ≤ f) (hfR : 0 ≤ fR) (hDs : 0 ≤ Ds)
    (hf' : (Ds * (fR / (1 + fR)) / ((Ds - E - 1) + fR / (1 + fR)) * (f * a) + (f - g - 1) * 0) /
      (Ds * (fR / (1 + fR)) / ((Ds - E - 1) + fR / (1 + fR)) + (f - g - 1)) ≤ f')
    (hg' : g' ≤ (Ds * (fR / (1 + fR)) / ((Ds - E - 1) + fR / (1 + fR)) * (f * d + g) +
      (f - g - 1) * (((Ds - E - 1) * (-(fR - gR) / (1 + fR)) + fR / (1 + fR) * E) /
        ((Ds - E - 1) + fR / (1 + fR)))) /
      (Ds * (fR / (1 + fR)) / ((Ds - E - 1) + fR / (1 + fR)) + (f - g - 1)))
    (hr' : (Ds * (fR / (1 + fR)) / ((Ds - E - 1) + fR / (1 + fR)) * r +
      (f - g - 1) * (((Ds - E - 1) * (rR / (1 + fR)) + fR / (1 + fR) * Ds) /
        ((Ds - E - 1) + fR / (1 + fR)))) /
      (Ds * (fR / (1 + fR)) / ((Ds - E - 1) + fR / (1 + fR)) + (f - g - 1)) ≤ r') :
    Row2 (n + 1) f' g' r' := by
  classical
  intro αo αi ω _ μo Wo X Y μi Wi A A' D j m mu mu' hgo hco hgi hci hga hca hlaw
  obtain ⟨hK2, hQK, hPK, hPQ⟩ := row_heights n j
  set P := Q n (2 * j + 6) with hPdef
  set K := P ^ 2 with hKdef
  have hmu : 0 ≤ mu := hci.m_nonneg (by have := Q_ge (n + 1) j; omega)
  have hmu' : 0 ≤ mu' := hca.m_nonneg (by have := Q_ge (n + 1) j; omega)
  set u := μi.Hc D Wi with hudef
  have hu0 : 0 ≤ u := μi.Hc_nonneg D Wi
  obtain ⟨β, ν, π, N, c, hπ, hN, -, hobs⟩ :=
    hO K hK2 μi Wi A D j mu hgi (hci.mono_height hQK) false
  have memπ : ∀ y ∈ ν.s, π y ∈ μi.s := fun y hy => hπ.mem_id hy
  obtain ⟨φ, hφ⟩ := hgi
  obtain ⟨φ', hφ'⟩ := hga
  obtain ⟨φo, hφo⟩ := hgo
  set Tf : ℚ → ℝ := fun κ =>
    ν.Ic (D ∘ π) (fun y => N y + (κ : ℝ) * readX false A D (π y)) (Wi ∘ π) with hTf
  obtain ⟨κs, hκs, hκs0, hTmax⟩ := exists_max_T K (by omega) Tf
  set T := Tf κs with hTdef
  have hu : ν.Hc (D ∘ π) (Wi ∘ π) = u := Hc_of_sameLaw (hπ.comp (fun x => (D x, Wi x)))
  set Xi : β → ℝ := fun y => A' (π y) with hXi
  have hlaw1 : SameLaw μo (fun x => (Wo x, X x)) ν (fun y => (Wi (π y), Xi y)) :=
    hlaw.trans (hπ.comp (fun x => (Wi x, A' x))).symm
  have hcaν : Cap ν (Wi ∘ π) Xi (D ∘ π) (Q (n + 1) j) j mu' :=
    Cap.of_sameLaw (hπ.comp (fun x => (Wi x, A' x, D x))).symm hca
  ------------------------------------------------------------------ (9)
  have h9 : μo.Hc Y Wo - m ≤ -(f - g - 1) * T + (f * a) * mu - (f * d + g) * u + r * mu' := by
    set V : β → ℝ := fun y => N y + (κs : ℝ) * readX false A D (π y) with hV
    have hcapV := hobs κs hκs hκs0
    obtain ⟨μ1, W1, X1, Y1, hg1, hc1, hl1, hH1⟩ :=
      reglue μo Wo X Y ν (Wi ∘ π) Xi V hlaw1 ⟨φo, hφo⟩ hco
    have hgi1 : IsGraph ν (fun y => (Wi (π y), V y)) (newA false (A ∘ π) (D ∘ π) c)
        (newD false (A ∘ π) (D ∘ π) c) :=
      ⟨fun p => φ (p.1, p.2.1) + (c : ℝ) * p.1, fun y hy => by
        simp only [newA, newD, Bool.false_eq_true, ite_false, Function.comp, hφ _ (memπ y hy)]⟩
    have hga1 : IsGraph ν (fun y => (Wi (π y), V y)) Xi (newD false (A ∘ π) (D ∘ π) c) :=
      ⟨fun p => φ' (p.1, p.2.1), fun y hy => by
        simp only [newD, Bool.false_eq_true, ite_false, Function.comp, hXi, hφ' _ (memπ y hy)]⟩
    have hca1 : Cap ν (fun y => (Wi (π y), V y)) Xi (newD false (A ∘ π) (D ∘ π) c)
        P (2 * j + 6) mu' := by
      have e : newD false (A ∘ π) (D ∘ π) c = D ∘ π := by funext y; simp [newD]
      rw [e]
      exact ((Cap.anti (W' := fun y => (Wi (π y), V y)) Prod.fst (fun _ _ => rfl)
        hcaν).mono_height hPQ).mono_exc (by omega)
    have hl1' : SameLaw μ1 (fun x => (W1 x, X1 x)) ν (fun y => ((Wi (π y), V y), Xi y)) := hl1
    have r9 := hR2 μ1 W1 X1 Y1 ν (fun y => (Wi (π y), V y)) (newA false (A ∘ π) (D ∘ π) c)
      Xi (newD false (A ∘ π) (D ∘ π) c) (2 * j + 6) m
      (a * mu - d * u - T) mu' hg1
      ((hc1.mono_height hPQ).mono_exc (by omega)) hgi1
      ((hcapV.mono_height hPK).mono_exc (by omega)) hga1 hca1 hl1'
    have hI : ν.Ic Xi V (Wi ∘ π) ≤ T :=
      ν.Ic_le_of_det_left (X := Xi) (X' := D ∘ π) (Wi ∘ π) φ'
        (fun y hy => hφ' _ (memπ y hy))
    have hD' : ν.Hc (newD false (A ∘ π) (D ∘ π) c) (fun y => (Wi (π y), V y)) = u - T := by
      have := ν.Ic_eq (D ∘ π) V (Wi ∘ π)
      have e : newD false (A ∘ π) (D ∘ π) c = D ∘ π := by
        funext y; simp [newD]
      rw [e, ← hu]
      simp only [hTdef, hTf, Function.comp_apply] at this ⊢
      linarith
    rw [hH1, hD'] at r9
    nlinarith
  ------------------------------------------------------------------ second bound with (13)
  set H0 := μo.Hc Y Wo - m with hH0
  set Jb := (Ds * (T + mu') - E * u - H0) / (Ds - E - 1) with hJb
  have hNν : SameLaw ν (fun y => (Wi (π y), N y)) ν (fun y => (Wi (π y), D (π y))) :=
    hN.trans (hπ.comp (fun x => (Wi x, D x))).symm
  have hs2 := second12 hR2R hkR hfR μo Wo X Y ν (Wi ∘ π) (D ∘ π) Xi N j m mu' Jb ⟨φo, hφo⟩ hco
    (ψ := φ') (fun y hy => hφ' _ (memπ y hy)) hcaν hNν hlaw1
    (fun s hs hs0 => by
      have := row2_J hR1 hk1 μo Wo X Y ν (Wi ∘ π) (D ∘ π) Xi N j m mu' T ⟨φo, hφo⟩ hco
        (ψ := φ') (fun y hy => hφ' _ (memπ y hy)) hcaν hlaw1
        (fun κ hκ hκ0 => le_of_eq_of_le (ν.Ic_congr (X' := D ∘ π)
          (Y' := fun y => N y + (κ : ℝ) * readX false A D (π y)) (W' := Wi ∘ π)
          (fun _ _ => rfl) (fun y _ => by simp [readX]) (fun _ _ => rfl)) (hTmax κ hκ hκ0))
        s hs hs0
      rw [hu] at this; exact this)
  rw [hu] at hs2
  -- solve for H0
  have h1f : 0 < 1 + fR := by linarith
  set j0 := fR / (1 + fR) with hj0
  have hj00 : 0 ≤ j0 := by positivity
  set k1 := Ds - E - 1 with hk1def
  have hden : 0 < k1 + j0 := by linarith
  have hs2' : (1 + fR) * H0 * k1 ≤ fR * (Ds * (T + mu') - E * u - H0) + (fR - gR) * u * k1 +
      rR * mu' * k1 := by
    have hJ : fR * Jb * k1 = fR * (Ds * (T + mu') - E * u - H0) := by
      rw [hJb]; field_simp
    have := mul_le_mul_of_nonneg_right hs2 hk1.le
    nlinarith
  have h2 : H0 ≤ Ds * j0 / (k1 + j0) * T + 0 * mu -
      ((k1 * (-(fR - gR) / (1 + fR)) + j0 * E) / (k1 + j0)) * u +
      ((k1 * (rR / (1 + fR)) + j0 * Ds) / (k1 + j0)) * mu' := by
    have e : Ds * j0 / (k1 + j0) * T + 0 * mu -
        ((k1 * (-(fR - gR) / (1 + fR)) + j0 * E) / (k1 + j0)) * u +
        ((k1 * (rR / (1 + fR)) + j0 * Ds) / (k1 + j0)) * mu' =
        (fR * Ds * T - (fR * E - k1 * (fR - gR)) * u + (k1 * rR + fR * Ds) * mu') /
          (k1 * (1 + fR) + fR) := by
      rw [hj0]; field_simp; ring
    have hd2 : 0 < k1 * (1 + fR) + fR := by nlinarith
    rw [e, le_div_iff₀ hd2]; nlinarith
  have hcb := combine (k := f - g - 1) (w := Ds * j0 / (k1 + j0)) hk (by positivity) h9 h2
  have := mul_le_mul_of_nonneg_right hf' hmu
  have := mul_le_mul_of_nonneg_right hg' hu0
  have := mul_le_mul_of_nonneg_right hr' hmu'
  nlinarith

end AK
