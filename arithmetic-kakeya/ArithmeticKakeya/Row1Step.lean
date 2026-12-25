import ArithmeticKakeya.Second12

/-!
# Row 1 at stage `n+1`: `V₁⁺ = C(V₁; A₁(V₂))`
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

theorem row1_step {n : ℕ} {a d f g f2 g2 r2 f' g' : ℝ} (hO : Obs n a d) (hR1 : Row1 n f g)
    (hR2 : Row2 n f2 g2 r2) (hk : 0 < f - g - 1) (hk2 : 0 < f2 - g2 - 1) (hf2 : 0 ≤ f2)
    (hf' : (f2 / (1 + f2) * (f * a) + (f - g - 1) * (r2 / (1 + f2))) /
      (f2 / (1 + f2) + (f - g - 1)) ≤ f')
    (hg' : g' ≤ (f2 / (1 + f2) * (f * d + g) + (f - g - 1) * (-(f2 - g2) / (1 + f2))) /
      (f2 / (1 + f2) + (f - g - 1))) :
    Row1 (n + 1) f' g' := by
  classical
  intro αo αi ω _ μo Wo X Y μi Wi A D j m mu hgo hco hgi hci hlaw
  obtain ⟨hK2, hQK, hPK, hPQ⟩ := row_heights n j
  set P := Q n (2 * j + 6) with hPdef
  set K := P ^ 2 with hKdef
  have hmu : 0 ≤ mu := hci.m_nonneg (by have := Q_ge (n + 1) j; omega)
  set u := μi.Hc D Wi with hudef
  have hu0 : 0 ≤ u := μi.Hc_nonneg D Wi
  obtain ⟨β, ν, π, N, c, hπ, hN, hc, hobs⟩ :=
    hO K hK2 μi Wi A D j mu hgi (hci.mono_height hQK) true
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc rfl
  have memπ : ∀ y ∈ ν.s, π y ∈ μi.s := fun y hy => hπ.mem_id hy
  obtain ⟨φ, hφ⟩ := hgi
  obtain ⟨φo, hφo⟩ := hgo
  set Tf : ℚ → ℝ := fun κ =>
    ν.Ic (D ∘ π) (fun y => N y + (κ : ℝ) * readX true A D (π y)) (Wi ∘ π) with hTf
  obtain ⟨κs, hκs, hκs0, hTmax⟩ := exists_max_T K (by omega) Tf
  set T := Tf κs with hTdef
  have hu : ν.Hc (D ∘ π) (Wi ∘ π) = u := Hc_of_sameLaw (hπ.comp (fun x => (D x, Wi x)))
  set Xi : β → ℝ := fun y => A (π y) with hXi
  have hlaw1 : SameLaw μo (fun x => (Wo x, X x)) ν (fun y => (Wi (π y), Xi y)) :=
    hlaw.trans (hπ.comp (fun x => (Wi x, A x))).symm
  ------------------------------------------------------------------ (9)
  have h9 : μo.Hc Y Wo - m ≤ -(f - g - 1) * T + (f * a) * mu - (f * d + g) * u + 0 * 0 := by
    set V : β → ℝ := fun y => N y + (κs : ℝ) * readX true A D (π y) with hV
    have hcapV := hobs κs hκs hκs0
    obtain ⟨μ1, W1, X1, Y1, hg1, hc1, hl1, hH1⟩ :=
      reglue μo Wo X Y ν (Wi ∘ π) Xi V hlaw1 ⟨φo, hφo⟩ hco
    have hgi1 : IsGraph ν (fun y => (Wi (π y), V y)) (newA true (A ∘ π) (D ∘ π) c)
        (newD true (A ∘ π) (D ∘ π) c) :=
      ⟨fun p => φ (p.1 / c, p.2.1), fun y hy => by
        simp only [newA, newD, ite_true, Function.comp, hφ _ (memπ y hy)]
        congr 1; field_simp⟩
    have hl1' : SameLaw μ1 (fun x => (W1 x, X1 x)) ν
        (fun y => ((Wi (π y), V y), newA true (A ∘ π) (D ∘ π) c y)) :=
      hl1.congr_right (fun y _ => by simp [newA, hXi])
    have r := hR1 μ1 W1 X1 Y1 ν (fun y => (Wi (π y), V y)) _ _ (2 * j + 6) m
      (a * mu - d * u - T) hg1
      ((hc1.mono_height hPQ).mono_exc (by omega)) hgi1
      ((hcapV.mono_height hPK).mono_exc (by omega)) hl1'
    have hI : ν.Ic Xi V (Wi ∘ π) ≤ T :=
      ν.Ic_le_of_det_left (X := Xi) (X' := D ∘ π) (Wi ∘ π) φ
        (fun y hy => hφ _ (memπ y hy))
    have hD' : ν.Hc (newD true (A ∘ π) (D ∘ π) c) (fun y => (Wi (π y), V y)) = u - T := by
      have := ν.Ic_eq (D ∘ π) V (Wi ∘ π)
      rw [ν.Hc_congr_of_det (X := newD true (A ∘ π) (D ∘ π) c) (Y := D ∘ π) _
        (fun p => (c : ℝ) * p.1) (fun p => p.1 / c) (fun y _ => by simp [newD])
        (fun y _ => by simp only [newD, ite_true, Function.comp]; field_simp)]
      rw [← hu]
      simp only [hTdef, hTf, Function.comp_apply] at this ⊢
      linarith
    rw [hH1, hD'] at r
    nlinarith
  ------------------------------------------------------------------ second bound
  have hs2 := second12 hR2 hk2 hf2 μo Wo X Y ν (Wi ∘ π) (D ∘ π) Xi N j m mu T ⟨φo, hφo⟩ hco
    (ψ := φ) (fun y hy => hφ _ (memπ y hy))
    (Cap.of_sameLaw (hπ.comp (fun x => (Wi x, A x, D x))).symm hci)
    (hN.trans (hπ.comp (fun x => (Wi x, D x))).symm) hlaw1
    (fun s hs hs0 => by
      have hκ : (-1 / s : ℚ) ∈ Qset K := mem_Qset.2 ((ht_neg_inv s).trans
        ((mem_Qset.1 hs).trans hPK))
      have hκ0 : (-1 / s : ℚ) ≠ 0 := div_ne_zero (by norm_num) hs0
      refine le_trans ?_ (hTmax _ hκ hκ0)
      refine le_of_eq_of_le (ν.Ic_congr (X' := Xi)
        (Y' := fun y => N y + ((-1 / s : ℚ) : ℝ) * readX true A D (π y)) (W' := Wi ∘ π)
        (fun _ _ => rfl) (fun y _ => by simp only [readX, ite_true, hXi]; push_cast; ring)
        (fun _ _ => rfl)) ?_
      exact ν.Ic_le_of_det_left (X := Xi) (X' := D ∘ π) (Wi ∘ π) φ
        (fun y hy => hφ _ (memπ y hy)))
  rw [hu] at hs2
  have h1f : 0 < 1 + f2 := by linarith
  have h2 : μo.Hc Y Wo - m ≤ f2 / (1 + f2) * T + r2 / (1 + f2) * mu -
      (-(f2 - g2) / (1 + f2)) * u + 0 * 0 := by
    have e : f2 / (1 + f2) * T + r2 / (1 + f2) * mu - -(f2 - g2) / (1 + f2) * u + 0 * 0 =
        (f2 * T + (f2 - g2) * u + r2 * mu) / (1 + f2) := by field_simp; ring
    rw [e, le_div_iff₀ h1f]; linarith
  have hcb := combine (k := f - g - 1) (w := f2 / (1 + f2)) hk (by positivity) h9 h2
  have := mul_le_mul_of_nonneg_right hf' hmu
  have := mul_le_mul_of_nonneg_right hg' hu0
  nlinarith

end AK
