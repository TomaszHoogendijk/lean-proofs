import ArithmeticKakeya.ShiftFG
import ArithmeticKakeya.RowCommon

/-!
# The outer comparison (Part I §7, (H))

Abstract setting: a condition `V₀`, an outer graph `(X, Y)` (`X` a function of `Y, V₀`), and
`Q_r = N + C + rX` as in `ShiftFG`.  The outer sample gives `U = Y + η Q*`; the scalar estimate
under `U` picks `s`, and `r = -1/(η s)` satisfies (H).
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

theorem outer_H {γ ω : Type} [DecidableEq ω] (Γ : FinDist γ) (V0 : γ → ω) (X Y N C : γ → ℝ)
    {φo : ℝ × ω → ℝ} (hφo : ∀ x ∈ Γ.s, X x = φo (Y x, V0 x)) {y0 u q m0 : ℝ}
    (hy0 : Γ.Hc Y V0 = y0) (hQY : Γ.Hc (Qr X N C 0) (fun x => (V0 x, Y x)) = u - q)
    (hQ : ∀ r : ℝ, Γ.Hc (Qr X N C r) V0 = u - q + Tr Γ V0 X N C r)
    {n jO PO HsO : ℕ} {Jo Jr : Finset ℚ} (hPO : PO = Q n jO)
    (hcard : 1 + Jo.card + Jr.card ≤ jO)
    (houter : ∀ s ∈ Qset PO, s ∉ Jo → Γ.Hc (fun x => X x + (s : ℝ) * Y x) V0 ≤ m0)
    {a d an bn cn : ℝ} (hO : Out n a d) (hSn : SampleRule an bn cn HsO)
    (hd0 : 0 ≤ d) (had : 0 ≤ a - 1 - d) :
    ∃ r : ℚ, r ≠ 0 ∧ r ∉ Jr ∧ ht r ≤ HsO * PO ∧
      d * (y0 + u - q) - (a - 1) * (m0 + u - q) +
          (a - 1 - d) * (y0 - Tr Γ V0 X N C 0 +
            (an * Tr Γ V0 X N C 0 - bn * y0 + cn * (u - q + Tr Γ V0 X N C 0))) ≤
        (a - 1) * Tr Γ V0 X N C ((r : ℚ) : ℝ) := by
  classical
  set Qs := Qr X N C 0 with hQsd
  set T0 := Tr Γ V0 X N C 0 with hT0
  have hQs := hQ 0
  rw [← hQsd, ← hT0] at hQs
  -- I(Q*; Y) = T*
  have iQY : Γ.Ic Qs Y V0 = T0 := by
    have := Γ.Ic_eq Qs Y V0; linarith
  obtain ⟨η, hη0, hηh, hηS⟩ := hSn Γ V0 Qs Y
  rw [iQY, hy0, hQs] at hηS
  have hη' : (η : ℝ) ≠ 0 := by exact_mod_cast hη0
  set U : γ → ℝ := fun x => Y x + (η : ℝ) * Qs x with hU
  set e := Γ.Ic Qs U V0 with he
  -- H(U) = y0 - T* + e
  have hHU : Γ.Hc U V0 = y0 - T0 + e := by
    have u1 := Γ.Ic_eq U Qs V0
    have u2 : Γ.Hc U (fun x => (V0 x, Qs x)) = Γ.Hc Y (fun x => (V0 x, Qs x)) :=
      Γ.Hc_congr_of_det _ (fun p => p.1 + (η : ℝ) * p.2.2) (fun p => p.1 - (η : ℝ) * p.2.2)
        (fun _ _ => rfl) (fun _ _ => by simp [hU])
    have u3 := Γ.Ic_eq Y Qs V0
    have u4 := Γ.Ic_comm Y Qs V0
    have u5 := Γ.Ic_comm U Qs V0
    linarith
  -- H(Y | U) = y0 + u - q - H(U)
  have hYU : Γ.Hc Y (fun x => (V0 x, U x)) = y0 + u - q - Γ.Hc U V0 := by
    have c1 := Γ.Hc_chain U Y V0
    have c2 : Γ.Hc (fun x => (U x, Y x)) V0 = Γ.Hc (fun x => (Y x, Qs x)) V0 :=
      Γ.Hc_congr_of_det _ (fun p => (p.1.1 + (η : ℝ) * p.1.2, p.1.1))
        (fun p => (p.1.2, (p.1.1 - p.1.2) / (η : ℝ)))
        (fun _ _ => rfl) (fun _ _ => by simp only [hU, Prod.mk.injEq, true_and]; field_simp; ring)
    have c3 := Γ.Hc_chain Y Qs V0
    linarith
  -- the scalar estimate under U
  set Js : Finset ℚ := insert 0 (Jo ∪ Jr.image (fun r => -1 / (η * r))) with hJs
  have hJsc : Js.card ≤ jO := by
    refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_union_le Jo (Jr.image (fun r => -1 / (η * r)))
    have := Finset.card_image_le (s := Jr) (f := fun r => -1 / (η * r))
    omega
  have hPj : jO + 4 ≤ PO := by rw [hPO]; exact Q_ge n jO
  obtain ⟨T, hT, hTJ, hk⟩ := exists_admissible Js PO 1 (by omega)
  have hne : (Qset PO \ Js).Nonempty := by
    obtain ⟨t, htT⟩ := Finset.card_pos.1 (show 0 < T.card by omega)
    exact ⟨t, Finset.mem_sdiff.2 ⟨hT htT, Finset.disjoint_left.1 hTJ htT⟩⟩
  set Fs : ℚ → ℝ := fun s => Γ.Hc (fun x => X x + (s : ℝ) * Y x) (fun x => (V0 x, U x))
  obtain ⟨s, hs, hmax⟩ := (Qset PO \ Js).exists_max_image Fs hne
  obtain ⟨hsP, hsJ⟩ := Finset.mem_sdiff.1 hs
  have hcapU : Cap Γ (fun x => (V0 x, U x)) X Y (Q n jO) jO (Fs s) :=
    ⟨Js, hJsc, fun t ht htJ => by
      rw [← hPO] at ht
      exact hmax t (Finset.mem_sdiff.2 ⟨ht, htJ⟩)⟩
  have hgU : IsGraph Γ (fun x => (V0 x, U x)) X Y :=
    ⟨fun p => φo (p.1, p.2.1), fun x hx => hφo x hx⟩
  have hOut := hO Γ (fun x => (V0 x, U x)) X Y jO (Fs s) hgU hcapU
  rw [hYU] at hOut
  simp only [hJs, Finset.mem_insert, Finset.mem_union, Finset.mem_image, not_or, not_exists,
    not_and] at hsJ
  obtain ⟨hs0, hsJo, hsJr⟩ := hsJ
  set r : ℚ := -1 / (η * s) with hr
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs0
  have hr0 : r ≠ 0 := by rw [hr]; exact div_ne_zero (by norm_num) (mul_ne_zero hη0 hs0)
  have hrJ : r ∉ Jr := fun h => hsJr r h (by rw [hr]; field_simp)
  have hrh : ht r ≤ HsO * PO := by
    rw [hr, neg_div, ht_neg, one_div]
    exact (ht_inv _).trans ((ht_mul η s).trans (Nat.mul_le_mul hηh (mem_Qset.1 hsP)))
  refine ⟨r, hr0, hrJ, hrh, ?_⟩
  -- H(B_s | U) ≤ m0 + H(Q_r) - H(U)
  have hB : Fs s ≤ m0 + (u - q + Tr Γ V0 X N C ((r : ℚ) : ℝ)) - Γ.Hc U V0 := by
    have c1 := Γ.Hc_chain U (fun x => X x + (s : ℝ) * Y x) V0
    have c2 : Γ.Hc (fun x => (U x, X x + (s : ℝ) * Y x)) V0 =
        Γ.Hc (fun x => (X x + (s : ℝ) * Y x, Qr X N C ((r : ℚ) : ℝ) x)) V0 := by
      refine Γ.Hc_congr_of_det _ (fun p => (p.1.1 / (s : ℝ) + (η : ℝ) * p.1.2, p.1.1))
        (fun p => (p.1.2, (p.1.1 - p.1.2 / (s : ℝ)) / (η : ℝ))) (fun x _ => ?_) (fun x _ => ?_)
      · simp only [hU, hQsd, Qr, hr, Prod.mk.injEq, and_true]; push_cast; field_simp; ring
      · simp only [hU, hQsd, Qr, hr, Prod.mk.injEq, true_and]; push_cast; field_simp; ring
    have c3 := Γ.Hc_pair_le (fun x => X x + (s : ℝ) * Y x) (Qr X N C ((r : ℚ) : ℝ)) V0
    have c4 := houter s hsP hsJo
    have c5 := hQ ((r : ℚ) : ℝ)
    simp only [Fs]
    linarith
  rw [hHU] at hOut hB
  have he0 : an * T0 - bn * y0 + cn * (u - q + T0) ≤ e := hηS
  have ha1 : 0 ≤ a - 1 := by linarith
  have m1 := mul_le_mul_of_nonneg_left hB ha1
  have m2 := mul_le_mul_of_nonneg_left he0 had
  nlinarith

end AK
