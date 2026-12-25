import ArithmeticKakeya.CornerChoice

/-!
# The observation step (Masumoto, MANUSCRIPT.md §3, the simultaneous coupling): claim (2) at `n+1`

Sample 0 is drawn sharing `P_c` with sample 1 of the corner; the noise is `N = D_3`.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

section four
variable {α ω : Type*} [DecidableEq ω] (μ : FinDist α) (W : α → ω) (A D : α → ℝ)

abbrev four (w b c : ℚ) : FinDist (((α × α) × α) × α) :=
  glue (three μ W A D w b) μ (fun ζ => (W ζ.1.1, Pt A D c ζ.1.1)) (fun x => (W x, Pt A D c x))
    (fun e => law_s1 μ W A D (fun x => (W x, Pt A D c x)) e)

variable {μ W A D}

lemma four_mem {w b c : ℚ} {ξ : ((α × α) × α) × α} (hξ : ξ ∈ (four μ W A D w b c).s) :
    ξ.1 ∈ (three μ W A D w b).s ∧ ξ.2 ∈ μ.s ∧ W ξ.1.1.1 = W ξ.2 ∧
      Pt A D c ξ.1.1.1 = Pt A D c ξ.2 := by
  have h1 := glue_mem hξ
  have h2 := glue_key hξ
  simp only [Prod.mk.injEq] at h2
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- `I(D_0 ; D_3 | W) = I(P_{c1} ; D_3 | W)`. -/
theorem four_ell {φ : ℝ × ω → ℝ} (hφ : ∀ x ∈ μ.s, A x = φ (D x, W x)) (w b c : ℚ) :
    (four μ W A D w b c).Ic (fun ξ => D ξ.2) (fun ξ => D ξ.1.2) (fun ξ => W ξ.2) =
      (three μ W A D w b).Ic (fun ζ => Pt A D c ζ.1.1) (fun ζ => D ζ.2) (fun ζ => W ζ.1.2) := by
  set ν := four μ W A D w b c
  set ν3 := three μ W A D w b
  have mem := fun ξ (hξ : ξ ∈ ν.s) => four_mem hξ
  have ci := glue_ci (μ := ν3) (ν := μ) (f := fun ζ => (W ζ.1.1, Pt A D c ζ.1.1))
    (g := fun x => (W x, Pt A D c x))
    (hfg := fun e => law_s1 μ W A D (fun x => (W x, Pt A D c x)) e) (fun ζ => D ζ.2) D
  have pc : ∀ x ∈ μ.s, Pt A D c x = φ (D x, W x) + (c : ℝ) * D x := fun x hx => pt_eq hφ hx c
  have e1 : ν.H (fun ξ => (D ξ.1.2, D ξ.2, (W ξ.1.1.1, Pt A D c ξ.1.1.1))) =
      ν.H (fun ξ => ((D ξ.2, D ξ.1.2), W ξ.2)) :=
    ν.H_eq_of_det (X := fun ξ => (D ξ.1.2, D ξ.2, (W ξ.1.1.1, Pt A D c ξ.1.1.1)))
      (Y := fun ξ => ((D ξ.2, D ξ.1.2), W ξ.2)) (fun p => ((p.2.1, p.1), p.2.2.1))
      (fun p => (p.1.2, p.1.1, (p.2, φ (p.1.1, p.2) + (c : ℝ) * p.1.1)))
      (fun ξ hξ => by simp only [(mem ξ hξ).2.2.1])
      (fun ξ hξ => by
        obtain ⟨h1, h2, h3, h4⟩ := mem ξ hξ
        simp only [h3, h4, pc _ h2])
  have e2 : ν.H (fun ξ => (D ξ.2, (W ξ.1.1.1, Pt A D c ξ.1.1.1))) = ν.H (fun ξ => (D ξ.2, W ξ.2)) :=
    ν.H_eq_of_det (X := fun ξ => (D ξ.2, (W ξ.1.1.1, Pt A D c ξ.1.1.1)))
      (Y := fun ξ => (D ξ.2, W ξ.2)) (fun p => (p.1, p.2.1))
      (fun p => (p.1, (p.2, φ (p.1, p.2) + (c : ℝ) * p.1)))
      (fun ξ hξ => by simp only [(mem ξ hξ).2.2.1])
      (fun ξ hξ => by
        obtain ⟨h1, h2, h3, h4⟩ := mem ξ hξ
        simp only [h3, h4, pc _ h2])
  have e3 : ν.H (fun ξ => (D ξ.1.2, (W ξ.1.1.1, Pt A D c ξ.1.1.1))) =
      ν3.H (fun ζ => ((D ζ.2, Pt A D c ζ.1.1), W ζ.1.2)) := by
    rw [(sameLaw_glue_fst (hfg := fun e => law_s1 μ W A D (fun x => (W x, Pt A D c x)) e)
      (fun ζ => (D ζ.2, (W ζ.1.1, Pt A D c ζ.1.1)))).H_eq]
    exact ν3.H_eq_of_det (X := fun ζ => (D ζ.2, (W ζ.1.1, Pt A D c ζ.1.1)))
      (Y := fun ζ => ((D ζ.2, Pt A D c ζ.1.1), W ζ.1.2)) (fun p => ((p.1, p.2.2), p.2.1))
      (fun p => (p.1.1, (p.2, p.1.2))) (fun ζ hζ => by simp only [(three_mem hζ).2.2.2.1])
      (fun ζ hζ => by simp only [(three_mem hζ).2.2.2.1])
  have e4 : ν.H (fun ξ => (W ξ.1.1.1, Pt A D c ξ.1.1.1)) =
      ν3.H (fun ζ => (Pt A D c ζ.1.1, W ζ.1.2)) := by
    rw [(sameLaw_glue_fst (hfg := fun e => law_s1 μ W A D (fun x => (W x, Pt A D c x)) e)
      (fun ζ => (W ζ.1.1, Pt A D c ζ.1.1))).H_eq]
    exact ν3.H_eq_of_det (X := fun ζ => (W ζ.1.1, Pt A D c ζ.1.1))
      (Y := fun ζ => (Pt A D c ζ.1.1, W ζ.1.2)) (fun p => (p.2, p.1)) (fun p => (p.2, p.1))
      (fun ζ hζ => by simp only [(three_mem hζ).2.2.2.1])
      (fun ζ hζ => by simp only [(three_mem hζ).2.2.2.1])
  have e5 : ν.H (fun ξ => (D ξ.1.2, W ξ.2)) = ν3.H (fun ζ => (D ζ.2, W ζ.1.2)) := by
    rw [← (sameLaw_glue_fst (hfg := fun e => law_s1 μ W A D (fun x => (W x, Pt A D c x)) e)
      (fun ζ => (D ζ.2, W ζ.1.2))).H_eq]
    exact ν.H_congr (fun ξ hξ => by
      obtain ⟨h1, h2, h3, h4⟩ := mem ξ hξ
      simp only [← h3, (three_mem h1).2.2.2.1])
  have e6 : ν.H (fun ξ => W ξ.2) = ν3.H (fun ζ => W ζ.1.2) := by
    rw [(sameLaw_glue_snd (hfg := fun e => law_s1 μ W A D (fun x => (W x, Pt A D c x)) e) W).H_eq]
    exact (law_s2 μ W A D W).H_eq.symm
  unfold FinDist.Ic FinDist.Hc
  try simp only at ci
  have e7 : ν.H (fun ξ => (D ξ.2, D ξ.1.2)) = ν.H (fun ξ => (D ξ.1.2, D ξ.2)) := ν.H_swap _ _
  have e8 : ν3.H (fun ζ => ((Pt A D c ζ.1.1, D ζ.2), W ζ.1.2)) =
      ν3.H (fun ζ => ((D ζ.2, Pt A D c ζ.1.1), W ζ.1.2)) :=
    ν3.H_eq_of_det (X := fun ζ => ((Pt A D c ζ.1.1, D ζ.2), W ζ.1.2))
      (Y := fun ζ => ((D ζ.2, Pt A D c ζ.1.1), W ζ.1.2)) (fun p => (p.1.swap, p.2))
      (fun p => (p.1.swap, p.2)) (fun _ _ => rfl) (fun _ _ => rfl)
  linarith

end four

theorem obs_step {n : ℕ} {B C Ds E a d : ℝ} (h0 : Row0 n B C) (h1 : Row1 n Ds E)
    (hk0 : 0 < B - C - 1) (hk1 : 0 < Ds - E - 1) (hC : 0 ≤ C) (hE : 0 ≤ E) (hD : 0 ≤ Ds)
    (hB : 0 ≤ B) (hBD : (Ds - E - 1 + 1) * (B - C - 1) ≤ B * Ds)
    (hd : d * ((Ds - E - 1) * (B - C - 1)) ≤
      (Ds - E - 1) * (B - C - 1) + (Ds * (3 + 2 * C) + (3 * E + 2) * (B - C - 1)))
    (ha : (1 + Ds + 2 * E) * (B - C - 1) + Ds * (3 + 2 * B + C) ≤
      (a - 1) * ((Ds - E - 1) * (B - C - 1))) :
    Obs (n + 1) a d := by
  classical
  intro K hK α ω _ _ μ W A D j m hg hcap xA
  obtain ⟨φ, hφ⟩ := hg
  set P := Q n (2 * j + 6) with hPdef
  have hQ : Q (n + 1) j = 36 * P ^ 7 := rfl
  have hP : 2 * j + 6 + 4 ≤ P := Q_ge n (2 * j + 6)
  have hP1 : 1 ≤ P := by omega
  have hK1 : 1 ≤ K := by omega
  have hK3 : 1 ≤ K ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hK2 : 1 ≤ K ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hm : 0 ≤ m := hcap.m_nonneg (by
    have := Q_ge (n + 1) j
    calc j < Q (n + 1) j := by omega
      _ ≤ Q (n + 1) j * K ^ 3 := Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨J, hJ, hcJ⟩ := hcap
  set Hmax := 36 * P ^ 7 * K ^ 3 with hHmax
  set C0 := 12 * P ^ 4 * K ^ 2 with hC0
  set J0 := insert (0 : ℚ) J with hJ0def
  have hJ0 : J0.card ≤ j + 1 := (Finset.card_insert_le _ _).trans (by omega)
  have hadm : ∀ t : ℚ, ht t ≤ Hmax → t ∉ J0 → μ.Hc (Pt A D t) W ≤ m := by
    intro t ht htJ
    rw [hJ0def, Finset.mem_insert, not_or] at htJ
    exact hcJ t (mem_Qset.2 (by rw [hQ]; exact ht)) htJ.2
  have p47 : P ^ 4 ≤ P ^ 7 := Nat.pow_le_pow_right hP1 (by norm_num)
  have p67 : P ^ 6 ≤ P ^ 7 := Nat.pow_le_pow_right hP1 (by norm_num)
  have p27 : P ^ 2 ≤ P ^ 7 := Nat.pow_le_pow_right hP1 (by norm_num)
  have p14 : P ≤ P ^ 4 := Nat.le_self_pow (by norm_num) P
  have k23 : K ^ 2 ≤ K ^ 3 := Nat.pow_le_pow_right hK1 (by norm_num)
  have hH1 : 2 * P * P ≤ Hmax := by
    have : P * P = P ^ 2 := by ring
    rw [hHmax]; nlinarith
  have hH2 : 3 * P ^ 3 * (2 * (2 * K ^ 2) * P) ≤ C0 := by rw [hC0]; ring_nf; omega
  have hH3 : 3 * C0 * P ^ 2 ≤ Hmax := by
    rw [hC0, hHmax]
    have : 3 * (12 * P ^ 4 * K ^ 2) * P ^ 2 = 36 * P ^ 6 * K ^ 2 := by ring
    rw [this]
    have := Nat.mul_le_mul p67 k23
    nlinarith
  have hPC : P ≤ C0 := by rw [hC0]; nlinarith
  have hCH : 2 * C0 * K ≤ Hmax := by
    rw [hC0, hHmax]
    have : 2 * (12 * P ^ 4 * K ^ 2) * K = 24 * P ^ 4 * K ^ 3 := by ring
    rw [this]
    have := Nat.mul_le_mul_right (K ^ 3) p47
    nlinarith
  have hH4 : P ≤ Hmax := hPC.trans (by rw [hC0, hHmax]; nlinarith)
  obtain ⟨w, c, b, ρ, hw, hb, hc, hwJ, hbJ, hcJ, hwb, hwc, hmin, hℓρ⟩ :=
    exists_corner hφ (P := P) (C0 := C0) (J0 := J0) (by omega) hPC
      (fun t ht htJ => hadm t (ht.trans (by nlinarith)) htJ)
  have hc0 : c ≠ 0 := fun h => hcJ (by rw [h, hJ0def]; exact Finset.mem_insert_self _ _)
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
  obtain ⟨SA, -⟩ := corner_y (Lh := 2 * K ^ 2) hφ hJ0 hH1 hH2 hH3 hH4 hadm hw hb hc hwJ hbJ hcJ
    hwb hwc hmin h0 h1 hk0 hC hE l hl0 hlh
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
  set zbar := ((3 + 2 * B + C) * m - (3 + 2 * C) * h - B * ρ) / (B - C - 1) with hzbar
  have S1 : (Ds - E - 1) * (y + ℓ) ≤ (1 + Ds + 2 * E) * m + Ds * zbar - (3 * E + 2) * h +
      (Ds - E - 1 + 1) * ℓ := by linarith
  have S2 := mul_le_mul_of_nonneg_left S1 hk0.le
  have S3 : (B - C - 1) * (Ds * zbar) = Ds * ((3 + 2 * B + C) * m - (3 + 2 * C) * h - B * ρ) := by
    rw [hzbar]; field_simp
  have S4 : (Ds - E - 1 + 1) * (B - C - 1) * ℓ ≤ B * Ds * ρ := by
    have h1 : (Ds - E - 1 + 1) * (B - C - 1) * ℓ ≤ (Ds - E - 1 + 1) * (B - C - 1) * ρ :=
      mul_le_mul_of_nonneg_left hℓρ (mul_nonneg (by linarith) hk0.le)
    have h2 : (Ds - E - 1 + 1) * (B - C - 1) * ρ ≤ B * Ds * ρ :=
      mul_le_mul_of_nonneg_right hBD hρ0
    linarith
  have hK : 0 < (Ds - E - 1) * (B - C - 1) := mul_pos hk1 hk0
  have s1 := mul_le_mul_of_nonneg_right hd hh0
  have s2 := mul_le_mul_of_nonneg_right ha hm
  have fin : (y + ℓ) * ((Ds - E - 1) * (B - C - 1)) ≤
      ((a - 1) * m - (d - 1) * h) * ((Ds - E - 1) * (B - C - 1)) := by
    linarith only [S2, S3, S4, s1, s2]
  have := le_of_mul_le_mul_right fin hK
  linarith

end AK
