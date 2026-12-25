import ArithmeticKakeya.PairD
import ArithmeticKakeya.RetainC

/-!
# The retain instruction (Part III §4): the two-copy step of `PairD` with the price (C5)
of the inner observation computed from the direction row and the original outer law
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace AK
open KT KT.FinDist

theorem pairR_graph {α ω : Type} [DecidableEq α] [DecidableEq ω] {μ : FinDist α} {W : α → ω}
    {A D : α → ℝ} {φ : ℝ × ω → ℝ} (hφ : ∀ x ∈ μ.s, A x = φ (D x, W x))
    {n j JJ : ℕ} (hJJ : 3 * j + 7 ≤ JJ) {m0 : ℝ} {J0 : Finset ℚ} (hJ0 : J0.card ≤ j + 1)
    {Hs Kw Kl Hmax : ℕ} (hHs : 1 ≤ Hs) (hHmax : 2 * Kw * Q n JJ ≤ Hmax)
    (hadm : ∀ t : ℚ, ht t ≤ Hmax → t ∉ J0 → μ.Hc (Pt A D t) W ≤ m0)
    (w b lamq : ℚ) (hw : ht w ≤ Kw) (hb : ht b ≤ Kw) (hl : ht lamq ≤ Kl) (hwb : w ≠ b)
    (hlam0 : lamq ≠ 0) (hxw : μ.Hc (Pt A D w) W ≤ m0) {ρ : ℝ}
    (hmin : ∀ t g : ℚ, ht t ≤ 3 * Kw * (Hs * Q n JJ) ^ 16 * Kw * Kl →
      ht g ≤ (Hs * Q n JJ) ^ 16 → t ∉ J0 → g ∉ J0 → b ≠ g → b ≠ t →
      ρ ≤ 2 * m0 - (two μ W A D b).Hc (fun z => (Pt A D t z.1, Pt A D g z.2)) (fun z => W z.2))
    {sm su sw aO dO an bn cn aD fD : ℝ} (hO : Out n aO dO) (hD : DC n aD fD)
    (hR : RetC n sm su sw) (hSn : SampleRule an bn cn Hs)
    (hd0 : 0 ≤ dO) (had : 0 ≤ aO - 1 - dO) (ha1 : 0 < aO - 1) :
    ∃ q iR iT : ℝ, 0 ≤ q ∧ 0 ≤ iR ∧ 0 ≤ iT ∧
      ShE sm su sw aO dO an bn cn aD fD m0 (μ.Hc D W)
        ((two μ W A D b).Hc (fun z => Pt A D w z.1 + (lamq : ℝ) * D z.2) (fun z => W z.1))
        (m0 - μ.Hc (Pt A D b) W) (m0 - μ.Hc (Pt A D w) W) ρ q iR iT ≤ 0 := by
  classical
  -- heights
  set P := Q n JJ with hPdef
  set jC := 2 * j + 4 with hjC
  set jO := 3 * j + 7 with hjO
  set jB := 2 * j + 7 with hjB
  set PO := Q n jO with hPO
  set KB := Hs * PO with hKB
  set K' := Q n jB * KB ^ 4 with hK'
  set Pg := Q n jC * K' ^ 3 with hPg
  set G := (Hs * P) ^ 16 with hG
  have hPOP : PO ≤ P := Q_mono n (by omega)
  have hQB : Q n jB ≤ P := Q_mono n (by omega)
  have hQC : Q n jC ≤ P := Q_mono n (by omega)
  have hPO4 : jO + 4 ≤ PO := Q_ge n jO
  have hP1 : 1 ≤ P := by have := Q_pos n JJ; omega
  have hHP : P ≤ Hs * P := Nat.le_mul_of_pos_left _ (by omega)
  have hKBg : PO ≤ KB := Nat.le_mul_of_pos_left _ (by omega)
  have hKB2 : 2 ≤ KB := by omega
  have hKBHs : Hs ≤ KB := Nat.le_mul_of_pos_right _ (by omega)
  have hKBP : KB ≤ Hs * P := Nat.mul_le_mul_left _ hPOP
  have hQB1 : 1 ≤ Q n jB := by have := Q_pos n jB; omega
  have hKK : KB ≤ K' := by
    calc KB ≤ KB ^ 4 := Nat.le_self_pow (by norm_num) _
      _ ≤ Q n jB * KB ^ 4 := Nat.le_mul_of_pos_left _ (by omega)
  have hK'2 : 2 ≤ K' := hKB2.trans hKK
  have hK'G : K' ≤ (Hs * P) ^ 5 := by
    calc K' = Q n jB * KB ^ 4 := rfl
      _ ≤ (Hs * P) * (Hs * P) ^ 4 := Nat.mul_le_mul (hQB.trans hHP) (Nat.pow_le_pow_left hKBP 4)
      _ = (Hs * P) ^ 5 := by ring
  have hPgG : Pg ≤ G := by
    calc Pg = Q n jC * K' ^ 3 := rfl
      _ ≤ (Hs * P) * ((Hs * P) ^ 5) ^ 3 := Nat.mul_le_mul (hQC.trans hHP) (Nat.pow_le_pow_left hK'G 3)
      _ = (Hs * P) ^ 16 := by ring
  -- the graph under Z
  have hlam0' : (lamq : ℝ) ≠ 0 := by exact_mod_cast hlam0
  set ν3 := three μ W A D w b with hν3
  set Zs : (α × α) × α → ℝ := fun ζ => Pt A D w ζ.1.2 + (lamq : ℝ) * D ζ.2 with hZs
  set WZ : (α × α) × α → ω × ℝ := fun ζ => (W ζ.1.2, Zs ζ) with hWZ
  set Xν : (α × α) × α → ℝ := fun ζ => Pt A D w ζ.1.2 with hXν
  set Ain : (α × α) × α → ℝ := fun ζ => -(lamq : ℝ) * A ζ.2 with hAin
  set z := ν3.Hc Zs (fun ζ => W ζ.1.2) with hz
  set h := μ.Hc D W with hh
  set xb := μ.Hc (Pt A D b) W with hxb
  set xw := μ.Hc (Pt A D w) W with hxwd
  have htwo : (two μ W A D b).Hc (fun z => Pt A D w z.1 + (lamq : ℝ) * D z.2) (fun z => W z.1) = z :=
    (Hc_of_sameLaw (law_23 μ W A D (w := w) (b := b)
      (fun z => (Pt A D w z.1 + (lamq : ℝ) * D z.2, W z.1)))).symm
  rw [htwo]
  obtain ⟨hci, hu, hψ⟩ := inner_setup hφ hJ0 (Pg := Pg) w b lamq hw hb hl hwb hlam0
    (fun t g ht hg htJ hgJ hbg hbt => hmin t g (ht.trans (by
      have := Nat.mul_le_mul_right (Kw * Kl) (Nat.mul_le_mul_left (3 * Kw) hPgG)
      nlinarith)) (hg.trans hPgG) htJ hgJ hbg hbt)
  set u := 2 * h - xb - z with hudef
  set m := 2 * m0 - ρ - z with hmdef
  have hgi : IsGraph ν3 WZ Ain Xν :=
    ⟨fun p => -(lamq : ℝ) * φ ((p.2.2 - p.1) / (lamq : ℝ), p.2.1), fun ζ hζ => hψ ζ hζ⟩
  -- the original outer law under Z (Part III §4)
  have hlaw0 : SameLaw μ (fun x => (W x, Pt A D w x)) ν3 (fun ζ => (W ζ.1.2, Xν ζ)) :=
    (law_s2 μ W A D (fun x => (W x, Pt A D w x))).symm
  set Γ0 := glue μ ν3 (fun x => (W x, Pt A D w x)) (fun ζ => (W ζ.1.2, Xν ζ)) hlaw0 with hΓ0
  have gkey0 : ∀ γ ∈ Γ0.s, W γ.1 = W γ.2.1.2 ∧ Pt A D w γ.1 = Xν γ.2 := fun γ hγ => by
    have := glue_key hγ; simp only [Prod.mk.injEq] at this; exact this
  have gmem0 : ∀ γ ∈ Γ0.s, γ.1 ∈ μ.s ∧ γ.2 ∈ ν3.s := fun γ hγ => glue_mem hγ
  have hφo0 : ∀ γ ∈ Γ0.s, Xν γ.2 = φ (D γ.1, (WZ γ.2).1) + (w : ℝ) * D γ.1 := fun γ hγ => by
    obtain ⟨k1, k2⟩ := gkey0 γ hγ
    simp only [hWZ]
    rw [← k2, ← k1, pt_eq hφ (gmem0 γ hγ).1]
  have hgO : IsGraph Γ0 (fun γ => WZ γ.2) (fun γ => Xν γ.2) (fun γ => D γ.1) :=
    ⟨fun p => φ (p.1, p.2.1) + (w : ℝ) * p.1, fun γ hγ => hφo0 γ hγ⟩
  have hcO : Cap Γ0 (fun γ => WZ γ.2) (fun γ => Xν γ.2) (fun γ => D γ.1) (Q n jC) jC m0 := by
    refine ⟨J0.image (fun t0 => t0 - w),
      (Finset.card_image_le).trans (by omega), fun s hs hsJ => ?_⟩
    have c1 : Γ0.Hc (Pt (fun γ => Xν γ.2) (fun γ => D γ.1) s) (fun γ => WZ γ.2) ≤
        Γ0.Hc (Pt (fun γ => Xν γ.2) (fun γ => D γ.1) s) (fun γ => W γ.1) :=
      Γ0.Hc_anti (fun p => p.1) (fun γ hγ => by simp only [hWZ]; exact (gkey0 γ hγ).1)
    have c2 : Γ0.Hc (Pt (fun γ => Xν γ.2) (fun γ => D γ.1) s) (fun γ => W γ.1) =
        Γ0.Hc (fun γ => Pt A D (w + s) γ.1) (fun γ => W γ.1) :=
      Γ0.Hc_congr (fun γ hγ => by
        have k2 := (gkey0 γ hγ).2
        simp only [Pt] at k2 ⊢
        rw [← k2]; push_cast; ring) (fun _ _ => rfl)
    have c3 : Γ0.Hc (fun γ => Pt A D (w + s) γ.1) (fun γ => W γ.1) = μ.Hc (Pt A D (w + s)) W :=
      Hc_of_sameLaw (sameLaw_glue_fst (hfg := hlaw0) (fun x => (Pt A D (w + s) x, W x)))
    have c4 : μ.Hc (Pt A D (w + s)) W ≤ m0 := by
      refine hadm _ ((ht_add_le hw (mem_Qset.1 hs)).trans ?_) ?_
      · calc 2 * Kw * Q n jC ≤ 2 * Kw * Q n JJ := Nat.mul_le_mul_left _ (Q_mono n (by omega))
          _ ≤ Hmax := hHmax
      · intro h'; exact hsJ (Finset.mem_image.2 ⟨w + s, h', by ring⟩)
    linarith
  have hlawO : SameLaw Γ0 (fun γ => (WZ γ.2, Xν γ.2)) ν3 (fun ζ => (WZ ζ, Xν ζ)) :=
    sameLaw_glue_snd (hfg := hlaw0) (fun ζ => (WZ ζ, Xν ζ))
  have hYO : Γ0.Hc (fun γ => D γ.1) (fun γ => WZ γ.2) = u + (h - xw) := by
    have c1 : Γ0.Hc (fun γ => D γ.1) (fun γ => WZ γ.2) =
        Γ0.Hc (fun γ => (Xν γ.2, D γ.1)) (fun γ => WZ γ.2) :=
      Γ0.Hc_congr_of_det _ (fun p => p.1.2) (fun p => (φ (p.1, p.2.1) + (w : ℝ) * p.1, p.1))
        (fun _ _ => rfl) (fun γ hγ => by rw [hφo0 γ hγ])
    have c2 := Γ0.Hc_chain (fun γ => Xν γ.2) (fun γ => D γ.1) (fun γ => WZ γ.2)
    have c3 : Γ0.Hc (fun γ => D γ.1) (fun γ => (WZ γ.2, Xν γ.2)) =
        Γ0.Hc (fun γ => D γ.1) (fun γ => ((W γ.1, Pt A D w γ.1), WZ γ.2)) :=
      Γ0.Hc_cond_congr (fun p => (p.2, p.1.2)) (fun p => ((p.1.1, p.2), p.1))
        (fun γ hγ => by
          obtain ⟨k1, k2⟩ := gkey0 γ hγ
          simp only [hWZ, k2])
        (fun γ hγ => by
          obtain ⟨k1, k2⟩ := gkey0 γ hγ
          simp only [hWZ, k1, k2])
    have c4 : Γ0.Hc (fun γ => D γ.1) (fun γ => ((W γ.1, Pt A D w γ.1), WZ γ.2)) =
        Γ0.Hc (fun γ => D γ.1) (fun γ => (W γ.1, Pt A D w γ.1)) :=
      glue_markov1 (hfg := hlaw0) D WZ
    have c5 : Γ0.Hc (fun γ => D γ.1) (fun γ => (W γ.1, Pt A D w γ.1)) =
        μ.Hc D (fun x => (W x, Pt A D w x)) :=
      Hc_of_sameLaw (sameLaw_glue_fst (hfg := hlaw0) (fun x => (D x, (W x, Pt A D w x))))
    have c6 : μ.Hc D (fun x => (W x, Pt A D w x)) = h - xw := by
      have := μ.Hc_chain (Pt A D w) D W
      have e : μ.Hc (fun x => (Pt A D w x, D x)) W = μ.Hc D W :=
        μ.Hc_congr_of_det _ (fun p => (φ (p.1, p.2) + (w : ℝ) * p.1, p.1)) (fun p => p.1.2)
          (fun x hx => by rw [pt_eq hφ hx]) (fun _ _ => rfl)
      linarith
    have hXu0 : Γ0.Hc (fun γ => Xν γ.2) (fun γ => WZ γ.2) = u := by
      rw [Hc_of_sameLaw (sameLaw_glue_snd (hfg := hlaw0) (fun ζ => (Xν ζ, WZ ζ))), hu]
    rw [c1, c2, hXu0, c3, c4, c5, c6]
  -- claim (C5) under Z
  obtain ⟨β, νC, π, N, c, hπ, hN, hcapC, hbound⟩ :=
    hR K' hK'2 ν3 WZ Ain Xν jC m Γ0 (fun γ => WZ γ.2) (fun γ => Xν γ.2) (fun γ => D γ.1) m0 hgi hci
      hgO hcO hlawO
  rw [hYO] at hbound
  have hπmem : ∀ y ∈ νC.s, π y ∈ ν3.s := fun y hy => hπ.mem_id hy
  -- glue the outer direction through `X = P_w`
  have hlaw : SameLaw μ (fun x => (W x, Pt A D w x)) νC (fun y => (W (π y).1.2, Xν (π y))) :=
    ((hπ.comp (fun ζ => (W ζ.1.2, Pt A D w ζ.1.2))).trans
      (law_s2 μ W A D (fun x => (W x, Pt A D w x)))).symm
  set Γ := glue μ νC (fun x => (W x, Pt A D w x)) (fun y => (W (π y).1.2, Xν (π y))) hlaw with hΓ
  have gkey : ∀ γ ∈ Γ.s, W γ.1 = W (π γ.2).1.2 ∧ Pt A D w γ.1 = Xν (π γ.2) := fun γ hγ => by
    have := glue_key hγ; simp only [Prod.mk.injEq] at this; exact this
  have gmem : ∀ γ ∈ Γ.s, γ.1 ∈ μ.s ∧ γ.2 ∈ νC.s := fun γ hγ => glue_mem hγ
  set V0 : α × β → ω × ℝ := fun γ => WZ (π γ.2) with hV0
  set Xg : α × β → ℝ := fun γ => Xν (π γ.2) with hXg
  set Yg : α × β → ℝ := fun γ => D γ.1 with hYg
  set Ng : α × β → ℝ := fun γ => N γ.2 with hNg
  set Cg : α × β → ℝ := fun γ => Pt Ain Xν c (π γ.2) with hCg
  have hΓs : ∀ {δ : Type} [DecidableEq δ] (F : β → δ), SameLaw Γ (fun γ => F γ.2) νC F :=
    fun F => sameLaw_glue_snd (hfg := hlaw) F
  have hΓ3 : ∀ {δ : Type} [DecidableEq δ] (F : (α × α) × α → δ),
      SameLaw Γ (fun γ => F (π γ.2)) ν3 F :=
    fun F => (hΓs (fun y => F (π y))).trans (hπ.comp F)
  -- (a) the selected point is a function of `X` and the condition
  set ψC : ℝ × (ω × ℝ) → ℝ :=
    fun p => -(lamq : ℝ) * φ ((p.2.2 - p.1) / (lamq : ℝ), p.2.1) + (c : ℝ) * p.1 with hψC
  have hgrC : ∀ γ ∈ Γ.s, Cg γ = ψC (Xg γ, V0 γ) := fun γ hγ => by
    have := hψ (π γ.2) (hπmem _ (gmem γ hγ).2)
    show Ain (π γ.2) + (c : ℝ) * Xν (π γ.2) = ψC (Xν (π γ.2), WZ (π γ.2))
    exact congrArg (· + (c : ℝ) * Xν (π γ.2)) this
  -- (b), (c) entropies of `N` and `X`
  have hXu : Γ.Hc Xg V0 = u := by
    rw [Hc_of_sameLaw (hΓ3 (fun ζ => (Xν ζ, WZ ζ))), hu]
  have hNu : Γ.Hc Ng V0 = u := by
    rw [Hc_of_sameLaw (hΓs (fun y => (N y, WZ (π y)))), ← hXu,
      Hc_of_sameLaw (hΓ3 (fun ζ => (Xν ζ, WZ ζ)))]
    exact Hc_of_sameLaw (hN.comp (fun p => (p.2, p.1)))
  set q := Γ.Ic Xg Ng V0 with hq
  have hq0 : 0 ≤ q := Ic_nonneg _ _ _ _
  set S := sm * m - su * u + sw * (m0 - h + xw) with hS
  -- (d) the bound (C)
  have hCb : ∀ al ∈ Qset (2 * K' ^ 2), al ≠ 0 →
      Γ.Hc (fun γ => Ng γ + (al : ℝ) * Cg γ) V0 ≤ u + S - m - 6 * q := by
    intro al hal hal0
    have h1 := hbound al hal hal0
    have e1 : Γ.Hc (fun γ => Ng γ + (al : ℝ) * Cg γ) V0 =
        νC.Hc (fun y => N y + (al : ℝ) * Pt Ain Xν c (π y)) (fun y => WZ (π y)) :=
      Hc_of_sameLaw (hΓs (fun y => (N y + (al : ℝ) * Pt Ain Xν c (π y), WZ (π y))))
    have e2 : q = νC.Ic (fun y => Xν (π y)) N (fun y => WZ (π y)) :=
      Ic_of_sameLaw (hΓs (fun y => (Xν (π y), N y, WZ (π y))))
    rw [e1, e2]
    rw [hu] at h1
    refine h1.trans (le_of_eq ?_)
    rw [hS]; ring
  -- (e) the translated line
  obtain ⟨Jc, hJc, hcJc⟩ := hcapC
  have hline : ∀ t ∈ Qset K', t ∉ Jc → Γ.Hc (fun γ => Cg γ + (t : ℝ) * Xg γ) V0 ≤ m := by
    intro t ht htJ
    have := hcJc t ht htJ
    rw [← Hc_of_sameLaw (hΓ3 (fun ζ => (Pt (Pt Ain Xν c) Xν t ζ, WZ ζ)))] at this
    exact this
  -- (f) y₀ = u + h - x_w
  have hφo : ∀ γ ∈ Γ.s, Xg γ = φ (Yg γ, (V0 γ).1) + (w : ℝ) * Yg γ := fun γ hγ => by
    obtain ⟨k1, k2⟩ := gkey γ hγ
    simp only [hXg, hYg, hV0, hWZ]
    rw [← k2, ← k1, pt_eq hφ (gmem γ hγ).1]
  have hy0 : Γ.Hc Yg V0 = u + (h - xw) := by
    have c1 : Γ.Hc Yg V0 = Γ.Hc (fun γ => (Xg γ, Yg γ)) V0 :=
      Γ.Hc_congr_of_det _ (fun p => p.1.2) (fun p => (φ (p.1, p.2.1) + (w : ℝ) * p.1, p.1))
        (fun _ _ => rfl) (fun γ hγ => by rw [hφo γ hγ])
    have c2 := Γ.Hc_chain Xg Yg V0
    have c3 : Γ.Hc Yg (fun γ => (V0 γ, Xg γ)) =
        Γ.Hc (fun γ => D γ.1) (fun γ => ((W γ.1, Pt A D w γ.1), V0 γ)) :=
      Γ.Hc_cond_congr (fun p => (p.2, p.1.2)) (fun p => ((p.1.1, p.2), p.1))
        (fun γ hγ => by
          obtain ⟨k1, k2⟩ := gkey γ hγ
          simp only [hV0, hWZ, hXg, k2])
        (fun γ hγ => by
          obtain ⟨k1, k2⟩ := gkey γ hγ
          simp only [hV0, hWZ, hXg, k1, k2])
    have c4 : Γ.Hc (fun γ => D γ.1) (fun γ => ((W γ.1, Pt A D w γ.1), V0 γ)) =
        Γ.Hc (fun γ => D γ.1) (fun γ => (W γ.1, Pt A D w γ.1)) :=
      glue_markov1 (hfg := hlaw) D (fun y => WZ (π y))
    have c5 : Γ.Hc (fun γ => D γ.1) (fun γ => (W γ.1, Pt A D w γ.1)) =
        μ.Hc D (fun x => (W x, Pt A D w x)) :=
      Hc_of_sameLaw (sameLaw_glue_fst (hfg := hlaw) (fun x => (D x, (W x, Pt A D w x))))
    have c6 : μ.Hc D (fun x => (W x, Pt A D w x)) = h - xw := by
      have := μ.Hc_chain (Pt A D w) D W
      have e : μ.Hc (fun x => (Pt A D w x, D x)) W = μ.Hc D W :=
        μ.Hc_congr_of_det _ (fun p => (φ (p.1, p.2) + (w : ℝ) * p.1, p.1)) (fun p => p.1.2)
          (fun x hx => by rw [pt_eq hφ hx]) (fun _ _ => rfl)
      have e2 : μ.Hc D (fun x => (W x, Pt A D w x)) = μ.Hc D (fun x => (W x, Pt A D w x)) := rfl
      linarith
    rw [c1, c2, hXu, c3, c4, c5, c6]
  -- (g) H(Q* | Y) = u - q
  have hφw : ∀ x ∈ μ.s, Pt A D w x = φ (D x, W x) + (w : ℝ) * D x := fun x hx => pt_eq hφ hx w
  have hmk : ∀ {ε : Type} [DecidableEq ε] (ψ : β → ε),
      Γ.Hc (fun γ => ψ γ.2) (fun γ => (W γ.1, D γ.1)) =
        Γ.Hc (fun γ => ψ γ.2) (fun γ => (W γ.1, Pt A D w γ.1)) :=
    fun ψ => glue_markov μ νC W (Pt A D w) D (fun y => W (π y).1.2) (fun y => Xν (π y)) hlaw
      (φo := fun p => φ (p.1, p.2) + (w : ℝ) * p.1) hφw ψ
  set Qs := Qr Xg Ng Cg 0 with hQs
  have hQY : Γ.Hc Qs (fun γ => (V0 γ, Yg γ)) = u - q := by
    have c1 : Γ.Hc Qs (fun γ => (V0 γ, Yg γ)) =
        Γ.Hc Qs (fun γ => ((W γ.1, D γ.1), V0 γ)) :=
      Γ.Hc_cond_congr (fun p => (p.2, p.1.2)) (fun p => (((p.1).1, p.2), p.1))
        (fun γ hγ => rfl)
        (fun γ hγ => by
          obtain ⟨k1, k2⟩ := gkey γ hγ
          simp only [hV0, hWZ, hYg, k1])
    have c2 := Γ.Hc_chain V0 Qs (fun γ => (W γ.1, D γ.1))
    have c3 := Γ.Hc_chain V0 Qs (fun γ => (W γ.1, Pt A D w γ.1))
    have e4 : Γ.Hc (fun γ => (V0 γ, Qs γ)) (fun γ => (W γ.1, D γ.1)) =
        Γ.Hc (fun γ => (V0 γ, Qs γ)) (fun γ => (W γ.1, Pt A D w γ.1)) :=
      hmk (fun y => (WZ (π y), N y + Pt Ain Xν c (π y) + 0 * Xν (π y)))
    have e5 : Γ.Hc V0 (fun γ => (W γ.1, D γ.1)) = Γ.Hc V0 (fun γ => (W γ.1, Pt A D w γ.1)) :=
      hmk (fun y => WZ (π y))
    have c6 : Γ.Hc Qs (fun γ => ((W γ.1, Pt A D w γ.1), V0 γ)) =
        Γ.Hc Qs (fun γ => (V0 γ, Xg γ)) :=
      Γ.Hc_cond_congr (fun p => (((p.1).1, p.2), p.1)) (fun p => (p.2, p.1.2))
        (fun γ hγ => by
          obtain ⟨k1, k2⟩ := gkey γ hγ
          simp only [hV0, hWZ, hXg, k1, k2])
        (fun γ hγ => by
          obtain ⟨k1, k2⟩ := gkey γ hγ
          simp only [hV0, hWZ, hXg, k2])
    have c7 : Γ.Hc Qs (fun γ => (V0 γ, Xg γ)) = Γ.Hc Ng (fun γ => (V0 γ, Xg γ)) :=
      Γ.Hc_congr_of_det _ (fun p => p.1 + ψC (p.2.2, p.2.1) + 0 * p.2.2)
        (fun p => p.1 - ψC (p.2.2, p.2.1) - 0 * p.2.2)
        (fun γ hγ => by simp only [hQs, Qr, hgrC γ hγ])
        (fun γ hγ => by simp only [hQs, Qr, hgrC γ hγ]; ring)
    have c8 := Γ.Ic_eq Ng Xg V0
    have c9 := Γ.Ic_comm Ng Xg V0
    rw [← hq] at c9
    rw [c1]
    have : Γ.Hc Qs (fun γ => ((W γ.1, D γ.1), V0 γ)) =
        Γ.Hc Qs (fun γ => ((W γ.1, Pt A D w γ.1), V0 γ)) := by linarith
    rw [this, c6, c7]
    linarith
  -- (h) the outer caps
  have houter : ∀ s ∈ Qset PO, s ∉ J0.image (fun t0 => t0 - w) →
      Γ.Hc (fun γ => Xg γ + (s : ℝ) * Yg γ) V0 ≤ m0 := by
    intro s hs hsJ
    have c1 : Γ.Hc (fun γ => Xg γ + (s : ℝ) * Yg γ) V0 ≤
        Γ.Hc (fun γ => Xg γ + (s : ℝ) * Yg γ) (fun γ => W γ.1) :=
      Γ.Hc_anti (fun p => p.1) (fun γ hγ => (gkey γ hγ).1)
    have c2 : Γ.Hc (fun γ => Xg γ + (s : ℝ) * Yg γ) (fun γ => W γ.1) =
        Γ.Hc (fun γ => Pt A D (w + s) γ.1) (fun γ => W γ.1) :=
      Γ.Hc_congr (fun γ hγ => by
        have k2 := (gkey γ hγ).2
        simp only [hXg, hYg]
        rw [← k2]; simp only [Pt]; push_cast; ring) (fun _ _ => rfl)
    have c3 : Γ.Hc (fun γ => Pt A D (w + s) γ.1) (fun γ => W γ.1) = μ.Hc (Pt A D (w + s)) W :=
      Hc_of_sameLaw (sameLaw_glue_fst (hfg := hlaw) (fun x => (Pt A D (w + s) x, W x)))
    have c4 : μ.Hc (Pt A D (w + s)) W ≤ m0 := by
      refine hadm _ ((ht_add_le hw (mem_Qset.1 hs)).trans ?_) ?_
      · calc 2 * Kw * PO ≤ 2 * Kw * P := Nat.mul_le_mul_left _ hPOP
          _ ≤ Hmax := hHmax
      · intro h'; exact hsJ (Finset.mem_image.2 ⟨w + s, h', by ring⟩)
    linarith
  -- (H)
  have hφo' : ∀ γ ∈ Γ.s, Xg γ = (fun p : ℝ × (ω × ℝ) => φ (p.1, p.2.1) + (w : ℝ) * p.1)
      (Yg γ, V0 γ) := hφo
  have hJc' : Jc.card ≤ 2 * j + 5 := by omega
  obtain ⟨r, hr0, hrJ, hrh, hHr⟩ := outer_H Γ V0 Xg Yg Ng Cg
    (φo := fun p : ℝ × (ω × ℝ) => φ (p.1, p.2.1) + (w : ℝ) * p.1) hφo' hy0 hQY
    (fun r => shift_H Γ V0 Xg Ng Cg hgrC hNu r) (n := n) (jO := jO) (PO := PO)
    (Jo := J0.image (fun t0 => t0 - w)) (Jr := Jc) rfl
    (by have := Finset.card_image_le (s := J0) (f := fun t0 => t0 - w); omega) houter hO hSn
    hd0 had
  -- (F), (G)
  have hK'1 : 1 ≤ K' := by omega
  have hF := shift_F Γ V0 Xg Ng Cg hgrC hNu hCb hK'1
  rw [← hq] at hF
  have hT00 : 0 ≤ Tr Γ V0 Xg Ng Cg 0 := Ic_nonneg _ _ _ _
  set Trr := Tr Γ V0 Xg Ng Cg ((r : ℚ) : ℝ) with hTrr
  set V0r : α × β → (ω × ℝ) × ℝ := fun γ => (V0 γ, Qr Xg Ng Cg ((r : ℚ) : ℝ) γ) with hV0r
  have hrK : ht r ≤ K' := hrh.trans hKK
  have hal_of : ∀ t : ℚ, ht t ≤ K' → 1 - r / t ∈ Qset (2 * K' ^ 2) := fun t htt => by
    refine mem_Qset.2 ((ht_sub 1 (r / t)).trans ?_)
    have h1 : ht (1 : ℚ) = 1 := by simp [ht]
    have h2 := ht_div r t
    have h3 : ht r * ht t ≤ K' * K' := Nat.mul_le_mul hrK htt
    rw [h1]; nlinarith
  have hcapB : Cap Γ V0r Cg Xg (Q n jB * KB ^ 4) jB (S - Trr) := by
    refine ⟨insert 0 (insert r Jc), ?_, fun t htm htJ => ?_⟩
    · refine (Finset.card_insert_le _ _).trans ?_
      have := Finset.card_insert_le r Jc
      omega
    simp only [Finset.mem_insert, not_or] at htJ
    obtain ⟨ht0, htr, htJc⟩ := htJ
    have := shift_Gt Γ V0 Xg Ng Cg hgrC hNu hCb r t ht0 htr (hal_of t (mem_Qset.1 htm))
      (hline t htm htJc)
    rw [← hq] at this
    exact this.trans (by linarith)
  have hxr : Γ.Hc (Pt Cg Xg r) V0r ≤ m - Trr + q := by
    have := shift_Gr Γ V0 Xg Ng Cg hgrC hNu hCb r (hline r (mem_Qset.2 hrK) hrJ)
    rw [← hq] at this
    exact this
  have hBM : m - Trr + q ≤ S - Trr := by linarith
  have hgB : IsGraph Γ V0r Cg Xg := ⟨fun p => ψC (p.1, p.2.1), fun γ hγ => hgrC γ hγ⟩
  have hGd := shift_Gd Γ V0 Xg Ng Cg ((r : ℚ) : ℝ)
  rw [hXu] at hGd
  -- the marked comparison on the graph translated to time `r`
  have hcapT : Cap Γ V0r (Pt Cg Xg r) Xg (Q n jB) jB (S - Trr) := by
    refine hcapB.translate r (R := KB) hrh ?_
    have hQBK : Q n jB ≤ KB := (Q_mono n (show jB ≤ jO by omega)).trans hKBg
    calc 2 * KB * Q n jB ≤ KB * KB * KB := by
          have := Nat.mul_le_mul_left KB hQBK
          nlinarith
      _ ≤ Q n jB * KB ^ 4 := by
          have : KB * KB * KB ≤ KB ^ 4 := by
            calc KB * KB * KB = KB ^ 3 := by ring
              _ ≤ KB ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
          exact this.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hx0 : Γ.Hc (Pt (Pt Cg Xg r) Xg 0) V0r ≤ m - Trr + q := by
    rw [pt_pt, add_zero]; exact hxr
  have hDm := hD Γ V0r (Pt Cg Xg r) Xg jB (S - Trr) (m - Trr + q) (hgB.translate r) hcapT hx0 hBM
  rw [show Γ.Hc Xg V0r = u - Trr from hGd] at hDm
  -- the slacks
  set T0 := Tr Γ V0 Xg Ng Cg 0 with hT0
  set y0 := u + (h - xw) with hy0d
  set e0 := an * T0 - bn * y0 + cn * (u - q + T0) with he0
  set iR := S - m - 5 * q - T0 with hiR
  set iT := Trr - (dO / (aO - 1) * (y0 + u - q) - (m0 + u - q) +
    (1 - dO / (aO - 1)) * (y0 - T0 + e0)) with hiT
  have hiT0 : 0 ≤ iT := by
    have ha1' : aO - 1 ≠ 0 := ha1.ne'
    have e : iT * (aO - 1) = (aO - 1) * Trr - (dO * (y0 + u - q) - (aO - 1) * (m0 + u - q) +
        (aO - 1 - dO) * (y0 - T0 + e0)) := by
      rw [hiT]; field_simp
    have h2 : 0 ≤ iT * (aO - 1) := by rw [e]; linarith
    by_contra hc; rw [not_le] at hc
    nlinarith [mul_neg_of_neg_of_pos hc ha1]
  refine ⟨q, iR, iT, hq0, by rw [hiR]; linarith, hiT0, ?_⟩
  have key : ShE sm su sw aO dO an bn cn aD fD m0 h z (m0 - xb) (m0 - xw) ρ q iR iT =
      aD * (u - Trr) + fD * ((S - Trr) - (m - Trr + q)) - (S - Trr) := by
    simp only [ShE, hiT, hiR, he0, hy0d, hS, hudef, hmdef]
    ring
  rw [key]
  linarith

end AK
