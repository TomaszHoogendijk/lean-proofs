import ArithmeticKakeya.Corner
import ArithmeticKakeya.Defs2

/-!
# Claim (B) from row 0 (Part I §5: the first line of (6) with fixed `w, b, λ` and `ρ = 0`)
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

theorem seedB_graph {α ω : Type} [DecidableEq ω] [DecidableEq α] {μ : FinDist α} {W : α → ω}
    {A D : α → ℝ} {φ : ℝ × ω → ℝ} (hφ : ∀ x ∈ μ.s, A x = φ (D x, W x))
    {n j : ℕ} {m : ℝ} {J0 : Finset ℚ} (hJ0 : J0.card ≤ j + 1)
    {G Hmax K : ℕ} (hGQ : Q n (2 * j + 6) ≤ G) (hG1 : 1 ≤ G) (hK1 : 1 ≤ K)
    (hHt : 3 * (K * G) ^ 3 * K ≤ Hmax) (hHs : 2 * K * G ≤ Hmax)
    (hadm : ∀ t : ℚ, ht t ≤ Hmax → t ∉ J0 → μ.Hc (Pt A D t) W ≤ m)
    {B C : ℝ} (h0 : Row0 n B C) (hk0 : 0 < B - C - 1)
    (w b lamq : ℚ) (hw : ht w ≤ K) (hb : ht b ≤ K) (hl : ht lamq ≤ K) (hwb : w ≠ b)
    (hlam0 : lamq ≠ 0) (hxw : μ.Hc (Pt A D w) W ≤ m) :
    (two μ W A D b).Hc (fun z => Pt A D w z.1 + (lamq : ℝ) * D z.2) (fun z => W z.1) ≤
      (3 + 2 * B + C) / (B - C - 1) * m - (3 + 2 * C) / (B - C - 1) * μ.Hc D W -
        (1 + C) / (B - C - 1) * (m - μ.Hc (Pt A D b) W) := by
  classical
  set lam : ℝ := (lamq : ℝ) with hlam
  have hlam0' : lam ≠ 0 := by rw [hlam]; exact_mod_cast hlam0
  set ν := three μ W A D w b with hν
  set W2 : (α × α) × α → ω := fun ζ => W ζ.1.2 with hW2
  set Zs : (α × α) × α → ℝ := fun ζ => Pt A D w ζ.1.2 + lam * D ζ.2 with hZs
  set z := ν.Hc Zs W2 with hz
  have htwo : (two μ W A D b).Hc (fun z => Pt A D w z.1 + lam * D z.2) (fun z => W z.1) = z :=
    (Hc_of_sameLaw (law_23 μ W A D (w := w) (b := b)
      (fun z => (Pt A D w z.1 + lam * D z.2, W z.1)))).symm
  rw [htwo]
  have mem := fun ζ (hζ : ζ ∈ ν.s) => three_mem hζ
  obtain ⟨fZ1, fZ2⟩ := fact_Z hφ w b hwb lam hlam0'
  have hKG : K ≤ K * G := Nat.le_mul_of_pos_right _ (by omega)
  have hGKG : G ≤ K * G := Nat.le_mul_of_pos_left _ (by omega)
  -- the outer graph (P_w, D) redrawn under (W, Z)
  have hlaw : SameLaw μ (fun x => (W x, Pt A D w x)) ν (fun ζ => (W2 ζ, Pt A D w ζ.1.2)) :=
    (law_s2 μ W A D (fun x => (W x, Pt A D w x))).symm
  have hgo : IsGraph μ W (Pt A D w) D :=
    ⟨fun p => φ (p.1, p.2) + (w : ℝ) * p.1, fun x hx => pt_eq hφ hx w⟩
  have hco : Cap μ W (Pt A D w) D G (2 * j + 6) m := by
    refine ⟨J0.image (fun t0 => t0 - w), (Finset.card_image_le).trans (by omega),
      fun t htq htJ => ?_⟩
    have e : Pt (Pt A D w) D t = Pt A D (w + t) := by
      funext x; simp only [Pt]; push_cast; ring
    rw [e]
    refine hadm _ ((ht_add_le hw (mem_Qset.1 htq)).trans hHs) ?_
    intro h
    apply htJ
    exact Finset.mem_image.2 ⟨w + t, h, by ring⟩
  obtain ⟨μ', W', X', Y', hg', hc', hl', hH'⟩ :=
    reglue μ W (Pt A D w) D ν W2 (fun ζ => Pt A D w ζ.1.2) Zs hlaw hgo hco
  -- the inner graph (A₃, D₃) under (W, Z)
  have hgi : IsGraph ν (fun ζ => (W2 ζ, Zs ζ)) (fun ζ => A ζ.2) (fun ζ => D ζ.2) :=
    ⟨fun p => φ (p.1, p.2.1), fun ζ hζ => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem ζ hζ
      simp only [W2]; rw [hφ _ h3, h5]⟩
  have hci : Cap ν (fun ζ => (W2 ζ, Zs ζ)) (fun ζ => A ζ.2) (fun ζ => D ζ.2) G (2 * j + 6)
      (2 * m - z) := by
    refine ⟨({b, b + lamq} : Finset ℚ) ∪ J0 ∪ J0.image (fun t0 => b + lamq * (t0 - b) / (t0 - w)),
      ?_, fun g hg hgJ => ?_⟩
    · refine (card_union_le3 _ _ _).trans ?_
      have := Finset.card_le_two (a := b) (b := b + lamq)
      have := (Finset.card_image_le (s := J0) (f := fun t0 => b + lamq * (t0 - b) / (t0 - w)))
      omega
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      not_or, not_exists, not_and] at hgJ
    obtain ⟨⟨⟨hgb, hgbl⟩, hgJ0⟩, hgimg⟩ := hgJ
    have hgP := mem_Qset.1 hg
    set t : ℚ := (w * (g - b) - lamq * b) / (g - b - lamq) with ht_def
    have hden : g - b - lamq ≠ 0 := by intro h; apply hgbl; linarith
    have hgb' : g - b ≠ 0 := sub_ne_zero.2 hgb
    have hwb' : w - b ≠ 0 := sub_ne_zero.2 hwb
    have htb : t ≠ b := by
      intro h
      have : (w * (g - b) - lamq * b) = b * (g - b - lamq) := by
        rw [ht_def, div_eq_iff hden] at h; linarith
      have : (w - b) * (g - b) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact hwb' h
      · exact hgb' h
    have htw : t ≠ w := by
      intro h
      have : (w * (g - b) - lamq * b) = w * (g - b - lamq) := by
        rw [ht_def, div_eq_iff hden] at h; linarith
      have : lamq * (w - b) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact hlam0 h
      · exact hwb' h
    have htJ : t ∉ J0 := by
      intro htJ
      apply hgimg t htJ
      have htw' : t - w ≠ 0 := sub_ne_zero.2 htw
      have e : t * (g - b - lamq) = w * (g - b) - lamq * b := by
        rw [ht_def]; field_simp
      field_simp
      linarith
    have htht : ht t ≤ Hmax :=
      (ht_tsol (w := w) (g := g) (b := b) (lam := lamq) (hw.trans hKG) (hgP.trans hGKG)
        (hb.trans hKG) hl hden).trans hHt
    -- the pair (P_t of sample 2, P_g of sample 3) costs at most 2m
    have hpair : ν.Hc (fun ζ => (Pt A D t ζ.1.2, Pt A D g ζ.2)) W2 ≤ 2 * m := by
      refine (ν.Hc_pair_le _ _ _).trans ?_
      have e2 : ν.Hc (fun ζ => Pt A D t ζ.1.2) W2 = μ.Hc (Pt A D t) W :=
        Hc_of_sameLaw (law_s2 μ W A D (fun x => (Pt A D t x, W x)))
      have e3 : ν.Hc (fun ζ => Pt A D g ζ.2) W2 = μ.Hc (Pt A D g) W := by
        rw [← Hc_of_sameLaw (law_s3 μ W A D (w := w) (b := b) (fun x => (Pt A D g x, W x)))]
        exact ν.Hc_cond_congr id id (fun ζ hζ => (mem ζ hζ).2.2.2.2.1.symm)
          (fun ζ hζ => (mem ζ hζ).2.2.2.2.1)
      rw [e2, e3]
      have := hadm t htht htJ
      have := hadm g (hgP.trans (hGKG.trans (le_trans (by nlinarith) hHs))) hgJ0
      linarith
    have tb' : ((t : ℝ) - b) ≠ 0 := by exact_mod_cast sub_ne_zero.2 htb
    have key := ν.Hc_cond_le (X := fun ζ => Pt A D t ζ.1.2) (fun ζ => Pt A D g ζ.2) W2 (Z := Zs)
      (fun p => ((w : ℝ) - b) / ((t : ℝ) - b) * p.1.1 + ((t : ℝ) - w) / ((t : ℝ) - b) * p.1.2)
      (fun ζ hζ => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem ζ hζ
        simp only [Zs, Pt]
        have h7' := h7
        simp only [Pt] at h7'
        have := id5b (A ζ.1.2) (D ζ.1.2) (A ζ.2) (D ζ.2) w b g lam h7'
          (by exact_mod_cast hgb') (by rw [hlam]; exact_mod_cast hden)
          (by exact_mod_cast hwb')
        rw [this]
        have et : (t : ℝ) = ((w : ℝ) * (g - b) - lam * b) / (g - b - lam) := by
          rw [ht_def, hlam]; push_cast; ring
        rw [et])
    have e2 : Pt (fun ζ : (α × α) × α => A ζ.2) (fun ζ => D ζ.2) g = fun ζ => Pt A D g ζ.2 := rfl
    rw [e2]
    linarith
  -- apply row 0
  have hlaw' : SameLaw μ' (fun x => (W' x, X' x)) ν
      (fun ζ => ((W2 ζ, Zs ζ), -lam * D ζ.2 + ((W2 ζ, Zs ζ)).2)) :=
    hl'.congr_right (fun ζ _ => by simp only [Zs]; ring)
  have hr := h0 μ' W' X' Y' ν (fun ζ => (W2 ζ, Zs ζ)) (fun ζ => A ζ.2) (fun ζ => D ζ.2)
    (2 * j + 6) m (2 * m - z) (-lam) (fun p => p.2) hg' (hc'.mono_height hGQ) hgi
    (hci.mono_height hGQ) (neg_ne_zero.2 hlam0') hlaw'
  rw [hH', fZ2, fZ1] at hr
  have key : (B - C - 1) * z ≤ (2 + 2 * B) * m - (3 + 2 * C) * μ.Hc D W +
      (1 + C) * μ.Hc (Pt A D b) W := by linarith
  rw [show (3 + 2 * B + C) / (B - C - 1) * m - (3 + 2 * C) / (B - C - 1) * μ.Hc D W -
      (1 + C) / (B - C - 1) * (m - μ.Hc (Pt A D b) W) =
      ((2 + 2 * B) * m - (3 + 2 * C) * μ.Hc D W + (1 + C) * μ.Hc (Pt A D b) W) / (B - C - 1) by
    field_simp; ring, le_div_iff₀ hk0]
  linarith

theorem claimB_step_partA {n : ℕ} {B C : ℝ} (h0 : Row0 n B C) (hk0 : 0 < B - C - 1) :
    ClaimB (n + 1) ((3 + 2 * B + C) / (B - C - 1)) ((3 + 2 * C) / (B - C - 1))
      ((1 + C) / (B - C - 1)) := by
  intro K hK α ω _ _ μ W A D j m hg hcap w b lam hw hb hl hwb hl0 hxw hxb
  obtain ⟨φ, hφ⟩ := hg
  obtain ⟨J, hJ, hcJ⟩ := hcap
  set P := Q n (2 * j + 6) with hPdef
  have hQ : Q (n + 1) j = 36 * P ^ 7 := rfl
  have hP : 2 * j + 6 + 4 ≤ P := Q_ge n (2 * j + 6)
  have hP1 : 1 ≤ P := by omega
  have hK1 : 1 ≤ K := by omega
  have hP37 : P ^ 3 ≤ P ^ 7 := Nat.pow_le_pow_right hP1 (by norm_num)
  have hK14 : K ≤ K ^ 4 := Nat.le_self_pow (by norm_num) K
  have hP17 : P ≤ P ^ 7 := Nat.le_self_pow (by norm_num) P
  have hHt : 3 * (K * P) ^ 3 * K ≤ Q (n + 1) j * K ^ 4 := by
    rw [hQ]
    have : 3 * (K * P) ^ 3 * K = 3 * P ^ 3 * K ^ 4 := by ring
    rw [this]
    have := Nat.mul_le_mul_right (K ^ 4) hP37
    nlinarith
  have hHs : 2 * K * P ≤ Q (n + 1) j * K ^ 4 := by
    rw [hQ]
    have := Nat.mul_le_mul hP17 hK14
    nlinarith
  exact seedB_graph hφ (J0 := J) (by omega) (le_refl P) hP1 hK1 hHt hHs
    (fun t ht htJ => hcJ t (mem_Qset.2 ht) htJ) h0 hk0 w b lam hw hb hl hwb hl0 hxw

end AK
