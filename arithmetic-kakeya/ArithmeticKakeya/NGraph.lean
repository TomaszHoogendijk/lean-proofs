import ArithmeticKakeya.NCopies
import ArithmeticKakeya.Defs
import ArithmeticKakeya.Ineq14

/-!
# Part II §2: the copies `Y_i`, the lists `F_k` and the relations (N2), (N3)

Graph case: `Q = φ(Y, W)`. Copies `Wt i` (`i < n = m + 1`) of `Y`, independent given `(W, Q)`;
positions `a i` with `a 0 = 0` and nonzero multipliers `bt i` with `bt 0 = 1`;
`U_i = bt_i Y_i + a_i Q`, `F_k = (U_i - U_0)_{0 < i < k}`.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

namespace AK
open KT KT.FinDist

section setting
variable {α ω : Type} [DecidableEq ω] {μ : FinDist α} {W : α → ω} {Q Y : α → ℝ}
  {φ : ℝ × ω → ℝ} (hφ : ∀ x ∈ μ.s, Q x = φ (Y x, W x))
  {β : Type} {ν : FinDist β} {K : β → ℝ} {m : ℕ} {Wt : β → Fin (m+1) → ℝ} {Wn : β → ω}
  (hm : ∀ i, SameLaw ν (fun b => (Wt b i, Wn b, K b)) μ (fun a => (Y a, W a, Q a)))
  (hinv : ν.Hc Wt (fun b => (Wn b, K b)) = (m+1) * c0C μ Q Y W)
  (a bt : Fin (m+1) → ℚ) (ha0 : a 0 = 0) (hb0 : bt 0 = 1) (hbt : ∀ i, bt i ≠ 0)

/-- `U_i`. -/
def Uc (Wt : β → Fin (m+1) → ℝ) (K : β → ℝ) (a bt : Fin (m+1) → ℚ) (z : β) (i : Fin (m+1)) : ℝ :=
  (bt i : ℝ) * Wt z i + (a i : ℝ) * K z

/-- `F_k`: the differences `U_i - U_0` for `0 < i < k`, other coordinates `0`. -/
def Fk (Wt : β → Fin (m+1) → ℝ) (K : β → ℝ) (a bt : Fin (m+1) → ℚ) (k : ℕ) (z : β) :
    Fin (m+1) → ℝ :=
  fun i => if 0 < (i : ℕ) ∧ (i : ℕ) < k then Uc Wt K a bt z i - Uc Wt K a bt z 0 else 0

/-- The prefix `{i < k}`. -/
def pre (m k : ℕ) : Finset (Fin (m+1)) := Finset.univ.filter (fun i => (i : ℕ) < k)

lemma pre_card {m k : ℕ} (hk : k ≤ m + 1) : (pre m k).card = k := by
  unfold pre
  rw [Fin.card_filter_val_lt]; omega

include hφ hm in
lemma graph_copy {z : β} (hz : z ∈ ν.s) (i : Fin (m+1)) : K z = φ (Wt z i, Wn z) := by
  obtain ⟨x, hx, hxz⟩ := Finset.mem_image.1 ((hm i).mem hz)
  simp only [Prod.mk.injEq] at hxz
  obtain ⟨h1, h2, h3⟩ := hxz
  rw [← h1, ← h2, ← h3]; exact hφ x hx

include hm in
lemma copy_Hc (i : Fin (m+1)) : ν.Hc (fun z => Wt z i) (fun z => (Wn z, K z)) = c0C μ Q Y W :=
  (Hc_of_sameLaw ((hm i).comp (fun p => (p.1, (p.2.1, p.2.2))))).trans rfl

include hm hinv in
lemma Hc_pre {k : ℕ} (hk : k ≤ m + 1) :
    ν.Hc (mask (pre m k) Wt) (fun z => (Wn z, K z)) = k * c0C μ Q Y W := by
  have := Hc_mask_eq ν Wt (fun z => (Wn z, K z)) (c0C μ Q Y W) (copy_Hc hm)
    (by rw [hinv]; push_cast; ring) (pre m k)
  rw [this, pre_card hk]

/-- The common quantities: `x = I(Q;Y|W)`, `u = H(Y|W,Q)`. -/
abbrev xq (μ : FinDist α) (W : α → ω) (Q Y : α → ℝ) : ℝ := μ.Ic Q Y W

include hφ hm in
lemma HK_eq : ν.Hc K Wn = xq μ W Q Y := by
  have e1 : ν.Hc K Wn = μ.Hc Q W := Hc_of_sameLaw ((hm 0).comp (fun p => (p.2.2, p.2.1)))
  have e2 : μ.Hc Q (fun x => (W x, Y x)) = 0 :=
    μ.Hc_of_det Q _ (fun p => φ (p.2, p.1)) (fun x hx => hφ x hx)
  have := μ.Ic_eq Q Y W
  rw [e1, xq, this, e2, sub_zero]

include hφ hm hinv ha0 hb0 hbt in
/-- (A): `(Y_1, F_k)` carries `H(Q) + k·u`. -/
lemma Hc_Y1F {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m + 1) :
    ν.Hc (fun z => (Wt z 0, Fk Wt K a bt k z)) Wn = xq μ W Q Y + k * c0C μ Q Y W := by
  have hpre0 : (0 : Fin (m+1)) ∈ pre m k := by simp [pre]; omega
  have e : ν.Hc (fun z => (Wt z 0, Fk Wt K a bt k z)) Wn =
      ν.Hc (fun z => (K z, mask (pre m k) Wt z)) Wn := by
    refine ν.Hc_congr_of_det Wn
      (fun p => (p.1.2 0, fun i => if 0 < (i : ℕ) ∧ (i : ℕ) < k then
        ((bt i : ℝ) * p.1.2 i + (a i : ℝ) * p.1.1) - ((bt 0 : ℝ) * p.1.2 0 + (a 0 : ℝ) * p.1.1)
        else 0))
      (fun p => (φ (p.1.1, p.2), fun i => if (i : ℕ) < k then
        (if (i : ℕ) = 0 then p.1.1 else
          (p.1.2 i + p.1.1 - (a i : ℝ) * φ (p.1.1, p.2)) / (bt i : ℝ)) else 0))
      (fun z hz => ?_) (fun z hz => ?_)
    · simp only [mask, hpre0, if_true, Prod.mk.injEq, true_and]
      funext i
      simp only [Fk, Uc]
      split_ifs with h1 h2
      · rfl
      · exfalso; apply h2; simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · rfl
    · have hK := graph_copy hφ hm hz 0
      simp only [Prod.mk.injEq]
      refine ⟨hK, ?_⟩
      funext i
      simp only [mask, pre, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : (i : ℕ) < k
      · simp only [hi, if_true]
        by_cases hi0 : (i : ℕ) = 0
        · have : i = 0 := Fin.ext hi0
          subst this; simp
        · have hpos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
          simp only [hi0, if_false, Fk, Uc, hpos, hi, and_self, if_true, ha0, hb0]
          rw [← hK]
          push_cast
          field_simp [hbt i]
          ring
      · simp [hi]
  rw [e, ν.Hc_chain, HK_eq hφ hm, Hc_pre hm hinv hk]

/-- `h_k = H(Y_1 | F_k)`. -/
def hY (ν : FinDist β) (Wt : β → Fin (m+1) → ℝ) (K : β → ℝ) (Wn : β → ω) (a bt : Fin (m+1) → ℚ) (k : ℕ) : ℝ :=
  ν.Hc (fun z => Wt z 0) (fun z => (Wn z, Fk Wt K a bt k z))

include hφ hm hinv ha0 hb0 hbt in
lemma hk_eq {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m + 1) :
    hY ν Wt K Wn a bt k =
      xq μ W Q Y + k * c0C μ Q Y W - ν.Hc (Fk Wt K a bt k) Wn := by
  have h1 := Hc_Y1F hφ hm hinv a bt ha0 hb0 hbt hk1 hk
  have h2 := ν.Hc_chain (Fk Wt K a bt k) (fun z => Wt z 0) Wn
  rw [Hc_swap] at h2
  unfold hY; linarith

include hφ hm hinv ha0 hb0 hbt in
/-- (N2): `H(Y_1 + bQ | F_k) ≤ h_k - x + k e`. -/
lemma N2 {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m + 1) (b : ℚ) {e : ℝ} {R : ℕ}
    (he : ∀ c : ℚ, c ≠ 0 → ht c ≤ R → μ.Ic Q (fun x => Y x + (c : ℝ) * Q x) W ≤ e)
    (hb : ∀ i : Fin (m+1), (i : ℕ) < k → (a i + b) / bt i ≠ 0 ∧ ht ((a i + b) / bt i) ≤ R) :
    ν.Hc (fun z => Wt z 0 + (b : ℝ) * K z) (fun z => (Wn z, Fk Wt K a bt k z)) ≤
      hY ν Wt K Wn a bt k - xq μ W Q Y + k * e := by
  set G : β → Fin (m+1) → ℝ := fun z i => (bt i : ℝ) * Wt z i + ((a i : ℝ) + b) * K z with hG
  have hpre0 : (0 : Fin (m+1)) ∈ pre m k := by simp [pre]; omega
  have e1 : ν.Hc (fun z => (Fk Wt K a bt k z, Wt z 0 + (b : ℝ) * K z)) Wn =
      ν.Hc (mask (pre m k) G) Wn := by
    refine ν.Hc_congr_of_det Wn
      (fun p => (fun i => if 0 < (i : ℕ) ∧ (i : ℕ) < k then p.1 i - p.1 0 else 0, p.1 0))
      (fun p => fun i => if (i : ℕ) < k then (if (i : ℕ) = 0 then p.1.2 else p.1.1 i + p.1.2)
        else 0)
      (fun z _ => ?_) (fun z _ => ?_)
    · simp only [mask, hpre0, if_true, Prod.mk.injEq, hG, ha0, hb0]
      constructor
      · funext i
        simp only [Fk, Uc, ha0, hb0]
        split_ifs with h1 h2
        · push_cast; ring
        · exfalso; apply h2; simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · rfl
      · push_cast; ring
    · funext i
      simp only [mask, pre, Finset.mem_filter, Finset.mem_univ, true_and, hG]
      by_cases hi : (i : ℕ) < k
      · simp only [hi, if_true]
        by_cases hi0 : (i : ℕ) = 0
        · have : i = 0 := Fin.ext hi0
          subst this; simp [ha0, hb0]
        · have hpos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
          simp only [hi0, if_false, Fk, Uc, hpos, hi, and_self, if_true, ha0, hb0]
          push_cast; ring
      · simp [hi]
  have e2 := Hc_mask_le ν G Wn (pre m k)
  have e3 : ∀ i ∈ pre m k, ν.Hc (fun z => G z i) Wn ≤ c0C μ Q Y W + e := by
    intro i hi
    have hik : (i : ℕ) < k := by simpa [pre] using hi
    obtain ⟨hc0, hcR⟩ := hb i hik
    have l1 : ν.Hc (fun z => G z i) Wn =
        μ.Hc (fun x => (bt i : ℝ) * Y x + ((a i : ℝ) + b) * Q x) W :=
      Hc_of_sameLaw ((hm i).comp (fun p => ((bt i : ℝ) * p.1 + ((a i : ℝ) + b) * p.2.2, p.2.1)))
    have hbi : (bt i : ℝ) ≠ 0 := by exact_mod_cast hbt i
    have l2 : μ.Hc (fun x => (bt i : ℝ) * Y x + ((a i : ℝ) + b) * Q x) W =
        μ.Hc (fun x => Y x + (((a i + b) / bt i : ℚ) : ℝ) * Q x) W := by
      refine μ.Hc_congr_of_det W (fun p => (bt i : ℝ) * p.1) (fun p => p.1 / (bt i : ℝ))
        (fun x _ => ?_) (fun x _ => ?_)
      · push_cast; field_simp
      · push_cast; field_simp
    rw [l1, l2, Hc_translate]
    have := he _ hc0 hcR
    unfold ItrC; linarith
  have e4 : ∑ i ∈ pre m k, ν.Hc (fun z => G z i) Wn ≤ k * (c0C μ Q Y W + e) := by
    calc ∑ i ∈ pre m k, ν.Hc (fun z => G z i) Wn ≤ ∑ i ∈ pre m k, (c0C μ Q Y W + e) :=
          Finset.sum_le_sum e3
      _ = k * (c0C μ Q Y W + e) := by
          rw [Finset.sum_const, pre_card hk, nsmul_eq_mul]
  have e5 := ν.Hc_chain (Fk Wt K a bt k) (fun z => Wt z 0 + (b : ℝ) * K z) Wn
  have e6 := hk_eq hφ hm hinv a bt ha0 hb0 hbt hk1 hk
  linarith

/-- `V = Y_1 - a_k Q`. -/
def Vk (Wt : β → Fin (m+1) → ℝ) (K : β → ℝ) (a : Fin (m+1) → ℚ) (kk : Fin (m+1)) (z : β) : ℝ :=
  Wt z 0 - (a kk : ℝ) * K z

/-- `Z = bt_k Y_{k+1} - V`. -/
def Zk (Wt : β → Fin (m+1) → ℝ) (K : β → ℝ) (a bt : Fin (m+1) → ℚ) (kk : Fin (m+1)) (z : β) : ℝ :=
  (bt kk : ℝ) * Wt z kk - Vk Wt K a kk z

/-- `r_k`. -/
def rk (ν : FinDist β) (Wt : β → Fin (m+1) → ℝ) (K : β → ℝ) (Wn : β → ω) (a bt : Fin (m+1) → ℚ) (k : ℕ)
    (kk : Fin (m+1)) (u e : ℝ) : ℝ :=
  k * (u + e) - ν.Hc (fun z => (Vk Wt K a kk z, Fk Wt K a bt k z)) Wn

/-- `J_k = I(V ; Z | F_k)`. -/
def Jk (ν : FinDist β) (Wt : β → Fin (m+1) → ℝ) (K : β → ℝ) (Wn : β → ω) (a bt : Fin (m+1) → ℚ) (k : ℕ)
    (kk : Fin (m+1)) : ℝ :=
  ν.Ic (Vk Wt K a kk) (Zk Wt K a bt kk) (fun z => (Wn z, Fk Wt K a bt k z))

include ha0 hb0 in
/-- Adjoining `Z` to `F_k` gives `F_{k+1}`. -/
lemma Fk_succ_congr {X : β → ℝ} {k : ℕ} (kk : Fin (m+1)) (hkk : (kk : ℕ) = k) (hk1 : 1 ≤ k) :
    ν.Hc X (fun z => (Wn z, Fk Wt K a bt (k+1) z)) =
      ν.Hc X (fun z => ((Wn z, Fk Wt K a bt k z), Zk Wt K a bt kk z)) := by
  refine ν.Hc_cond_congr (fun p => (p.1.1, fun i => if i = kk then p.2 else p.1.2 i))
    (fun p => ((p.1, fun i => if i = kk then 0 else p.2 i), p.2 kk)) (fun z _ => ?_)
    (fun z _ => ?_)
  · simp only [Prod.mk.injEq, true_and]
    funext i
    simp only [Fk, Zk, Vk, Uc]
    by_cases hi : i = kk
    · subst hi; simp only [if_true, hkk]
      have : 0 < k := by omega
      simp only [this, lt_add_one, and_self, if_true, ha0, hb0]
      push_cast; ring
    · have hne : (i : ℕ) ≠ k := fun h => hi (Fin.ext (by omega))
      simp only [hi, if_false]
      simp only [show (0 < (i : ℕ) ∧ (i : ℕ) < k + 1) ↔ (0 < (i : ℕ) ∧ (i : ℕ) < k) by omega]
  · simp only [Prod.mk.injEq, true_and]
    refine ⟨?_, ?_⟩
    · funext i
      simp only [Fk]
      by_cases hi : i = kk
      · subst hi; simp [hkk]
      · have hne : (i : ℕ) ≠ k := fun h => hi (Fin.ext (by omega))
        simp only [hi, if_false]
        simp only [show (0 < (i : ℕ) ∧ (i : ℕ) < k + 1) ↔ (0 < (i : ℕ) ∧ (i : ℕ) < k) by omega]
    · simp only [Fk, Zk, Vk, Uc, hkk]
      have : 0 < k := by omega
      simp only [this, lt_add_one, and_self, if_true, ha0, hb0]
      push_cast; ring

include hφ hm hinv ha0 hb0 hbt in
/-- (N3), one step: `h_{k+1} = h_k - x + k e - r_k - J_k`. -/
lemma N3_step {k : ℕ} (hk1 : 1 ≤ k) (kk : Fin (m+1)) (hkk : (kk : ℕ) = k) (e : ℝ) :
    hY ν Wt K Wn a bt (k+1) = hY ν Wt K Wn a bt k - xq μ W Q Y + k * e -
      rk ν Wt K Wn a bt k kk (c0C μ Q Y W) e - Jk ν Wt K Wn a bt k kk := by
  have hk : k ≤ m + 1 := by have := kk.isLt; omega
  have s1 : hY ν Wt K Wn a bt (k+1) =
      ν.Hc (fun z => Wt z 0) (fun z => ((Wn z, Fk Wt K a bt k z), Zk Wt K a bt kk z)) :=
    Fk_succ_congr a bt ha0 hb0 kk hkk hk1
  have hbk : (bt kk : ℝ) ≠ 0 := by exact_mod_cast hbt kk
  have s2 : ν.Hc (fun z => Wt z 0) (fun z => ((Wn z, Fk Wt K a bt k z), Zk Wt K a bt kk z)) =
      ν.Hc (Vk Wt K a kk) (fun z => ((Wn z, Fk Wt K a bt k z), Zk Wt K a bt kk z)) := by
    refine ν.Hc_congr_of_det _
      (fun p => p.1 + (a kk : ℝ) * φ ((p.1 + p.2.2) / (bt kk : ℝ), p.2.1.1))
      (fun p => p.1 - (a kk : ℝ) * φ (p.1, p.2.1.1)) (fun z hz => ?_) (fun z hz => ?_)
    · have := graph_copy hφ hm hz kk
      simp only [Zk, Vk]
      rw [show (Wt z 0 - (a kk : ℝ) * K z + ((bt kk : ℝ) * Wt z kk - (Wt z 0 - (a kk : ℝ) * K z)))
        / (bt kk : ℝ) = Wt z kk by field_simp; ring, ← this]
      ring
    · have := graph_copy hφ hm hz 0
      simp only [Vk]; rw [← this]
  have s3 := ν.Ic_eq (Vk Wt K a kk) (Zk Wt K a bt kk) (fun z => (Wn z, Fk Wt K a bt k z))
  have s4 := ν.Hc_chain (Fk Wt K a bt k) (Vk Wt K a kk) Wn
  rw [Hc_swap] at s4
  have s5 := hk_eq hφ hm hinv a bt ha0 hb0 hbt hk1 hk
  rw [s1, s2]
  unfold rk Jk
  linarith

include hφ hm hinv ha0 hb0 hbt in
/-- `r_k ≥ 0`. -/
lemma rk_nonneg {k : ℕ} (hk1 : 1 ≤ k) (kk : Fin (m+1)) (hkk : (kk : ℕ) = k) {e : ℝ} {R : ℕ}
    (he : ∀ c : ℚ, c ≠ 0 → ht c ≤ R → μ.Ic Q (fun x => Y x + (c : ℝ) * Q x) W ≤ e)
    (hb : ∀ i : Fin (m+1), (i : ℕ) < k → (a i - a kk) / bt i ≠ 0 ∧ ht ((a i - a kk) / bt i) ≤ R) :
    0 ≤ rk ν Wt K Wn a bt k kk (c0C μ Q Y W) e := by
  have hk : k ≤ m + 1 := by have := kk.isLt; omega
  have h1 := N2 hφ hm hinv a bt ha0 hb0 hbt hk1 hk (-(a kk)) he (fun i hi => by
    rw [← sub_eq_add_neg]; exact hb i hi)
  have h2 : ν.Hc (fun z => Wt z 0 + ((-(a kk) : ℚ) : ℝ) * K z)
      (fun z => (Wn z, Fk Wt K a bt k z)) = ν.Hc (Vk Wt K a kk) (fun z => (Wn z, Fk Wt K a bt k z)) :=
    ν.Hc_congr (fun z _ => by simp [Vk]; ring) (fun _ _ => rfl)
  have s4 := ν.Hc_chain (Fk Wt K a bt k) (Vk Wt K a kk) Wn
  rw [Hc_swap] at s4
  have s5 := hk_eq hφ hm hinv a bt ha0 hb0 hbt hk1 hk
  unfold rk
  linarith

include ha0 hb0 in
lemma Fk_succ_pt {k : ℕ} (kk : Fin (m+1)) (hkk : (kk : ℕ) = k) (hk1 : 1 ≤ k) (z : β) :
    Fk Wt K a bt (k+1) z = fun i => if i = kk then Zk Wt K a bt kk z else Fk Wt K a bt k z i := by
  funext i
  by_cases hi : i = kk
  · subst hi
    have : 0 < k := by omega
    simp only [Fk, Zk, Vk, Uc, if_true, hkk, this, lt_add_one, and_self, ha0, hb0]
    push_cast; ring
  · have hne : (i : ℕ) ≠ k := fun h => hi (Fin.ext (by omega))
    simp only [hi, if_false, Fk]
    simp only [show (0 < (i : ℕ) ∧ (i : ℕ) < k + 1) ↔ (0 < (i : ℕ) ∧ (i : ℕ) < k) by omega]

lemma Fk_pred_pt {k : ℕ} (kk : Fin (m+1)) (hkk : (kk : ℕ) = k) (z : β) :
    Fk Wt K a bt k z = fun i => if i = kk then 0 else Fk Wt K a bt (k+1) z i := by
  funext i
  by_cases hi : i = kk
  · subst hi; simp [Fk, hkk]
  · have hne : (i : ℕ) ≠ k := fun h => hi (Fin.ext (by omega))
    simp only [hi, if_false, Fk]
    simp only [show (0 < (i : ℕ) ∧ (i : ℕ) < k + 1) ↔ (0 < (i : ℕ) ∧ (i : ℕ) < k) by omega]

include hφ hm hinv ha0 hb0 hbt in
/-- The terminal comparison: row 0 on the outer graph `(V, Y_1)` and the inner graph `(Q, V)`. -/
lemma terminal (hm1 : 1 ≤ m) (haL : a (Fin.last m) = 1) {n0 : ℕ} {f g : ℝ} (hR : Row0 n0 f g)
    {e : ℝ} {R : ℕ}
    (he : ∀ c : ℚ, c ≠ 0 → ht c ≤ R → μ.Ic Q (fun x => Y x + (c : ℝ) * Q x) W ≤ e)
    (hout : ∀ t : ℚ, ht t ≤ AK.Q n0 (m+2) → t ≠ -1 → ∀ i : Fin (m+1), (i : ℕ) < m →
      ht ((a i + -(1 / (1 + t))) / bt i) ≤ R)
    (hin : ∀ t : ℚ, ht t ≤ AK.Q n0 (m+2) → t ≠ 0 → ∀ i : Fin (m+1),
      ht ((a i + (1 / t - 1)) / bt i) ≤ R) :
    xq μ W Q Y - m * e - Jk ν Wt K Wn a bt m (Fin.last m) ≤
      f * (hY ν Wt K Wn a bt (m+1) - xq μ W Q Y + ((m+1 : ℕ) : ℝ) * e) -
        g * hY ν Wt K Wn a bt (m+1) := by
  set L := Fin.last m with hL
  have hLm : (L : ℕ) = m := by simp [hL]
  set V := Vk Wt K a L with hVdef
  set Z := Zk Wt K a bt L with hZdef
  set F0 := Fk Wt K a bt m with hF0
  set F1 := Fk Wt K a bt (m+1) with hF1
  set key : β → (ω × (Fin (m+1) → ℝ)) × ℝ := fun z => ((Wn z, F0 z), V z) with hkey
  set π := glue ν ν key key (fun _ => rfl) with hπ
  have hsupp : ∀ ζ ∈ π.s, ζ.1 ∈ ν.s ∧ ζ.2 ∈ ν.s ∧ Wn ζ.1 = Wn ζ.2 ∧ F0 ζ.1 = F0 ζ.2 ∧
      V ζ.1 = V ζ.2 := by
    intro ζ hζ
    have h1 := glue_mem (hfg := fun _ => rfl) hζ
    have h2 := glue_key (hfg := fun _ => rfl) hζ
    simp only [hkey, Prod.mk.injEq] at h2
    exact ⟨h1.1, h1.2, h2.1.1, h2.1.2, h2.2⟩
  have hVeq : ∀ z, V z = Wt z 0 - K z := by intro z; simp [hVdef, Vk, haL]
  have hV : ∀ z ∈ ν.s, V z = Wt z 0 - φ (Wt z 0, Wn z) := by
    intro z hz; rw [hVeq, graph_copy hφ hm hz 0]
  have hbL : (bt L : ℝ) ≠ 0 := by exact_mod_cast hbt L
  have hZ : ∀ z, F1 z L = Z z := by
    intro z; rw [hF1, Fk_succ_pt a bt ha0 hb0 L hLm hm1 z]; simp [hZdef]
  have hKin : ∀ z ∈ ν.s, K z = φ ((F1 z L + V z) / (bt L : ℝ), Wn z) := by
    intro z hz
    rw [hZ z, hZdef]; simp only [Zk]
    rw [show ((bt L : ℝ) * Wt z L - Vk Wt K a L z + V z) / (bt L : ℝ) = Wt z L by
      rw [hVdef]; field_simp; ring]
    exact graph_copy hφ hm hz L
  -- the two exception lists
  set Jout : Finset ℚ := insert (-1) ((Finset.univ.filter (fun i : Fin (m+1) => a i ≠ 0)).image
    (fun i => 1 / a i - 1)) with hJout
  set Jin : Finset ℚ := insert 0 ((Finset.univ.filter (fun i : Fin (m+1) => a i ≠ 1)).image
    (fun i => 1 / (1 - a i))) with hJin
  have hcard : ∀ (c : ℚ) (p : Fin (m+1) → Prop) [DecidablePred p] (h : Fin (m+1) → ℚ),
      (insert c ((Finset.univ.filter p).image h)).card ≤ m + 2 := by
    intro c p _ h
    calc _ ≤ ((Finset.univ.filter p).image h).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.univ.filter p).card + 1 := by gcongr; exact Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin (m+1))).card + 1 := by gcongr; exact Finset.filter_subset _ _
      _ = m + 2 := by simp
  -- outer graph
  have hG1 : IsGraph π (fun ζ => (Wn ζ.1, F1 ζ.1)) (fun ζ => V ζ.1) (fun ζ => Wt ζ.2 0) := by
    refine ⟨fun p => p.1 - φ (p.1, p.2.1), fun ζ hζ => ?_⟩
    obtain ⟨_, h2, hw, _, hv⟩ := hsupp ζ hζ
    simp only; rw [hv, hV _ h2, hw]
  have hC1 : Cap π (fun ζ => (Wn ζ.1, F1 ζ.1)) (fun ζ => V ζ.1) (fun ζ => Wt ζ.2 0)
      (AK.Q n0 (m+2)) (m+2) (hY ν Wt K Wn a bt m - xq μ W Q Y + (m : ℝ) * e) := by
    refine ⟨Jout, hcard _ _ _, fun t htQ hJ => ?_⟩
    rw [mem_Qset] at htQ
    simp only [hJout, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, not_or, not_exists, not_and] at hJ
    obtain ⟨ht1, hti⟩ := hJ
    have h1t : (1 + t) ≠ 0 := fun h => ht1 (by linarith)
    have h1t' : (1 + (t : ℝ)) ≠ 0 := by exact_mod_cast h1t
    have s1 : π.Hc (Pt (fun ζ => V ζ.1) (fun ζ => Wt ζ.2 0) t) (fun ζ => (Wn ζ.1, F1 ζ.1)) ≤
        π.Hc (fun ζ => V ζ.2 + (t : ℝ) * Wt ζ.2 0) (fun ζ => (Wn ζ.2, F0 ζ.2)) := by
      rw [π.Hc_congr (X' := fun ζ => V ζ.2 + (t : ℝ) * Wt ζ.2 0) (W' := fun ζ => (Wn ζ.1, F1 ζ.1))
        (fun ζ hζ => by simp only [Pt]; rw [(hsupp ζ hζ).2.2.2.2]) (fun _ _ => rfl)]
      refine π.Hc_anti (fun p => (p.1, fun i => if i = L then 0 else p.2 i)) (fun ζ hζ => ?_)
      obtain ⟨_, _, hw, hf, _⟩ := hsupp ζ hζ
      simp only [Prod.mk.injEq]
      refine ⟨hw.symm, ?_⟩
      rw [← hf, hF0, Fk_pred_pt a bt L hLm]
    have s2 : π.Hc (fun ζ => V ζ.2 + (t : ℝ) * Wt ζ.2 0) (fun ζ => (Wn ζ.2, F0 ζ.2)) =
        ν.Hc (fun z => V z + (t : ℝ) * Wt z 0) (fun z => (Wn z, F0 z)) :=
      Hc_of_sameLaw (sameLaw_glue_snd (hfg := fun _ => rfl)
        (fun z => (V z + (t : ℝ) * Wt z 0, (Wn z, F0 z))))
    have s3 : ν.Hc (fun z => V z + (t : ℝ) * Wt z 0) (fun z => (Wn z, F0 z)) =
        ν.Hc (fun z => Wt z 0 + ((-(1 / (1 + t)) : ℚ) : ℝ) * K z) (fun z => (Wn z, F0 z)) := by
      refine ν.Hc_congr_of_det _ (fun p => (1 + (t : ℝ)) * p.1) (fun p => p.1 / (1 + (t : ℝ)))
        (fun z _ => ?_) (fun z _ => ?_)
      · rw [hVeq]; push_cast; field_simp; ring
      · rw [hVeq]; push_cast; field_simp; ring
    have s4 := N2 hφ hm hinv a bt ha0 hb0 hbt hm1 (by omega) (-(1 / (1 + t))) he (fun i hi => by
      refine ⟨div_ne_zero ?_ (hbt i), hout t htQ ht1 i hi⟩
      intro h0
      by_cases hai : a i = 0
      · rw [hai, zero_add, neg_eq_zero] at h0
        exact one_div_ne_zero h1t h0
      · apply hti i hai
        have : a i = 1 / (1 + t) := by linarith
        rw [this]; field_simp; ring)
    rw [← hF0] at s4
    linarith
  -- inner graph
  have hG2 : IsGraph ν (fun z => (Wn z, F1 z)) K V :=
    ⟨fun p => φ ((p.2.2 L + p.1) / (bt L : ℝ), p.2.1), fun z hz => hKin z hz⟩
  have hC2 : Cap ν (fun z => (Wn z, F1 z)) K V (AK.Q n0 (m+2)) (m+2)
      (hY ν Wt K Wn a bt (m+1) - xq μ W Q Y + ((m+1 : ℕ) : ℝ) * e) := by
    refine ⟨Jin, hcard _ _ _, fun t htQ hJ => ?_⟩
    rw [mem_Qset] at htQ
    simp only [hJin, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, not_or, not_exists, not_and] at hJ
    obtain ⟨ht0, hti⟩ := hJ
    have ht0' : (t : ℝ) ≠ 0 := by exact_mod_cast ht0
    have s3 : ν.Hc (Pt K V t) (fun z => (Wn z, F1 z)) =
        ν.Hc (fun z => Wt z 0 + (((1 / t - 1) : ℚ) : ℝ) * K z) (fun z => (Wn z, F1 z)) := by
      refine ν.Hc_congr_of_det _ (fun p => (t : ℝ) * p.1) (fun p => p.1 / (t : ℝ))
        (fun z _ => ?_) (fun z _ => ?_)
      · simp only [Pt]; rw [hVeq]; push_cast; field_simp; ring
      · simp only [Pt]; rw [hVeq]; push_cast; field_simp; ring
    have s4 := N2 hφ hm hinv a bt ha0 hb0 hbt (by omega) le_rfl (1 / t - 1) he (fun i _ => by
      refine ⟨div_ne_zero ?_ (hbt i), hin t htQ ht0 i⟩
      intro h0
      by_cases hai : a i = 1
      · rw [hai] at h0
        have : 1 / t = 0 := by linarith
        exact one_div_ne_zero ht0 this
      · apply hti i hai
        have : 1 / t = 1 - a i := by linarith
        rw [← this]; field_simp)
    rw [← hF1] at s4
    rw [s3]; exact s4
  have hSL : SameLaw π (fun ζ => ((Wn ζ.1, F1 ζ.1), V ζ.1)) ν
      (fun z => ((Wn z, F1 z), (1 : ℝ) * V z + (fun _ => (0 : ℝ)) (Wn z, F1 z))) :=
    (sameLaw_glue_fst (hfg := fun _ => rfl) (fun z => ((Wn z, F1 z), V z))).congr_right
      (fun y _ => by simp)
  have hrow := hR π (fun ζ => (Wn ζ.1, F1 ζ.1)) (fun ζ => V ζ.1) (fun ζ => Wt ζ.2 0) ν
    (fun z => (Wn z, F1 z)) K V (m+2) _ _ 1 (fun _ => 0) hG1 hC1 hG2 hC2 one_ne_zero hSL
  -- the outer direction entropy is `h_m - J`
  have o1 : π.Hc (fun ζ => Wt ζ.2 0) (fun ζ => (Wn ζ.1, F1 ζ.1)) =
      π.Hc (fun ζ => (V ζ.1, Wt ζ.2 0)) (fun ζ => (Wn ζ.1, F1 ζ.1)) := by
    refine π.Hc_congr_of_det _ (fun p => p.1.2) (fun p => (p.1 - φ (p.1, p.2.1), p.1))
      (fun _ _ => rfl) (fun ζ hζ => ?_)
    obtain ⟨_, h2, hw, _, hv⟩ := hsupp ζ hζ
    simp only [Prod.mk.injEq, and_true]; rw [hv, hV _ h2, hw]
  have o2 := π.Hc_chain (fun ζ => V ζ.1) (fun ζ => Wt ζ.2 0) (fun ζ => (Wn ζ.1, F1 ζ.1))
  have o3 : π.Hc (fun ζ => V ζ.1) (fun ζ => (Wn ζ.1, F1 ζ.1)) =
      ν.Hc V (fun z => ((Wn z, F0 z), Z z)) := by
    rw [Hc_of_sameLaw (sameLaw_glue_fst (hfg := fun _ => rfl) (fun z => (V z, (Wn z, F1 z))))]
    exact Fk_succ_congr a bt ha0 hb0 L hLm hm1
  have o4 : π.Hc (fun ζ => Wt ζ.2 0) (fun ζ => ((Wn ζ.1, F1 ζ.1), V ζ.1)) =
      π.Hc (fun ζ => Wt ζ.2 0) (fun ζ => (key ζ.1, Z ζ.1)) := by
    refine π.Hc_cond_congr (fun p => ((p.1.1.1, fun i => if i = L then p.2 else p.1.1.2 i), p.1.2))
      (fun p => (((p.1.1, fun i => if i = L then 0 else p.1.2 i), p.2), p.1.2 L))
      (fun ζ _ => ?_) (fun ζ _ => ?_)
    · simp only [hkey, Prod.mk.injEq, true_and, and_true]
      rw [hF1, Fk_succ_pt a bt ha0 hb0 L hLm hm1]
    · simp only [hkey, Prod.mk.injEq, true_and, and_true]
      refine ⟨?_, (hZ _).symm⟩
      rw [hF0, Fk_pred_pt a bt L hLm]
  have o5 : π.Hc (fun ζ => Wt ζ.2 0) (fun ζ => (key ζ.1, Z ζ.1)) =
      π.Hc (fun ζ => Wt ζ.2 0) (fun ζ => key ζ.1) :=
    glue_markov2 (hfg := fun _ => rfl) (fun z => Z z) (fun z => Wt z 0)
  have o6 : π.Hc (fun ζ => Wt ζ.2 0) (fun ζ => key ζ.1) = ν.Hc (fun z => Wt z 0) key := by
    rw [π.Hc_cond_congr (W' := fun ζ => key ζ.2) id id
      (fun ζ hζ => by
        obtain ⟨_, _, hw, hf, hv⟩ := hsupp ζ hζ
        simp only [hkey, id, hw, hf, hv]) (fun ζ hζ => by
        obtain ⟨_, _, hw, hf, hv⟩ := hsupp ζ hζ
        simp only [hkey, id, hw, hf, hv])]
    exact Hc_of_sameLaw (sameLaw_glue_snd (hfg := fun _ => rfl) (fun z => (Wt z 0, key z)))
  -- `H(Y_1 | F, V) = h_m - H(V | F)`
  have o7 : ν.Hc (fun z => (Wt z 0, V z)) (fun z => (Wn z, F0 z)) =
      hY ν Wt K Wn a bt m := by
    unfold hY
    refine ν.Hc_congr_of_det _ (fun p => (p.1, p.1 - φ (p.1, p.2.1))) (fun p => p.1.1)
      (fun z hz => ?_) (fun _ _ => rfl)
    simp only [Prod.mk.injEq, true_and]; exact hV z hz
  have o8 := ν.Hc_chain (fun z => Wt z 0) V (fun z => (Wn z, F0 z))
  have o9 : ν.Hc (fun z => (Wt z 0, V z)) (fun z => (Wn z, F0 z)) =
      ν.Hc (fun z => (V z, Wt z 0)) (fun z => (Wn z, F0 z)) :=
    ν.Hc_congr_of_det _ (fun p => p.1.swap) (fun p => p.1.swap) (fun _ _ => rfl) (fun _ _ => rfl)
  have o10 := ν.Hc_chain V (fun z => Wt z 0) (fun z => (Wn z, F0 z))
  have o11 : ν.Hc (fun z => Wt z 0) (fun z => ((Wn z, F0 z), V z)) = ν.Hc (fun z => Wt z 0) key :=
    rfl
  have oJ : Jk ν Wt K Wn a bt m L = ν.Hc V (fun z => (Wn z, F0 z)) -
      ν.Hc V (fun z => ((Wn z, F0 z), Z z)) := by
    unfold Jk; exact ν.Ic_eq _ _ _
  -- the inner direction entropy is `h_{m+1}`
  have i1 : ν.Hc V (fun z => (Wn z, F1 z)) = hY ν Wt K Wn a bt (m+1) := by
    unfold hY
    refine ν.Hc_congr_of_det _ (fun p => p.1 - φ (p.1, p.2.1))
      (fun p => p.1 + φ ((p.2.2 L + p.1) / (bt L : ℝ), p.2.1)) (fun z hz => hV z hz)
      (fun z hz => ?_)
    simp only; rw [← hKin z hz, hVeq]; ring
  rw [← o4.trans (o5.trans o6)] at o11
  rw [o1, o2, o3, o11, i1] at hrow
  linarith

/-- `s_j = r_j + J_j`. -/
def sN (ν : FinDist β) (Wt : β → Fin (m+1) → ℝ) (K : β → ℝ) (Wn : β → ω) (a bt : Fin (m+1) → ℚ)
    (u e : ℝ) (j : ℕ) : ℝ :=
  if h : j < m + 1 then rk ν Wt K Wn a bt j ⟨j, h⟩ u e + Jk ν Wt K Wn a bt j ⟨j, h⟩ else 0

include hφ hm hinv ha0 hb0 hbt in
lemma hY_one : hY ν Wt K Wn a bt 1 = xq μ W Q Y + c0C μ Q Y W := by
  have h := hk_eq hφ hm hinv a bt ha0 hb0 hbt le_rfl (by omega)
  have h0 : ν.Hc (Fk Wt K a bt 1) Wn = 0 :=
    ν.Hc_of_det _ _ (fun _ => fun _ => 0) (fun z _ => by funext i; simp [Fk]; omega)
  rw [h, h0]; push_cast; ring

include hφ hm hinv ha0 hb0 hbt in
/-- (N3), closed form: `h_{k+1} = y - k x + T_{k+1} e - S_k`. -/
lemma hY_closed (e : ℝ) : ∀ k : ℕ, k ≤ m →
    hY ν Wt K Wn a bt (k+1) = xq μ W Q Y + c0C μ Q Y W - k * xq μ W Q Y +
      ((k * (k+1) / 2 : ℝ)) * e - ∑ i ∈ Finset.range k, sN ν Wt K Wn a bt (c0C μ Q Y W) e (i+1)
  | 0, _ => by rw [hY_one hφ hm hinv a bt ha0 hb0 hbt]; simp
  | k+1, hk => by
    have ih := hY_closed e k (by omega)
    have hlt : k + 1 < m + 1 := by omega
    have st := N3_step hφ hm hinv a bt ha0 hb0 hbt (k := k+1) (by omega) ⟨k+1, hlt⟩ rfl e
    rw [st, ih, Finset.sum_range_succ]
    simp only [sN, hlt, dif_pos]
    push_cast; ring

include hφ hm hinv ha0 hb0 hbt in
/-- (N4): `u + L_n e - K_n x ≥ S_{n-2} + r_{n-1} + (1-δ) J_{n-1}`, written without division. -/
lemma N4 (hm1 : 1 ≤ m) (haL : a (Fin.last m) = 1) {n0 : ℕ} {f g : ℝ} (hR : Row0 n0 f g)
    {e : ℝ} {R : ℕ}
    (he : ∀ c : ℚ, c ≠ 0 → ht c ≤ R → μ.Ic Q (fun x => Y x + (c : ℝ) * Q x) W ≤ e)
    (hout : ∀ t : ℚ, ht t ≤ AK.Q n0 (m+2) → t ≠ -1 → ∀ i : Fin (m+1), (i : ℕ) < m →
      ht ((a i + -(1 / (1 + t))) / bt i) ≤ R)
    (hin : ∀ t : ℚ, ht t ≤ AK.Q n0 (m+2) → t ≠ 0 → ∀ i : Fin (m+1),
      ht ((a i + (1 / t - 1)) / bt i) ≤ R) :
    (f - g) * (∑ i ∈ Finset.range (m - 1), sN ν Wt K Wn a bt (c0C μ Q Y W) e (i+1) +
        rk ν Wt K Wn a bt m (Fin.last m) (c0C μ Q Y W) e) +
      (f - g - 1) * Jk ν Wt K Wn a bt m (Fin.last m) ≤
    (f - g) * c0C μ Q Y W + ((f - g) * (m * (m+1) / 2) + (m+1) * (f+1) - 1) * e -
      ((f - g) * (m - 1) + (f + 1)) * xq μ W Q Y := by
  have T := terminal hφ hm hinv a bt ha0 hb0 hbt hm1 haL hR he hout hin
  have C := hY_closed hφ hm hinv a bt ha0 hb0 hbt e m le_rfl
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ] at C
  have hs : sN ν Wt K Wn a bt (c0C μ Q Y W) e (m' + 1) =
      rk ν Wt K Wn a bt (m'+1) (Fin.last (m'+1)) (c0C μ Q Y W) e +
        Jk ν Wt K Wn a bt (m'+1) (Fin.last (m'+1)) := by
    simp only [sN, show m' + 1 < m' + 1 + 1 by omega, dif_pos]; rfl
  rw [hs] at C
  simp only [Nat.add_sub_cancel]
  rw [C] at T
  push_cast at T ⊢
  nlinarith [T]

end setting

/-! ### The basic positions and (N1) for graphs -/

/-- Positions `a_1 = 0`, `a_n = 1`, `a_i = i` (0-based: `0`, `i+1`, last `1`). -/
def aN (m : ℕ) (i : Fin (m+1)) : ℕ := if (i : ℕ) = 0 then 0 else if (i : ℕ) = m then 1 else i + 1

lemma aN_le (m : ℕ) (i : Fin (m+1)) : aN m i ≤ m + 1 := by
  have := i.isLt; unfold aN; split_ifs <;> omega

lemma aN_inj {m : ℕ} {i k : Fin (m+1)} (h : aN m i = aN m k) : i = k := by
  have := i.isLt; have := k.isLt
  apply Fin.ext; unfold aN at h; split_ifs at h <;> omega

lemma ht_one : ht 1 = 1 := by simp [ht]

lemma ht_natCast_le (n : ℕ) : ht (n : ℚ) ≤ n + 1 := by
  have := ht_intCast (n : ℤ); simp only [Int.cast_natCast, Int.natAbs_natCast] at this
  rw [this]; omega

lemma ht_aN (m : ℕ) (i : Fin (m+1)) : ht (aN m i : ℚ) ≤ m + 2 :=
  (ht_natCast_le _).trans (by have := aN_le m i; omega)

/-- (N1) for graphs, from row 0 at any level: `K_n x ≤ u + L_n e`, without division
(`n = m + 1` samples). -/
theorem graph_N1 {n0 : ℕ} {f g : ℝ} (hR : Row0 n0 f g) (hfg : 1 ≤ f - g) {m : ℕ} (hm1 : 1 ≤ m)
    {α ω : Type} [DecidableEq ω] (μ : FinDist α) (W : α → ω) (Q Y : α → ℝ)
    (φ : ℝ × ω → ℝ) (hφ : ∀ x ∈ μ.s, Q x = φ (Y x, W x)) {e : ℝ} {R : ℕ}
    (he : ∀ c : ℚ, c ≠ 0 → ht c ≤ R → μ.Ic Q (fun x => Y x + (c : ℝ) * Q x) W ≤ e)
    (hR1 : 4 * (m + 2) * AK.Q n0 (m+2) ≤ R) (hR2 : 2 * ((m + 2) * (m + 2)) ≤ R) :
    ((f - g) * (m - 1) + (f + 1)) * μ.Ic Q Y W ≤
      (f - g) * c0C μ Q Y W + ((f - g) * (m * (m+1) / 2) + (m+1) * (f+1) - 1) * e := by
  obtain ⟨β, ν, K, Wt, Wn, hm, hinv⟩ := copies_exist μ Q Y W m
  set a : Fin (m+1) → ℚ := fun i => (aN m i : ℚ) with ha
  set bt : Fin (m+1) → ℚ := fun _ => 1 with hbt
  have ha0 : a 0 = 0 := by simp [ha, aN]
  have hb0 : bt 0 = 1 := rfl
  have hbt' : ∀ i, bt i ≠ 0 := fun _ => one_ne_zero
  have haL : a (Fin.last m) = 1 := by
    simp only [ha, aN, Fin.val_last]; rw [if_neg (by omega)]; simp
  have hP := AK.Q_pos n0 (m+2)
  have key := N4 hφ hm hinv a bt ha0 hb0 hbt' hm1 haL hR he
    (fun t htQ _ i _ => by
      simp only [hbt, div_one]
      calc ht (a i + -(1 / (1 + t))) ≤ 2 * (ht (a i) * ht (-(1 / (1 + t)))) := ht_add _ _
        _ ≤ 2 * ((m + 2) * (2 * AK.Q n0 (m+2))) := by
          gcongr
          · exact ht_aN m i
          · rw [ht_neg, one_div]
            refine (ht_inv _).trans ((ht_add _ _).trans ?_)
            rw [ht_one, one_mul]; omega
        _ ≤ R := by nlinarith)
    (fun t htQ _ i => by
      simp only [hbt, div_one]
      calc ht (a i + (1 / t - 1)) ≤ 2 * (ht (a i) * ht (1 / t - 1)) := ht_add _ _
        _ ≤ 2 * ((m + 2) * (2 * AK.Q n0 (m+2))) := by
          gcongr
          · exact ht_aN m i
          · refine (ht_sub _ _).trans ?_
            rw [ht_one, mul_one, one_div]
            have := ht_inv t; omega
        _ ≤ R := by nlinarith)
  have hs : ∀ j ∈ Finset.range (m - 1), 0 ≤ sN ν Wt K Wn a bt (c0C μ Q Y W) e (j+1) := by
    intro j hj
    have hj' : j + 1 < m + 1 := by simp at hj; omega
    simp only [sN, hj', dif_pos]
    refine add_nonneg ?_ (ν.Ic_nonneg _ _ _)
    refine rk_nonneg hφ hm hinv a bt ha0 hb0 hbt' (k := j+1) (by omega) ⟨j+1, hj'⟩ rfl he (fun i hi => ?_)
    simp only [hbt, div_one, ha]
    refine ⟨sub_ne_zero.2 (fun h => ?_), ?_⟩
    · have := aN_inj (Nat.cast_injective h)
      rw [this] at hi; simp at hi
    · refine (ht_sub _ _).trans ?_
      have h1 := ht_aN m i; have h2 := ht_aN m ⟨j+1, hj'⟩
      calc 2 * (ht (aN m i : ℚ) * ht (aN m ⟨j+1, hj'⟩ : ℚ)) ≤ 2 * ((m+2) * (m+2)) := by gcongr
        _ ≤ R := hR2
  have hr : 0 ≤ rk ν Wt K Wn a bt m (Fin.last m) (c0C μ Q Y W) e := by
    refine rk_nonneg hφ hm hinv a bt ha0 hb0 hbt' hm1 (Fin.last m) (by simp) he (fun i hi => ?_)
    simp only [hbt, div_one, ha]
    refine ⟨sub_ne_zero.2 (fun h => ?_), ?_⟩
    · have := aN_inj (Nat.cast_injective h)
      rw [this] at hi; simp at hi
    · refine (ht_sub _ _).trans ?_
      have h1 := ht_aN m i; have h2 := ht_aN m (Fin.last m)
      calc 2 * (ht (aN m i : ℚ) * ht (aN m (Fin.last m) : ℚ)) ≤ 2 * ((m+2) * (m+2)) := by gcongr
        _ ≤ R := hR2
  have hJ := ν.Ic_nonneg (Vk Wt K a (Fin.last m)) (Zk Wt K a bt (Fin.last m))
    (fun z => (Wn z, Fk Wt K a bt m z))
  have hsum := Finset.sum_nonneg hs
  have : 0 ≤ (f - g) * (∑ i ∈ Finset.range (m - 1), sN ν Wt K Wn a bt (c0C μ Q Y W) e (i+1) +
        rk ν Wt K Wn a bt m (Fin.last m) (c0C μ Q Y W) e) +
      (f - g - 1) * Jk ν Wt K Wn a bt m (Fin.last m) := by
    unfold Jk
    have : 0 ≤ f - g - 1 := by linarith
    positivity
  unfold xq at key
  linarith

end AK
