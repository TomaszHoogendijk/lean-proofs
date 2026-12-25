import ArithmeticKakeya.NLift

/-!
# Part II §4: the bounds (N5) and (N6) on the copies, for general multipliers
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace AK
open KT KT.FinDist

lemma Ic_smul_left {Ω β ω : Type*} [DecidableEq β] [DecidableEq ω] (ν : FinDist Ω)
    (X : Ω → ℝ) (Y : Ω → β) (W : Ω → ω) {s : ℝ} (hs : s ≠ 0) :
    ν.Ic (fun z => s * X z) Y W = ν.Ic X Y W := by
  rw [ν.Ic_eq, ν.Ic_eq,
    ν.Hc_congr_of_det (X := fun z => s * X z) (Y := X) W (fun p => s * p.1) (fun p => p.1 / s)
      (fun _ _ => rfl) (fun _ _ => by field_simp),
    ν.Hc_congr_of_det (X := fun z => s * X z) (Y := X) _ (fun p => s * p.1) (fun p => p.1 / s)
      (fun _ _ => rfl) (fun _ _ => by field_simp)]

lemma Ic_smul_right {Ω β ω : Type*} [DecidableEq β] [DecidableEq ω] (ν : FinDist Ω)
    (X : Ω → β) (Y : Ω → ℝ) (W : Ω → ω) {s : ℝ} (hs : s ≠ 0) :
    ν.Ic X (fun z => s * Y z) W = ν.Ic X Y W := by
  rw [ν.Ic_comm, Ic_smul_left ν Y X W hs, ν.Ic_comm]

section setting
variable {α ω : Type} [DecidableEq ω] {μ : FinDist α} {W : α → ω} {Q Y : α → ℝ}
  {φ : ℝ × ω → ℝ} (hφ : ∀ x ∈ μ.s, Q x = φ (Y x, W x))
  {β : Type} {ν : FinDist β} {K : β → ℝ} {m : ℕ} {Wt : β → Fin (m+1) → ℝ} {Wn : β → ω}
  (hm : ∀ i, SameLaw ν (fun b => (Wt b i, Wn b, K b)) μ (fun a => (Y a, W a, Q a)))
  (hinv : ν.Hc Wt (fun b => (Wn b, K b)) = (m+1) * c0C μ Q Y W)
  (a bt : Fin (m+1) → ℚ) (ha0 : a 0 = 0) (hb0 : bt 0 = 1) (hbt : ∀ i, bt i ≠ 0)

include hm hinv in
/-- A fresh copy is independent of the earlier ones given `(W, Q)`. -/
lemma Hc_fresh {k : ℕ} (kk : Fin (m+1)) (hkk : (kk : ℕ) = k) :
    ν.Hc (fun z => Wt z kk) (fun z => ((Wn z, K z), mask (pre m k) Wt z)) = c0C μ Q Y W := by
  have hk : k + 1 ≤ m + 1 := by have := kk.isLt; omega
  have h1 := Hc_pre hm hinv hk
  have h2 := Hc_pre hm hinv (k := k) (by omega)
  have h3 := ν.Hc_chain (mask (pre m k) Wt) (fun z => Wt z kk) (fun z => (Wn z, K z))
  have h4 : ν.Hc (fun z => (mask (pre m k) Wt z, Wt z kk)) (fun z => (Wn z, K z)) =
      ν.Hc (mask (pre m (k+1)) Wt) (fun z => (Wn z, K z)) := by
    refine ν.Hc_congr_of_det _ (fun p => (fun i => if (i : ℕ) < k then p.1 i else 0, p.1 kk))
      (fun p => fun i => if (i : ℕ) < k then p.1.1 i else if i = kk then p.1.2 else 0)
      (fun z _ => ?_) (fun z _ => ?_)
    · simp only [Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · funext i; simp only [mask, pre, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> first | rfl | omega
      · simp only [mask, pre, Finset.mem_filter, Finset.mem_univ, true_and]; rw [if_pos (by omega)]
    · funext i; simp only [mask, pre, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : (i : ℕ) < k
      · simp [hi, show (i : ℕ) < k + 1 by omega]
      · by_cases hik : i = kk
        · subst hik; simp [hi, hkk]
        · have : ¬ (i : ℕ) < k + 1 := fun h => hik (Fin.ext (by omega))
          simp [hi, hik, this]
  rw [h4, h1, h2] at h3
  push_cast at h3
  linarith

include hm hinv in
/-- Anything computed from `Q` and the first `k` copies leaves a fresh copy at cost `u`. -/
lemma Hc_fresh_of {γ : Type} [DecidableEq γ] {k : ℕ} (kk : Fin (m+1)) (hkk : (kk : ℕ) = k)
    (A : β → γ) (G : (ω × ℝ) × (Fin (m+1) → ℝ) → γ)
    (hA : ∀ z ∈ ν.s, A z = G ((Wn z, K z), mask (pre m k) Wt z)) :
    ν.Hc (fun z => Wt z kk) (fun z => ((Wn z, K z), A z)) = c0C μ Q Y W := by
  apply le_antisymm
  · refine (ν.Hc_le_Hc _ _ _).trans (le_of_eq ?_)
    exact copy_Hc hm kk
  · rw [← Hc_fresh hm hinv kk hkk]
    exact ν.Hc_anti (fun p => (p.1, G p)) (fun z hz => by rw [hA z hz])

/-- `F_k` from `Q` and the first `k` copies. -/
lemma Fk_of_mask {k : ℕ} (z : β) : Fk Wt K a bt k z =
    (fun p : (ω × ℝ) × (Fin (m+1) → ℝ) => fun i : Fin (m+1) =>
      if 0 < (i : ℕ) ∧ (i : ℕ) < k then
        ((bt i : ℝ) * p.2 i + (a i : ℝ) * p.1.2) - ((bt 0 : ℝ) * p.2 0 + (a 0 : ℝ) * p.1.2)
      else 0) ((Wn z, K z), mask (pre m k) Wt z) := by
  funext i
  by_cases h : 0 < (i : ℕ) ∧ (i : ℕ) < k
  · have hi : i ∈ pre m k := by simp [pre]; omega
    have h0 : (0 : Fin (m+1)) ∈ pre m k := by simp [pre]; omega
    simp [Fk, Uc, mask, h, hi, h0]
  · simp only [Fk]; rw [if_neg h, if_neg h]

include hφ hm hinv ha0 hb0 hbt in
/-- `H(Q | F_k) = x - I_k` and `H(Y_1 | F_k, Q) = h_k - x + I_k`. -/
lemma basic_facts {k : ℕ} :
    ν.Hc K (fun z => (Wn z, Fk Wt K a bt k z)) =
      xq μ W Q Y - ν.Ic K (Fk Wt K a bt k) Wn ∧
    ν.Hc (fun z => Wt z 0) (fun z => ((Wn z, Fk Wt K a bt k z), K z)) =
      hY ν Wt K Wn a bt k - xq μ W Q Y + ν.Ic K (Fk Wt K a bt k) Wn := by
  have h1 : ν.Hc K (fun z => (Wn z, Fk Wt K a bt k z)) =
      xq μ W Q Y - ν.Ic K (Fk Wt K a bt k) Wn := by
    rw [ν.Ic_eq, HK_eq hφ hm]; ring
  refine ⟨h1, ?_⟩
  have c1 := ν.Hc_chain (fun z => Wt z 0) K (fun z => (Wn z, Fk Wt K a bt k z))
  have c2 := ν.Hc_chain K (fun z => Wt z 0) (fun z => (Wn z, Fk Wt K a bt k z))
  rw [Hc_swap ν (fun z => Wt z 0) K] at c1
  have c3 : ν.Hc K (fun z => ((Wn z, Fk Wt K a bt k z), Wt z 0)) = 0 :=
    ν.Hc_of_det _ _ (fun p => φ (p.2, p.1.1)) (fun z hz => graph_copy hφ hm hz 0)
  unfold hY
  linarith

include hφ hm hinv ha0 hb0 hbt in
/-- The ingredient of (N5): the basic estimate under `F_k` on the graph `(λQ, Y_1)`. -/
lemma N5_ingr {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m + 1) {P Lp : ℝ} {R1 R2 : ℕ}
    (hGR : GraphRule P Lp R1) {e : ℝ}
    (he : ∀ c : ℚ, c ≠ 0 → ht c ≤ R2 → μ.Ic Q (fun x => Y x + (c : ℝ) * Q x) W ≤ e)
    {lam : ℚ} (hlam : lam ≠ 0)
    (hb : ∀ c : ℚ, c ≠ 0 → ht c ≤ R1 → ∀ i : Fin (m+1), (i : ℕ) < k →
      (a i + lam * c) / bt i ≠ 0 ∧ ht ((a i + lam * c) / bt i) ≤ R2) :
    P * (xq μ W Q Y - ν.Ic K (Fk Wt K a bt k) Wn) ≤
      (hY ν Wt K Wn a bt k - xq μ W Q Y + ν.Ic K (Fk Wt K a bt k) Wn) +
        Lp * (k * e - ν.Ic K (Fk Wt K a bt k) Wn) := by
  obtain ⟨f1, f2⟩ := basic_facts hφ hm hinv a bt ha0 hb0 hbt (k := k)
  set cnd := fun z => (Wn z, Fk Wt K a bt k z) with hcnd
  have hlamr : (lam : ℝ) ≠ 0 := by exact_mod_cast hlam
  have he' : ∀ c : ℚ, c ≠ 0 → ht c ≤ R1 →
      ν.Ic (fun z => (lam : ℝ) * K z) (fun z => Wt z 0 + (c : ℝ) * ((lam : ℝ) * K z)) cnd ≤
        k * e - ν.Ic K (Fk Wt K a bt k) Wn := by
    intro c hc hcR
    rw [Ic_smul_left ν K _ cnd hlamr, ν.Ic_comm, ν.Ic_eq]
    have n2 := N2 hφ hm hinv a bt ha0 hb0 hbt hk1 hk (lam * c) he (fun i hi => hb c hc hcR i hi)
    have e1 : ν.Hc (fun z => Wt z 0 + (c : ℝ) * ((lam : ℝ) * K z)) cnd =
        ν.Hc (fun z => Wt z 0 + ((lam * c : ℚ) : ℝ) * K z) cnd :=
      ν.Hc_congr (fun z _ => by push_cast; ring) (fun _ _ => rfl)
    have e2 : ν.Hc (fun z => Wt z 0 + (c : ℝ) * ((lam : ℝ) * K z)) (fun z => (cnd z, K z)) =
        ν.Hc (fun z => Wt z 0) (fun z => (cnd z, K z)) :=
      ν.Hc_congr_of_det _ (fun p => p.1 + (c : ℝ) * ((lam : ℝ) * p.2.2))
        (fun p => p.1 - (c : ℝ) * ((lam : ℝ) * p.2.2)) (fun _ _ => rfl) (fun _ _ => by ring)
    rw [e1, e2, f2]
    linarith
  have hG := hGR ν cnd (fun z => (lam : ℝ) * K z) (fun z => Wt z 0)
    (fun p => (lam : ℝ) * φ (p.1, p.2.1)) (fun z hz => by rw [graph_copy hφ hm hz 0]) _ he'
  have g1 : ν.Ic (fun z => (lam : ℝ) * K z) (fun z => Wt z 0) cnd = xq μ W Q Y -
      ν.Ic K (Fk Wt K a bt k) Wn := by
    rw [Ic_smul_left ν K _ cnd hlamr, ν.Ic_eq, ← f1]
    have : ν.Hc K (fun z => (cnd z, Wt z 0)) = 0 :=
      ν.Hc_of_det _ _ (fun p => φ (p.2, p.1.1)) (fun z hz => graph_copy hφ hm hz 0)
    rw [this, sub_zero]
  have g2 : c0C ν (fun z => (lam : ℝ) * K z) (fun z => Wt z 0) cnd =
      hY ν Wt K Wn a bt k - xq μ W Q Y + ν.Ic K (Fk Wt K a bt k) Wn := by
    rw [← f2]; unfold c0C
    exact ν.Hc_cond_congr (fun p => (p.1, (lam : ℝ) * p.2)) (fun p => (p.1, p.2 / (lam : ℝ)))
      (fun _ _ => rfl) (fun _ _ => by simp only [Prod.mk.injEq]; exact ⟨rfl, by field_simp⟩)
  rw [g1, g2] at hG
  exact hG

include hφ hm hinv ha0 hb0 hbt in
/-- The ingredient of (N6): the pair estimate under `F_k` on `(V, Y_{k+1})`. -/
lemma N6_ingr {k : ℕ} (hk1 : 1 ≤ k) (kk : Fin (m+1)) (hkk : (kk : ℕ) = k)
    {Kp Lq : ℝ} {R1 : ℕ} (hGR : GraphRule Kp Lq R1) (hKp : 1 ≤ Kp) (hLq : 2 * Kp ≤ Lq)
    (hR1 : 2 ≤ R1) (e : ℝ)
    (hmax : ∀ c : ℚ, c ≠ 0 → ht c ≤ R1 →
      ν.Ic (Vk Wt K a kk) (fun z => Wt z kk + (c : ℝ) * Vk Wt K a kk z)
        (fun z => (Wn z, Fk Wt K a bt k z)) ≤ Jk ν Wt K Wn a bt k kk) :
    Kp * (k * e - rk ν Wt K Wn a bt k kk (c0C μ Q Y W) e - ν.Ic K (Fk Wt K a bt k) Wn) ≤
      (xq μ W Q Y - ν.Ic K (Fk Wt K a bt k) Wn + c0C μ Q Y W) -
        (hY ν Wt K Wn a bt k - xq μ W Q Y + k * e - rk ν Wt K Wn a bt k kk (c0C μ Q Y W) e) +
        Lq * Jk ν Wt K Wn a bt k kk := by
  obtain ⟨f1, f2⟩ := basic_facts hφ hm hinv a bt ha0 hb0 hbt (k := k)
  have hk : k ≤ m + 1 := by have := kk.isLt; omega
  set cnd := fun z => (Wn z, Fk Wt K a bt k z) with hcnd
  set V := Vk Wt K a kk with hV
  have hP := pair_rule hGR hKp hLq hR1 ν cnd V (fun z => Wt z kk) hmax
  -- fresh-copy facts
  have hpre0 : (0 : Fin (m+1)) ∈ pre m k := by simp [pre]; omega
  have fr1 : ν.Hc (fun z => Wt z kk) (fun z => (cnd z, K z)) = c0C μ Q Y W := by
    rw [← Hc_fresh_of hm hinv kk hkk (Fk Wt K a bt k) (fun p : (ω × ℝ) × (Fin (m+1) → ℝ) => fun i : Fin (m+1) =>
        if 0 < (i : ℕ) ∧ (i : ℕ) < k then
          ((bt i : ℝ) * p.2 i + (a i : ℝ) * p.1.2) - ((bt 0 : ℝ) * p.2 0 + (a 0 : ℝ) * p.1.2)
        else 0)
      (fun z _ => Fk_of_mask (Wt := Wt) (K := K) (Wn := Wn) a bt z)]
    exact ν.Hc_cond_congr (fun p => ((p.1.1, p.2), p.1.2)) (fun p => ((p.1.1, p.2), p.1.2))
      (fun _ _ => rfl) (fun _ _ => rfl)
  have fr2 : ν.Hc (fun z => Wt z kk) (fun z => ((cnd z, K z), V z)) = c0C μ Q Y W := by
    rw [← Hc_fresh_of hm hinv kk hkk (fun z => (Fk Wt K a bt k z, V z))
      (fun p : (ω × ℝ) × (Fin (m+1) → ℝ) => ((fun p : (ω × ℝ) × (Fin (m+1) → ℝ) => fun i : Fin (m+1) =>
        if 0 < (i : ℕ) ∧ (i : ℕ) < k then
          ((bt i : ℝ) * p.2 i + (a i : ℝ) * p.1.2) - ((bt 0 : ℝ) * p.2 0 + (a 0 : ℝ) * p.1.2)
        else 0) p, p.2 0 - (a kk : ℝ) * p.1.2))
      (fun z _ => by
        rw [Fk_of_mask (Wt := Wt) (K := K) (Wn := Wn) a bt z]
        simp only [hV, Vk, mask, hpre0, if_true])]
    exact ν.Hc_cond_congr (fun p => (((p.1.1, p.2.1), p.1.2), p.2.2))
      (fun p => ((p.1.1.1, p.1.2), (p.1.1.2, p.2))) (fun _ _ => rfl) (fun _ _ => rfl)
  -- (g1)
  have g1 : ν.Hc (fun z => Wt z kk) cnd =
      xq μ W Q Y - ν.Ic K (Fk Wt K a bt k) Wn + c0C μ Q Y W := by
    have e1 : ν.Hc (fun z => Wt z kk) cnd = ν.Hc (fun z => (K z, Wt z kk)) cnd :=
      ν.Hc_congr_of_det _ (fun p => p.1.2) (fun p => (φ (p.1, p.2.1), p.1))
        (fun _ _ => rfl) (fun z hz => by rw [graph_copy hφ hm hz kk])
    rw [e1, ν.Hc_chain, f1, fr1]
  -- (g2)
  have g2 : ν.Hc V cnd = hY ν Wt K Wn a bt k - xq μ W Q Y + k * e -
      rk ν Wt K Wn a bt k kk (c0C μ Q Y W) e := by
    have c1 := ν.Hc_chain (Fk Wt K a bt k) V Wn
    rw [Hc_swap] at c1
    have c2 := hk_eq hφ hm hinv a bt ha0 hb0 hbt hk1 hk
    unfold rk; unfold hY at c2 ⊢
    linarith
  -- (g3)
  have hVK : ν.Hc V (fun z => (cnd z, K z)) =
      hY ν Wt K Wn a bt k - xq μ W Q Y + ν.Ic K (Fk Wt K a bt k) Wn := by
    rw [← f2]
    exact ν.Hc_congr_of_det _ (fun p => p.1 - (a kk : ℝ) * p.2.2)
      (fun p => p.1 + (a kk : ℝ) * p.2.2) (fun _ _ => rfl)
      (fun _ _ => by simp only [hV, Vk]; ring)
  have g3 : ν.Ic V (fun z => Wt z kk) cnd = k * e -
      rk ν Wt K Wn a bt k kk (c0C μ Q Y W) e - ν.Ic K (Fk Wt K a bt k) Wn := by
    rw [ν.Ic_eq]
    have e1 : ν.Hc V (fun z => (cnd z, Wt z kk)) = ν.Hc V (fun z => ((cnd z, K z), Wt z kk)) :=
      ν.Hc_cond_congr (fun p => (p.1.1, p.2)) (fun p => ((p.1, φ (p.2, p.1.1)), p.2))
        (fun _ _ => rfl) (fun z hz => by rw [graph_copy hφ hm hz kk])
    rw [e1, Hc_cond_split ν V (fun z => Wt z kk) (fun z => (cnd z, K z)), fr1, fr2, hVK, g2]
    ring
  rw [g1, g2, g3] at hP
  linarith

/-! ### Choosing the multipliers one at a time -/

lemma Fk_update {j : ℕ} (kk : Fin (m+1)) (hj : j ≤ kk) (hkk : 1 ≤ (kk : ℕ)) (v : ℚ) :
    Fk Wt K a (Function.update bt kk v) j = Fk Wt K a bt j := by
  funext z i
  simp only [Fk, Uc]
  by_cases h : 0 < (i : ℕ) ∧ (i : ℕ) < j
  · have hi : i ≠ kk := fun h' => by rw [h'] at h; omega
    have h0 : (0 : Fin (m+1)) ≠ kk := fun h' => by rw [← h'] at hkk; simp at hkk
    rw [if_pos h, if_pos h, Function.update_of_ne hi, Function.update_of_ne h0]
  · rw [if_neg h, if_neg h]

/-- The maximality property of the multiplier at step `j`. -/
def Maxim (ν : FinDist β) (Wt : β → Fin (m+1) → ℝ) (K : β → ℝ) (Wn : β → ω)
    (a bt : Fin (m+1) → ℚ) (R1 : ℕ) (j : Fin (m+1)) : Prop :=
  ∀ c : ℚ, c ≠ 0 → ht c ≤ R1 →
    ν.Ic (Vk Wt K a j) (fun z => Wt z j + (c : ℝ) * Vk Wt K a j z)
      (fun z => (Wn z, Fk Wt K a bt j z)) ≤ Jk ν Wt K Wn a bt j j

lemma Maxim_update {R1 : ℕ} (j kk : Fin (m+1)) (hj : j < kk) (hkk : 1 ≤ (kk : ℕ)) (v : ℚ)
    (h : Maxim ν Wt K Wn a bt R1 j) : Maxim ν Wt K Wn a (Function.update bt kk v) R1 j := by
  intro c hc hcR
  have e1 := Fk_update (Wt := Wt) (K := K) a bt (j := j) kk hj.le hkk v
  have e2 : Jk ν Wt K Wn a (Function.update bt kk v) j j = Jk ν Wt K Wn a bt j j := by
    unfold Jk Zk
    rw [e1, Function.update_of_ne (ne_of_lt hj)]
  rw [e1, e2]; exact h c hc hcR

/-- The multipliers exist: each `β_k = -1/t` with `t` maximizing the new information. -/
lemma select {R1 : ℕ} (hR1 : 1 ≤ R1) : ∀ k ≤ m, ∃ bt : Fin (m+1) → ℚ, bt 0 = 1 ∧
    (∀ i, bt i ≠ 0) ∧ (∀ i, ht (bt i) ≤ R1) ∧
    ∀ j : Fin (m+1), 1 ≤ (j : ℕ) → (j : ℕ) ≤ k → Maxim ν Wt K Wn a bt R1 j
  | 0, _ => ⟨fun _ => 1, rfl, fun _ => one_ne_zero, fun _ => by rw [ht_one]; exact hR1,
      fun j h1 h2 => by omega⟩
  | k + 1, hk => by
    classical
    obtain ⟨bt, hb0, hbt, hbR, hmax⟩ := select hR1 k (by omega)
    set kk : Fin (m+1) := ⟨k+1, by omega⟩ with hkk
    set T : Finset ℚ := (Qset R1).filter (· ≠ 0) with hT
    have hTne : T.Nonempty := ⟨1, by
      simp only [hT, Finset.mem_filter, mem_Qset, ht_one]; exact ⟨hR1, one_ne_zero⟩⟩
    obtain ⟨t, htT, htmax⟩ := Finset.exists_max_image T (fun c : ℚ =>
      ν.Ic (Vk Wt K a kk) (fun z => Wt z kk + (c : ℝ) * Vk Wt K a kk z)
        (fun z => (Wn z, Fk Wt K a bt kk z))) hTne
    simp only [hT, Finset.mem_filter, mem_Qset] at htT
    obtain ⟨htR, ht0⟩ := htT
    refine ⟨Function.update bt kk (-1 / t), ?_, fun i => ?_, fun i => ?_, fun j h1 h2 => ?_⟩
    · rw [Function.update_of_ne (by simp [hkk, Fin.ext_iff])]; exact hb0
    · by_cases hi : i = kk
      · subst hi; simp [ht0]
      · rw [Function.update_of_ne hi]; exact hbt i
    · by_cases hi : i = kk
      · subst hi; simp only [Function.update_self]
        rw [neg_div, ht_neg, one_div]; exact (ht_inv t).trans htR
      · rw [Function.update_of_ne hi]; exact hbR i
    · by_cases hj : (j : ℕ) ≤ k
      · exact Maxim_update a bt j kk (by simp [hkk, Fin.lt_iff_val_lt_val]; omega)
          (by simp [hkk]) _ (hmax j h1 hj)
      · have hjk : j = kk := Fin.ext (by simp [hkk]; omega)
        subst hjk
        intro c hc hcR
        have e1 := Fk_update (Wt := Wt) (K := K) a bt (j := (kk : ℕ)) kk le_rfl (by simp [hkk])
          (-1 / t)
        rw [e1]
        have ht0' : (t : ℝ) ≠ 0 := by exact_mod_cast ht0
        have eJ : Jk ν Wt K Wn a (Function.update bt kk (-1 / t)) kk kk =
            ν.Ic (Vk Wt K a kk) (fun z => Wt z kk + (t : ℝ) * Vk Wt K a kk z)
              (fun z => (Wn z, Fk Wt K a bt kk z)) := by
          unfold Jk
          rw [e1]
          rw [← Ic_smul_right ν (Vk Wt K a kk) (fun z => Wt z kk + (t : ℝ) * Vk Wt K a kk z) _
            (s := -1 / (t : ℝ)) (by simp [ht0'])]
          congr 1
          funext z
          simp only [Zk, Function.update_self]
          push_cast; field_simp; ring
        rw [eJ]
        exact htmax c (by simp only [hT, Finset.mem_filter, mem_Qset]; exact ⟨hcR, hc⟩)

end setting

/-! ### The scalar recursion -/

/-- The bound `D_k(S)` of (N5). -/
def fD (k : ℕ) (P Lp S x u e : ℝ) : ℝ :=
  (u - ((k : ℝ) - 1 + P) * x + ((k : ℝ) * (k - 1) / 2 + k * Lp) * e - S) / (Lp - P - 1)

/-- The bound `f_k(S)` of (N6), with `D` for `D_k(S)`. -/
def fF (k : ℕ) (Kq Lq D S x e : ℝ) : ℝ :=
  ((k * Kq + ((k : ℝ) + 1) * k / 2) * e - k * x - S - (Kq - 1) * D) / Lq

/-- The step function `S ↦ f_k(S)` with `D_1 = 0`. -/
def Fst (P Lp Kq Lq : ℕ → ℝ) (x u e : ℝ) (k : ℕ) (S : ℝ) : ℝ :=
  fF k (Kq k) (Lq k) (if k = 1 then 0 else fD k (P k) (Lp k) S x u e) S x e

/-- `G_0 = 0`, `G_k = G_{k-1} + w_k f_k(G_{k-1})`. -/
def Gr (P Lp Kq Lq w : ℕ → ℝ) (x u e : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => Gr P Lp Kq Lq w x u e k + w (k+1) * Fst P Lp Kq Lq x u e (k+1)
      (Gr P Lp Kq Lq w x u e k)

lemma grec (P Lp Kq Lq w : ℕ → ℝ) (x u e : ℝ) {m : ℕ} (hm1 : 1 ≤ m) (s : ℕ → ℝ)
    (hs : ∀ k, 1 ≤ k → k ≤ m →
      Fst P Lp Kq Lq x u e k (∑ i ∈ Finset.range (k - 1), s (i+1)) ≤ s k)
    (hmono : ∀ k, 1 ≤ k → k ≤ m → ∀ S S' : ℝ, S ≤ S' →
      S + w k * Fst P Lp Kq Lq x u e k S ≤ S' + w k * Fst P Lp Kq Lq x u e k S')
    (hw : ∀ k, k < m → w k = 1) (hwm : 0 ≤ w m) :
    Gr P Lp Kq Lq w x u e m ≤ ∑ i ∈ Finset.range (m - 1), s (i+1) + w m * s m := by
  have claim : ∀ k, k ≤ m - 1 → Gr P Lp Kq Lq w x u e k ≤ ∑ i ∈ Finset.range k, s (i+1) := by
    intro k
    induction k with
    | zero => intro _; simp [Gr]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hw1 := hw (k+1) (by omega)
      have h1 := hmono (k+1) (by omega) (by omega) _ _ ih'
      have h2 := hs (k+1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at h2
      rw [hw1, one_mul, one_mul] at h1
      simp only [Gr, hw1, one_mul]
      rw [Finset.sum_range_succ]
      linarith
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have c := claim m' (by omega)
  have h1 := hmono (m'+1) (by omega) le_rfl _ _ c
  have h2 := hs (m'+1) (by omega) le_rfl
  simp only [Nat.add_sub_cancel] at h2 ⊢
  simp only [Gr]
  have := mul_le_mul_of_nonneg_left h2 hwm
  linarith

/-- (N5) in the divided form. -/
lemma N5_alg {k : ℕ} {P Lp x u e hYk I S : ℝ} (hden : 0 < Lp - P - 1)
    (hY : hYk = x + u - ((k : ℝ) - 1) * x + ((k : ℝ) - 1) * k / 2 * e - S)
    (h : P * (x - I) ≤ (hYk - x + I) + Lp * (k * e - I)) : I ≤ fD k P Lp S x u e := by
  unfold fD
  rw [le_div_iff₀ hden]
  rw [hY] at h
  nlinarith

/-- (N6) in the divided form. -/
lemma N6_alg {k : ℕ} {Kq Lq x u e hYk I D S r J : ℝ} (hKq : 1 ≤ Kq) (hLq : Kq + 1 ≤ Lq)
    (hY : hYk = x + u - ((k : ℝ) - 1) * x + ((k : ℝ) - 1) * k / 2 * e - S)
    (hID : I ≤ D) (hr : 0 ≤ r)
    (h : Kq * (k * e - r - I) ≤ (x - I + u) - (hYk - x + k * e - r) + Lq * J) :
    fF k Kq Lq D S x e ≤ r + J := by
  unfold fF
  have hLq0 : 0 < Lq := by linarith
  rw [div_le_iff₀ hLq0]
  rw [hY] at h
  have h1 : (Kq - 1) * I ≤ (Kq - 1) * D := mul_le_mul_of_nonneg_left hID (by linarith)
  have h2 : 0 ≤ (Lq - Kq - 1) * r := mul_nonneg (by linarith) hr
  nlinarith

lemma one_div_den_le_abs {c : ℚ} (hc : c ≠ 0) : 1 / (c.den : ℚ) ≤ |c| := by
  have hd : (0 : ℚ) < c.den := by exact_mod_cast c.den_pos
  have hn : (1 : ℚ) ≤ |(c.num : ℚ)| := by
    have : c.num ≠ 0 := Rat.num_ne_zero.2 hc
    have : (1 : ℤ) ≤ |c.num| := Int.one_le_abs this
    exact_mod_cast this
  conv_rhs => rw [← Rat.num_div_den c]
  rw [abs_div, abs_of_pos hd]
  exact div_le_div_of_nonneg_right hn hd.le

/-- `a_i + λ c ≠ 0` when `λ` beats the positions over the heights. -/
lemma pos_add_ne {A : ℕ} {R1 : ℕ} {c : ℚ} (hc : c ≠ 0) (hcR : ht c ≤ R1) {M : ℕ} (hA : A ≤ M)
    (hR1 : 1 ≤ R1) : (A : ℚ) + (((M + 1) * R1 + 1 : ℕ) : ℚ) * c ≠ 0 := by
  intro h0
  set lam : ℚ := (((M + 1) * R1 + 1 : ℕ) : ℚ) with hlam
  have hl0 : 0 < lam := by rw [hlam]; positivity
  have h1 : |lam * c| = A := by
    have : lam * c = -A := by linarith
    rw [this, abs_neg, abs_of_nonneg (by positivity)]
  have hden : (c.den : ℚ) ≤ R1 := by exact_mod_cast (den_le_ht c).trans hcR
  have hd : (0 : ℚ) < c.den := by exact_mod_cast c.den_pos
  have h2 : lam / R1 ≤ lam * |c| := by
    have := one_div_den_le_abs hc
    calc lam / R1 ≤ lam / c.den := div_le_div_of_nonneg_left hl0.le hd hden
      _ = lam * (1 / c.den) := by ring
      _ ≤ lam * |c| := mul_le_mul_of_nonneg_left this hl0.le
  rw [abs_mul, abs_of_pos hl0] at h1
  have hR : (0 : ℚ) < R1 := by exact_mod_cast hR1
  have h3 : (M : ℚ) + 1 < lam / R1 := by
    rw [lt_div_iff₀ hR, hlam]; push_cast; nlinarith
  have hAM : (A : ℚ) ≤ M := by exact_mod_cast hA
  linarith

lemma ht_nat_le (n : ℕ) : ht (n : ℚ) ≤ n + 1 := ht_natCast_le n

/-- **(N4)–(N6) with the recursive multipliers**: `G_m ≤ u + L_n e - K_n x` on every graph. -/
theorem nested_graph {n0 : ℕ} {f g : ℝ} (hR : Row0 n0 f g) (hfg : 1 ≤ f - g) {m : ℕ}
    (hm1 : 1 ≤ m) (P Lp Kq Lq w : ℕ → ℝ) {R1 R2 : ℕ} (hR1 : 2 ≤ R1)
    (hG5 : ∀ k, 2 ≤ k → k ≤ m → GraphRule (P k) (Lp k) R1)
    (hden : ∀ k, 2 ≤ k → k ≤ m → 0 < Lp k - P k - 1)
    (hG6 : ∀ k, 1 ≤ k → k ≤ m → GraphRule (Kq k) (Lq k) R1)
    (hKq : ∀ k, 1 ≤ k → k ≤ m → 1 ≤ Kq k) (hLq : ∀ k, 1 ≤ k → k ≤ m → 2 * Kq k ≤ Lq k)
    (hLq' : ∀ k, 1 ≤ k → k ≤ m → Kq k + 1 ≤ Lq k)
    (hmono : ∀ x u e : ℝ, ∀ k, 1 ≤ k → k ≤ m → ∀ S S' : ℝ, S ≤ S' →
      S + w k * Fst P Lp Kq Lq x u e k S ≤ S' + w k * Fst P Lp Kq Lq x u e k S')
    (hw : ∀ k, k < m → w k = 1) (hwm : w m = 1 - 1 / (f - g))
    (hHa : 4 * (m + 2) * AK.Q n0 (m+2) * R1 ≤ R2) (hHb : 2 * ((m + 2) * (m + 2)) * R1 ≤ R2)
    (hHc : 2 * ((m + 2) * (((m + 2) * R1 + 2) * R1)) * R1 ≤ R2)
    {α ω : Type} [DecidableEq ω] (μ : FinDist α) (W : α → ω) (Q Y : α → ℝ)
    (φ : ℝ × ω → ℝ) (hφ : ∀ x ∈ μ.s, Q x = φ (Y x, W x)) {e : ℝ}
    (he : ∀ c : ℚ, c ≠ 0 → ht c ≤ R2 → μ.Ic Q (fun x => Y x + (c : ℝ) * Q x) W ≤ e) :
    Gr P Lp Kq Lq w (μ.Ic Q Y W) (c0C μ Q Y W) e m ≤
      c0C μ Q Y W + ((f - g) * (m * (m+1) / 2) + (m+1) * (f+1) - 1) / (f - g) * e -
        ((f - g) * (m - 1) + (f + 1)) / (f - g) * μ.Ic Q Y W := by
  classical
  obtain ⟨β, ν, K, Wt, Wn, hm, hinv⟩ := copies_exist μ Q Y W m
  set a : Fin (m+1) → ℚ := fun i => (aN m i : ℚ) with ha
  have ha0 : a 0 = 0 := by simp [ha, aN]
  have haL : a (Fin.last m) = 1 := by
    simp only [ha, aN, Fin.val_last]; rw [if_neg (by omega)]; simp
  obtain ⟨bt, hb0, hbt, hbR, hmax⟩ := select (ν := ν) (Wt := Wt) (K := K) (Wn := Wn) a
    (by omega : 1 ≤ R1) m le_rfl
  have hP := AK.Q_pos n0 (m+2)
  have hR1' : (1 : ℕ) ≤ R1 := by omega
  set x := μ.Ic Q Y W with hx
  set u := c0C μ Q Y W with hu
  have hxq : xq μ W Q Y = x := rfl
  have hbtR : ∀ i, ht (bt i) ≤ R1 := hbR
  -- N4
  have key := N4 hφ hm hinv a bt ha0 hb0 hbt hm1 haL hR he
    (fun t htQ _ i _ => by
      refine (ht_div _ _).trans ?_
      calc ht (a i + -(1 / (1 + t))) * ht (bt i) ≤ (2 * ((m + 2) * (2 * AK.Q n0 (m+2)))) * R1 := by
            gcongr
            · refine (ht_add _ _).trans ?_
              gcongr
              · exact ht_aN m i
              · rw [ht_neg, one_div]
                refine (ht_inv _).trans ((ht_add _ _).trans ?_)
                rw [ht_one, one_mul]; omega
            · exact hbtR i
        _ ≤ R2 := by nlinarith)
    (fun t htQ _ i => by
      refine (ht_div _ _).trans ?_
      calc ht (a i + (1 / t - 1)) * ht (bt i) ≤ (2 * ((m + 2) * (2 * AK.Q n0 (m+2)))) * R1 := by
            gcongr
            · refine (ht_add _ _).trans ?_
              gcongr
              · exact ht_aN m i
              · refine (ht_sub _ _).trans ?_
                rw [ht_one, mul_one, one_div]
                have := ht_inv t; omega
            · exact hbtR i
        _ ≤ R2 := by nlinarith)
  -- r_k ≥ 0
  have hrk : ∀ k, 1 ≤ k → ∀ kk : Fin (m+1), (kk : ℕ) = k →
      0 ≤ rk ν Wt K Wn a bt k kk u e := by
    intro k hk1 kk hkk
    refine rk_nonneg hφ hm hinv a bt ha0 hb0 hbt hk1 kk hkk he (fun i hi => ?_)
    refine ⟨div_ne_zero (sub_ne_zero.2 (fun h => ?_)) (hbt i), ?_⟩
    · have := aN_inj (Nat.cast_injective h)
      rw [this] at hi; omega
    · refine (ht_div _ _).trans ?_
      calc ht (a i - a kk) * ht (bt i) ≤ (2 * ((m+2) * (m+2))) * R1 := by
            gcongr
            · refine (ht_sub _ _).trans ?_
              have h1 := ht_aN m i; have h2 := ht_aN m kk
              gcongr
            · exact hbtR i
        _ ≤ R2 := hHb
  -- the per-step bounds
  set s : ℕ → ℝ := fun j => sN ν Wt K Wn a bt u e j with hs
  have hstep : ∀ k, 1 ≤ k → k ≤ m →
      Fst P Lp Kq Lq x u e k (∑ i ∈ Finset.range (k - 1), s (i+1)) ≤ s k := by
    intro k hk1 hkm
    set kk : Fin (m+1) := ⟨k, by omega⟩ with hkk
    have hkkv : (kk : ℕ) = k := rfl
    set S := ∑ i ∈ Finset.range (k - 1), s (i+1) with hS
    set I := ν.Ic K (Fk Wt K a bt k) Wn with hI
    have hYk : hY ν Wt K Wn a bt k = x + u - ((k : ℝ) - 1) * x + ((k : ℝ) - 1) * k / 2 * e - S := by
      have := hY_closed hφ hm hinv a bt ha0 hb0 hbt e (k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega] at this
      rw [this, hxq]
      have hc : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
      rw [hc, hS]; simp only [hs]; ring
    have hID : I ≤ (if k = 1 then 0 else fD k (P k) (Lp k) S x u e) := by
      by_cases h1 : k = 1
      · rw [if_pos h1]
        have : I = 0 := by
          rw [hI, ν.Ic_eq]
          have : ν.Hc K (fun z => (Wn z, Fk Wt K a bt k z)) = ν.Hc K Wn :=
            ν.Hc_cond_congr (fun w : ω => (w, fun _ : Fin (m+1) => (0 : ℝ)))
              (fun p : ω × (Fin (m+1) → ℝ) => p.1)
              (fun z _ => by
                simp only [Prod.mk.injEq, true_and]
                funext i; simp only [Fk]; rw [if_neg (by omega)]) (fun _ _ => rfl)
          rw [this, sub_self]
        rw [this]
      · rw [if_neg h1]
        have hk2 : 2 ≤ k := by omega
        set lamN : ℕ := (m + 1 + 1) * R1 + 1 with hlamN
        have n5 := N5_ingr hφ hm hinv a bt ha0 hb0 hbt hk1 (by omega) (hG5 k hk2 hkm) he
          (lam := (lamN : ℚ)) (by rw [hlamN]; positivity) (fun c hc hcR i hi => by
            refine ⟨div_ne_zero ?_ (hbt i), ?_⟩
            · have := pos_add_ne hc hcR (aN_le m i) hR1'
              simpa [ha, hlamN] using this
            · refine (ht_div _ _).trans ?_
              calc ht (a i + (lamN : ℚ) * c) * ht (bt i) ≤
                    (2 * ((m + 2) * (((m + 2) * R1 + 2) * R1))) * R1 := by
                    gcongr
                    · refine (ht_add _ _).trans ?_
                      gcongr
                      · exact ht_aN m i
                      · refine (ht_mul _ _).trans ?_
                        gcongr
                        · refine (ht_nat_le lamN).trans ?_
                          rw [hlamN]
                    · exact hbtR i
                _ ≤ R2 := hHc)
        exact N5_alg (hden k hk2 hkm) hYk n5
    have n6 := N6_ingr hφ hm hinv a bt ha0 hb0 hbt hk1 kk hkkv (hG6 k hk1 hkm) (hKq k hk1 hkm)
      (hLq k hk1 hkm) hR1 e (hmax kk hk1 hkm)
    have hr := hrk k hk1 kk hkkv
    have := N6_alg (hKq k hk1 hkm) (hLq' k hk1 hkm) hYk hID hr n6
    have hsk : s k = rk ν Wt K Wn a bt k kk u e + Jk ν Wt K Wn a bt k kk := by
      simp only [hs, sN, show k < m + 1 by omega, dif_pos]; rfl
    rw [hsk]
    exact this
  have hg := grec P Lp Kq Lq w x u e hm1 s hstep (hmono x u e) hw (by
    rw [hwm]; have : 1 / (f - g) ≤ 1 := by rw [div_le_one (by linarith)]; exact hfg
    linarith)
  -- the last step
  have hsm : s m = rk ν Wt K Wn a bt m (Fin.last m) u e + Jk ν Wt K Wn a bt m (Fin.last m) := by
    simp only [hs, sN, show m < m + 1 by omega, dif_pos]; rfl
  have hrm := hrk m hm1 (Fin.last m) (by simp)
  have hJm : 0 ≤ Jk ν Wt K Wn a bt m (Fin.last m) := ν.Ic_nonneg _ _ _
  have hD0 : 0 < f - g := by linarith
  have hδ : 0 ≤ 1 / (f - g) := by positivity
  have hwS : w m * s m ≤ rk ν Wt K Wn a bt m (Fin.last m) u e +
      (1 - 1 / (f - g)) * Jk ν Wt K Wn a bt m (Fin.last m) := by
    rw [hsm, hwm]; nlinarith
  rw [hxq] at key
  have hfin : ∑ i ∈ Finset.range (m - 1), s (i+1) + rk ν Wt K Wn a bt m (Fin.last m) u e +
      (1 - 1 / (f - g)) * Jk ν Wt K Wn a bt m (Fin.last m) ≤
      u + ((f - g) * (m * (m+1) / 2) + (m+1) * (f+1) - 1) / (f - g) * e -
        ((f - g) * (m - 1) + (f + 1)) / (f - g) * x := by
    have e1 : (f - g) * (1 - 1 / (f - g)) = f - g - 1 := by field_simp
    have e2 : (f - g) * (u + ((f - g) * (m * (m+1) / 2) + (m+1) * (f+1) - 1) / (f - g) * e -
        ((f - g) * (m - 1) + (f + 1)) / (f - g) * x) = (f - g) * u +
        ((f - g) * (m * (m+1) / 2) + (m+1) * (f+1) - 1) * e -
        ((f - g) * (m - 1) + (f + 1)) * x := by field_simp
    refine le_of_mul_le_mul_left ?_ hD0
    rw [e2, mul_add, mul_add, ← mul_assoc, e1]
    simp only [hs] at key ⊢
    linarith
  linarith

end AK
