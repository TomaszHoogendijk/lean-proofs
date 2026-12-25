import ArithmeticKakeya.Cond
import ArithmeticKakeya.Heights

/-!
# The three induction claims of Masumoto's Part A (MANUSCRIPT.md §1)

All variables are finitely supported and real valued; every claim holds under an
arbitrary common finite condition `W`, with exception sets and caps not depending on
the value of `W`.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

/-- The heights `Q_n(j)`: `Q_0(j) = j + 4`, `Q_{n+1}(j) = 36 Q_n(2j+6)^7`. -/
def Q : ℕ → ℕ → ℕ
  | 0, j => j + 4
  | n + 1, j => 36 * Q n (2 * j + 6) ^ 7

/-- The line `P_t = A + t D`. -/
def Pt {α : Type*} (A D : α → ℝ) (t : ℚ) : α → ℝ := fun x => A x + (t : ℝ) * D x

section defs
variable {α ω : Type*} [DecidableEq ω]

/-- "Height `P`, at most `j` exceptions, cap `m`". -/
def Cap (μ : FinDist α) (W : α → ω) (A D : α → ℝ) (P j : ℕ) (m : ℝ) : Prop :=
  ∃ J : Finset ℚ, J.card ≤ j ∧ ∀ t ∈ Qset P, t ∉ J → μ.Hc (Pt A D t) W ≤ m

/-- `(A, D)` is a graph: `A` is a function of `D` and the common condition. -/
def IsGraph (μ : FinDist α) (W : α → ω) (A D : α → ℝ) : Prop :=
  ∃ φ : ℝ × ω → ℝ, ∀ x ∈ μ.s, A x = φ (D x, W x)

end defs

/-- Claim (1), the output. -/
def Out (n : ℕ) (a d : ℝ) : Prop :=
  ∀ {α ω : Type} [DecidableEq ω] (μ : FinDist α) (W : α → ω) (A D : α → ℝ) (j : ℕ) (m : ℝ),
    IsGraph μ W A D → Cap μ W A D (Q n j) j m → d * μ.Hc D W ≤ (a - 1) * m

/-- New coordinates after an observation: `(A + cD, D)` when reading `D`, `(A, cD)` when
reading `A`. -/
def newA {β : Type*} (xA : Bool) (A D : β → ℝ) (c : ℚ) : β → ℝ :=
  fun y => if xA then A y else A y + (c : ℝ) * D y
def newD {β : Type*} (xA : Bool) (A D : β → ℝ) (c : ℚ) : β → ℝ :=
  fun y => if xA then (c : ℝ) * D y else D y
def readX {β : Type*} (xA : Bool) (A D : β → ℝ) : β → ℝ :=
  fun y => if xA then A y else D y

/-- Claim (2), the observation. -/
def Obs (n : ℕ) (a d : ℝ) : Prop :=
  ∀ (K : ℕ), 2 ≤ K → ∀ {α ω : Type} [DecidableEq α] [DecidableEq ω] (μ : FinDist α)
    (W : α → ω) (A D : α → ℝ) (j : ℕ) (m : ℝ),
    IsGraph μ W A D → Cap μ W A D (Q n j * K ^ 3) j m → ∀ xA : Bool,
    ∃ (β : Type) (ν : FinDist β) (π : β → α) (N : β → ℝ) (c : ℚ),
      SameLaw ν π μ id ∧ SameLaw ν (fun y => (W (π y), N y)) μ (fun x => (W x, D x)) ∧
      (xA = true → c ≠ 0) ∧
      ∀ κ ∈ Qset K, κ ≠ 0 →
        Cap ν (fun y => (W (π y), N y + (κ : ℝ) * readX xA A D (π y)))
          (newA xA (A ∘ π) (D ∘ π) c) (newD xA (A ∘ π) (D ∘ π) c) K (j + 3)
          (a * m - d * μ.Hc D W -
            ν.Ic (D ∘ π) (fun y => N y + (κ : ℝ) * readX xA A D (π y)) (W ∘ π))

/-- Row 0 of claim (3): readout `λ D + ξ(W)`. -/
def Row0 (n : ℕ) (f g : ℝ) : Prop :=
  ∀ {αo αi ω : Type} [DecidableEq ω] (μo : FinDist αo) (Wo : αo → ω) (X Y : αo → ℝ)
    (μi : FinDist αi) (Wi : αi → ω) (A D : αi → ℝ) (j : ℕ) (m mu lam : ℝ) (ξ : ω → ℝ),
    IsGraph μo Wo X Y → Cap μo Wo X Y (Q n j) j m →
    IsGraph μi Wi A D → Cap μi Wi A D (Q n j) j mu → lam ≠ 0 →
    SameLaw μo (fun x => (Wo x, X x)) μi (fun x => (Wi x, lam * D x + ξ (Wi x))) →
    μo.Hc Y Wo - m ≤ f * mu - g * μi.Hc D Wi

/-- Row 1 of claim (3): readout `A`. -/
def Row1 (n : ℕ) (f g : ℝ) : Prop :=
  ∀ {αo αi ω : Type} [DecidableEq ω] (μo : FinDist αo) (Wo : αo → ω) (X Y : αo → ℝ)
    (μi : FinDist αi) (Wi : αi → ω) (A D : αi → ℝ) (j : ℕ) (m mu : ℝ),
    IsGraph μo Wo X Y → Cap μo Wo X Y (Q n j) j m →
    IsGraph μi Wi A D → Cap μi Wi A D (Q n j) j mu →
    SameLaw μo (fun x => (Wo x, X x)) μi (fun x => (Wi x, A x)) →
    μo.Hc Y Wo - m ≤ f * mu - g * μi.Hc D Wi

/-- Row 2 of claim (3): auxiliary graph `(A', D)`, readout `A'`. -/
def Row2 (n : ℕ) (f g r : ℝ) : Prop :=
  ∀ {αo αi ω : Type} [DecidableEq ω] (μo : FinDist αo) (Wo : αo → ω) (X Y : αo → ℝ)
    (μi : FinDist αi) (Wi : αi → ω) (A A' D : αi → ℝ) (j : ℕ) (m mu mu' : ℝ),
    IsGraph μo Wo X Y → Cap μo Wo X Y (Q n j) j m →
    IsGraph μi Wi A D → Cap μi Wi A D (Q n j) j mu →
    IsGraph μi Wi A' D → Cap μi Wi A' D (Q n j) j mu' →
    SameLaw μo (fun x => (Wo x, X x)) μi (fun x => (Wi x, A' x)) →
    μo.Hc Y Wo - m ≤ f * mu - g * μi.Hc D Wi + r * mu'

/-! ### Basic facts about heights `Q` -/

lemma Q_ge (n j : ℕ) : j + 4 ≤ Q n j := by
  induction n generalizing j with
  | zero => simp [Q]
  | succ n ih =>
    simp only [Q]
    have h := ih (2 * j + 6)
    have h1 : 1 ≤ Q n (2 * j + 6) := by omega
    calc j + 4 ≤ Q n (2 * j + 6) := by omega
      _ ≤ Q n (2 * j + 6) ^ 7 := Nat.le_self_pow (by norm_num) _
      _ ≤ 36 * Q n (2 * j + 6) ^ 7 := by omega

lemma Q_pos (n j : ℕ) : 0 < Q n j := by have := Q_ge n j; omega

lemma Q_mono (n : ℕ) {j j' : ℕ} (h : j ≤ j') : Q n j ≤ Q n j' := by
  induction n generalizing j j' with
  | zero => simp [Q]; omega
  | succ n ih =>
    simp only [Q]
    have := ih (show 2 * j + 6 ≤ 2 * j' + 6 by omega)
    gcongr

lemma Q_le_succ (n j : ℕ) : Q n j ≤ Q (n + 1) j := by
  simp only [Q]
  calc Q n j ≤ Q n (2 * j + 6) := Q_mono n (by omega)
    _ ≤ Q n (2 * j + 6) ^ 7 := Nat.le_self_pow (by norm_num) _
    _ ≤ 36 * Q n (2 * j + 6) ^ 7 := by omega

/-! ### Basic facts about caps -/

section caps
variable {α ω ζ : Type*} [DecidableEq ω] [DecidableEq ζ] {μ : FinDist α} {W : α → ω}
  {A D : α → ℝ}

lemma Cap.mono_height {P P' j : ℕ} {m : ℝ} (h : Cap μ W A D P j m) (hP : P' ≤ P) :
    Cap μ W A D P' j m := by
  obtain ⟨J, hJ, h⟩ := h
  exact ⟨J, hJ, fun t ht htJ => h t (Qset_mono hP ht) htJ⟩

lemma Cap.mono_exc {P j j' : ℕ} {m : ℝ} (h : Cap μ W A D P j m) (hj : j ≤ j') :
    Cap μ W A D P j' m := by
  obtain ⟨J, hJ, h⟩ := h
  exact ⟨J, hJ.trans hj, h⟩

lemma Cap.mono_m {P j : ℕ} {m m' : ℝ} (h : Cap μ W A D P j m) (hm : m ≤ m') :
    Cap μ W A D P j m' := by
  obtain ⟨J, hJ, h⟩ := h
  exact ⟨J, hJ, fun t ht htJ => (h t ht htJ).trans hm⟩

/-- Adding to (or refining) the common condition keeps caps. -/
lemma Cap.anti {W' : α → ζ} (F : ζ → ω) (hF : ∀ x ∈ μ.s, W x = F (W' x)) {P j : ℕ} {m : ℝ}
    (h : Cap μ W A D P j m) : Cap μ W' A D P j m := by
  obtain ⟨J, hJ, h⟩ := h
  exact ⟨J, hJ, fun t ht htJ => (μ.Hc_anti F hF).trans (h t ht htJ)⟩

lemma IsGraph.anti {W' : α → ζ} (F : ζ → ω) (hF : ∀ x ∈ μ.s, W x = F (W' x))
    (h : IsGraph μ W A D) : IsGraph μ W' A D := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨fun p => φ (p.1, F p.2), fun x hx => by rw [hφ x hx, hF x hx]⟩

/-- Admissible points: a finite set avoiding the exceptions. -/
lemma exists_admissible (J : Finset ℚ) (P k : ℕ) (h : J.card + k ≤ P) :
    ∃ T : Finset ℚ, T ⊆ Qset P ∧ Disjoint T J ∧ k ≤ T.card := by
  refine ⟨Qset P \ J, sdiff_subset, sdiff_disjoint, ?_⟩
  have h1 := card_Qset_ge P
  have h2 : (Qset P \ J).card + J.card ≥ (Qset P).card := by
    have := Finset.card_sdiff_add_card_inter (Qset P) J
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := Qset P) (s₂ := J))
    omega
  omega

lemma Cap.m_nonneg {P j : ℕ} {m : ℝ} (h : Cap μ W A D P j m) (hP : j < P) : 0 ≤ m := by
  obtain ⟨J, hJ, h⟩ := h
  obtain ⟨T, hT, hTJ, hk⟩ := exists_admissible J P 1 (by omega)
  obtain ⟨t, htT⟩ := Finset.card_pos.1 (show 0 < T.card by omega)
  exact (μ.Hc_nonneg _ _).trans (h t (hT htT) (Finset.disjoint_left.1 hTJ htT))

/-- Two distinct admissible points determine `D`: `H(D | W) ≤ 2 m`. -/
lemma Cap.h_le_two {P j : ℕ} {m : ℝ} (h : Cap μ W A D P j m) (hP : j + 2 ≤ P) :
    μ.Hc D W ≤ 2 * m := by
  obtain ⟨J, hJ, h⟩ := h
  obtain ⟨T, hT, hTJ, hk⟩ := exists_admissible J P 2 (by omega)
  obtain ⟨t1, ht1, t2, ht2, hne⟩ := Finset.one_lt_card.1 (show 1 < T.card by omega)
  have hn : ((t1 : ℝ) - t2) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
  have e1 := h t1 (hT ht1) (Finset.disjoint_left.1 hTJ ht1)
  have e2 := h t2 (hT ht2) (Finset.disjoint_left.1 hTJ ht2)
  have hD : μ.Hc D W ≤ μ.Hc (fun x => (Pt A D t1 x, Pt A D t2 x)) W :=
    μ.Hc_le_of_det W (fun p => (p.1.1 - p.1.2) / ((t1 : ℝ) - t2)) (fun x _ => by
      simp only [Pt]; field_simp; ring)
  linarith [μ.Hc_pair_le (Pt A D t1) (Pt A D t2) W]

end caps

end AK
