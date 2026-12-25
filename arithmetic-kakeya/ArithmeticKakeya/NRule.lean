import ArithmeticKakeya.NRec
import ArithmeticKakeya.Defs2

/-!
# Part II §4–§5: the rule (N7) from exact rational data

All numeric side conditions are collected in `NData.ok`, a decidable statement over `ℚ`.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace AK
open KT KT.FinDist

/-- The basic constants of (N1) with `j` samples, from row 0 with coefficients `f, g`. -/
def Kb (f g : ℚ) (j : ℕ) : ℚ := ((f - g) * ((j : ℚ) - 2) + (f + 1)) / (f - g)
def Lb (f g : ℚ) (j : ℕ) : ℚ := ((f - g) * ((j : ℚ) * (j - 1) / 2) + j * (f + 1) - 1) / (f - g)

/-- The basic height: enough for (N1) with up to `J` samples. -/
def R1of (n0 J : ℕ) : ℕ := 4 * (J + 1) * Q n0 (J + 1) + 2 * ((J + 1) * (J + 1))

/-- (N1) for graphs with `j ≥ 2` samples, as a `GraphRule`. -/
theorem graphRule_basic {n0 : ℕ} {f g : ℚ} (hR : Row0 n0 f g) (hfg : 1 ≤ f - g) {j J : ℕ}
    (hj : 2 ≤ j) (hjJ : j ≤ J) : GraphRule (Kb f g j) (Lb f g j) (R1of n0 J) := by
  intro α ω _ μ W Q Y φ hφ e he
  have hfg' : (1 : ℝ) ≤ (f : ℝ) - g := by exact_mod_cast hfg
  obtain ⟨m', rfl⟩ : ∃ m', j = m' + 1 := ⟨j - 1, by omega⟩
  have hQm := Q_mono n0 (show m' + 2 ≤ J + 1 by omega)
  have h := graph_N1 hR hfg' (m := m') (by omega) μ W Q Y φ hφ he
    (by unfold R1of; nlinarith) (by unfold R1of; nlinarith)
  have hD : (0 : ℝ) < (f : ℝ) - g := by linarith
  unfold Kb Lb; push_cast
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hD]
  rw [show ∀ A B : ℝ, (A + B / ((f : ℝ) - g)) * ((f : ℝ) - g) = A * ((f : ℝ) - g) + B from
    fun A B => by field_simp]
  have : ((m' : ℝ) + 1 - 2) = (m' : ℝ) - 1 := by ring
  have h2 : ((m' : ℝ) + 1) * ((m' : ℝ) + 1 - 1) / 2 = (m' : ℝ) * (m' + 1) / 2 := by ring
  rw [this, h2]
  unfold c0C at h ⊢
  push_cast at h
  nlinarith [h]

/-- The data of one nested calculation: `n = m + 1` copies and the sample counts `N k`. -/
structure NData where
  f : ℚ
  g : ℚ
  m : ℕ
  N : ℕ → ℕ
  Ks : ℚ
  Ls : ℚ

namespace NData
variable (d : NData)

def δ : ℚ := 1 / (d.f - d.g)
def P (k : ℕ) : ℚ := Kb d.f d.g (d.m + 2 - k)
def Lp (k : ℕ) : ℚ := Lb d.f d.g (d.m + 2 - k)
def Kq (k : ℕ) : ℚ := Kb d.f d.g (d.N k)
def Lq (k : ℕ) : ℚ := Lb d.f d.g (d.N k)
def w (k : ℕ) : ℚ := if k = d.m then 1 - d.δ else 1

/-- The coefficients of `f_k(g_x x + g_u u + g_e e)`. -/
def Fq (k : ℕ) (G : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  if k = 1 then
    ((-1 - G.1) / d.Lq k, (-G.2.1) / d.Lq k, (d.Kq k + 1 - G.2.2) / d.Lq k)
  else
    let den := d.Lp k - d.P k - 1
    let Dx := (-((k : ℚ) - 1 + d.P k) - G.1) / den
    let Du := (1 - G.2.1) / den
    let De := ((k : ℚ) * (k - 1) / 2 + k * d.Lp k - G.2.2) / den
    ((-(k : ℚ) - G.1 - (d.Kq k - 1) * Dx) / d.Lq k,
     (-G.2.1 - (d.Kq k - 1) * Du) / d.Lq k,
     ((k : ℚ) * d.Kq k + ((k : ℚ) + 1) * k / 2 - G.2.2 - (d.Kq k - 1) * De) / d.Lq k)

def Gq : ℕ → ℚ × ℚ × ℚ
  | 0 => (0, 0, 0)
  | k + 1 => let G := Gq k; let F := d.Fq (k+1) G
      (G.1 + d.w (k+1) * F.1, G.2.1 + d.w (k+1) * F.2.1, G.2.2 + d.w (k+1) * F.2.2)

def Kn : ℚ := ((d.f - d.g) * ((d.m : ℚ) - 1) + (d.f + 1)) / (d.f - d.g)
def Ln : ℚ := ((d.f - d.g) * ((d.m : ℚ) * (d.m + 1) / 2) + (d.m + 1) * (d.f + 1) - 1) / (d.f - d.g)

/-- The slope of `S ↦ S + w_k f_k(S)`. -/
def slope (k : ℕ) : ℚ :=
  if k = 1 then 1 - d.w k / d.Lq k
  else 1 + d.w k * (-1 + (d.Kq k - 1) / (d.Lp k - d.P k - 1)) / d.Lq k

/-- Every numeric side condition. -/
def ok : Prop :=
  1 ≤ d.f - d.g ∧ 1 ≤ d.m ∧
  (∀ k ∈ Finset.Icc 1 d.m, 2 ≤ d.N k ∧ 1 ≤ d.Kq k ∧ 2 * d.Kq k ≤ d.Lq k ∧
    0 ≤ d.slope k ∧ (2 ≤ k → 0 < d.Lp k - d.P k - 1)) ∧
  0 < 1 - (d.Gq d.m).2.1 ∧
  d.Ks * (1 - (d.Gq d.m).2.1) ≤ d.Kn + (d.Gq d.m).1 ∧
  d.Ln - (d.Gq d.m).2.2 ≤ d.Ls * (1 - (d.Gq d.m).2.1) ∧
  1 ≤ d.Ks ∧ 2 * d.Ks ≤ d.Ls

instance : DecidablePred ok := fun d => by unfold ok; infer_instance

end NData

namespace NData
variable (d : NData)

/-- The real parameter functions. -/
def rP (k : ℕ) : ℝ := d.P k
def rLp (k : ℕ) : ℝ := d.Lp k
def rKq (k : ℕ) : ℝ := d.Kq k
def rLq (k : ℕ) : ℝ := d.Lq k
def rw (k : ℕ) : ℝ := d.w k

lemma Fst_eval (x u e : ℝ) (k : ℕ) (G : ℚ × ℚ × ℚ) :
    Fst d.rP d.rLp d.rKq d.rLq x u e k (G.1 * x + G.2.1 * u + G.2.2 * e) =
      (d.Fq k G).1 * x + (d.Fq k G).2.1 * u + (d.Fq k G).2.2 * e := by
  unfold Fst fF fD Fq rP rLp rKq rLq
  by_cases hk : k = 1
  · subst hk; simp only [if_true]; push_cast; ring
  · simp only [hk, if_false]; push_cast; ring

lemma Gr_eval (x u e : ℝ) : ∀ k, Gr d.rP d.rLp d.rKq d.rLq d.rw x u e k =
    (d.Gq k).1 * x + (d.Gq k).2.1 * u + (d.Gq k).2.2 * e
  | 0 => by simp [Gr, Gq]
  | k + 1 => by
    rw [Gr, Gr_eval x u e k, Fst_eval]
    simp only [Gq, rw]; push_cast; ring

lemma mono_of_slope {k : ℕ} (hs : 0 ≤ d.slope k) (hLq : 0 < d.Lq k)
    (hden : k ≠ 1 → 0 < d.Lp k - d.P k - 1) (x u e S S' : ℝ) (hSS : S ≤ S') :
    S + d.rw k * Fst d.rP d.rLp d.rKq d.rLq x u e k S ≤
      S' + d.rw k * Fst d.rP d.rLp d.rKq d.rLq x u e k S' := by
  have hLq' : (d.Lq k : ℝ) ≠ 0 := by exact_mod_cast hLq.ne'
  have key : S' + d.rw k * Fst d.rP d.rLp d.rKq d.rLq x u e k S' -
      (S + d.rw k * Fst d.rP d.rLp d.rKq d.rLq x u e k S) = (d.slope k : ℝ) * (S' - S) := by
    unfold Fst fF fD slope rP rLp rKq rLq rw
    by_cases hk : k = 1
    · subst hk; simp only [if_true]; push_cast; field_simp; ring
    · have hd : (d.Lp k : ℝ) - d.P k - 1 ≠ 0 := by
        have := hden hk; exact_mod_cast this.ne'
      simp only [hk, if_false]; push_cast; field_simp; ring
  have : (0 : ℝ) ≤ (d.slope k : ℝ) * (S' - S) :=
    mul_nonneg (by exact_mod_cast hs) (by linarith)
  linarith

/-- The two heights. -/
def R1 (n0 J : ℕ) : ℕ := R1of n0 J
def R2 (n0 J : ℕ) : ℕ :=
  4 * (d.m + 2) * Q n0 (d.m + 2) * R1 n0 J + 2 * ((d.m + 2) * (d.m + 2)) * R1 n0 J +
    2 * ((d.m + 2) * (((d.m + 2) * R1 n0 J + 2) * R1 n0 J)) * R1 n0 J

lemma two_le_R2 (n0 J : ℕ) : 2 ≤ d.R2 n0 J := by
  have h1 : 2 ≤ R1 n0 J := by
    unfold R1 R1of
    have : 2 ≤ 2 * ((J + 1) * (J + 1)) := by
      have : 1 ≤ (J + 1) * (J + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
      omega
    omega
  have h2 : R1 n0 J ≤ 4 * (d.m + 2) * Q n0 (d.m + 2) * R1 n0 J :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (Q_pos _ _))
  unfold R2
  exact h1.trans (h2.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))

/-- **(N7) for graphs.** -/
theorem graphRule (hok : d.ok) {n0 : ℕ} (hR : Row0 n0 d.f d.g) {J : ℕ}
    (hJ : ∀ k ∈ Finset.Icc 1 d.m, d.N k ≤ J) (hJm : d.m ≤ J) :
    GraphRule d.Ks d.Ls (d.R2 n0 J) := by
  intro α ω _ μ W Q Y φ hφ e he
  obtain ⟨hfg, hm1, hk, hgu, hKs, hLs, hKs1, hLs2⟩ := hok
  have hfg' : (1 : ℝ) ≤ (d.f : ℝ) - d.g := by exact_mod_cast hfg
  have hR1 : 2 ≤ R1 n0 J := by unfold R1 R1of; nlinarith
  have hkk : ∀ k, 1 ≤ k → k ≤ d.m → k ∈ Finset.Icc 1 d.m := fun k h1 h2 =>
    Finset.mem_Icc.2 ⟨h1, h2⟩
  have main := nested_graph hR hfg' hm1 d.rP d.rLp d.rKq d.rLq d.rw hR1
    (fun k h2 hkm => by
      unfold rP rLp P Lp
      exact graphRule_basic hR hfg (by omega) (by omega))
    (fun k h2 hkm => by
      have := (hk k (hkk k (by omega) hkm)).2.2.2.2 h2
      unfold rP rLp; exact_mod_cast this)
    (fun k h1 hkm => by
      unfold rKq rLq Kq Lq
      exact graphRule_basic hR hfg (hk k (hkk k h1 hkm)).1 (hJ k (hkk k h1 hkm)))
    (fun k h1 hkm => by unfold rKq; exact_mod_cast (hk k (hkk k h1 hkm)).2.1)
    (fun k h1 hkm => by unfold rKq rLq; exact_mod_cast (hk k (hkk k h1 hkm)).2.2.1)
    (fun k h1 hkm => by
      have h1' := (hk k (hkk k h1 hkm)).2.1
      have h2' := (hk k (hkk k h1 hkm)).2.2.1
      unfold rKq rLq
      have : (d.Kq k : ℝ) + 1 ≤ d.Lq k := by exact_mod_cast (by linarith : d.Kq k + 1 ≤ d.Lq k)
      exact this)
    (fun x u e k h1 hkm S S' hSS => by
      obtain ⟨_, hK1, hL2, hsl, hd⟩ := hk k (hkk k h1 hkm)
      exact d.mono_of_slope hsl (by linarith) (fun h => hd (by omega)) x u e S S' hSS)
    (fun k hk' => by unfold rw w; rw [if_neg (by omega)]; simp)
    (by unfold rw w δ; rw [if_pos rfl]; push_cast; ring)
    (by unfold R2; exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    (by unfold R2; exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
    (by unfold R2; exact Nat.le_add_left _ _)
    μ W Q Y φ hφ he
  rw [Gr_eval] at main
  set x := μ.Ic Q Y W
  set u := c0C μ Q Y W
  set G := d.Gq d.m
  have hx : 0 ≤ x := μ.Ic_nonneg _ _ _
  have hR2 : 1 ≤ d.R2 n0 J := (d.two_le_R2 n0 J).trans' (by norm_num)
  have he0 : 0 ≤ e := (μ.Ic_nonneg _ _ _).trans (he 1 one_ne_zero (by rw [ht_one]; exact hR2))
  have hgu' : (0 : ℝ) < 1 - G.2.1 := by exact_mod_cast hgu
  have hKn : ((d.f - d.g) * ((d.m : ℝ) - 1) + (d.f + 1)) / (d.f - d.g) = (d.Kn : ℝ) := by
    unfold Kn; push_cast; ring
  have hLn : ((d.f - d.g) * ((d.m : ℝ) * (d.m + 1) / 2) + (d.m + 1) * (d.f + 1) - 1) /
      (d.f - d.g) = (d.Ln : ℝ) := by
    unfold Ln; push_cast; ring
  push_cast at main
  rw [hKn, hLn] at main
  have hKs' : (d.Ks : ℝ) * (1 - G.2.1) ≤ d.Kn + G.1 := by exact_mod_cast hKs
  have hLs' : (d.Ln : ℝ) - G.2.2 ≤ d.Ls * (1 - G.2.1) := by exact_mod_cast hLs
  -- (K_n + g_x) x ≤ (1 - g_u) u + (L_n - g_e) e
  have h1 : ((d.Kn : ℝ) + G.1) * x ≤ (1 - G.2.1) * u + ((d.Ln : ℝ) - G.2.2) * e := by linarith
  have h2 : (d.Ks : ℝ) * (1 - G.2.1) * x ≤ ((d.Kn : ℝ) + G.1) * x :=
    mul_le_mul_of_nonneg_right hKs' hx
  have h3 : ((d.Ln : ℝ) - G.2.2) * e ≤ d.Ls * (1 - G.2.1) * e :=
    mul_le_mul_of_nonneg_right hLs' he0
  have h4 : (1 - G.2.1) * ((d.Ks : ℝ) * x) ≤ (1 - G.2.1) * (u + d.Ls * e) := by nlinarith
  exact le_of_mul_le_mul_left h4 hgu'

/-- **(N7)** as a sample rule: `(K*, 1, 1)/L*` at height `R_2`. -/
theorem sampleRule (hok : d.ok) {n0 : ℕ} (hR : Row0 n0 d.f d.g) {J : ℕ}
    (hJ : ∀ k ∈ Finset.Icc 1 d.m, d.N k ≤ J) (hJm : d.m ≤ J) :
    SampleRule (d.Ks / d.Ls) (1 / d.Ls) (1 / d.Ls) (d.R2 n0 J) := by
  classical
  intro α ω _ μ W Q Y
  have hG : GraphRule d.Ks d.Ls (d.R2 n0 J) := d.graphRule hok hR hJ hJm
  obtain ⟨_, _, _, _, _, _, hKs1, hLs2⟩ := hok
  have hR2 : 2 ≤ d.R2 n0 J := d.two_le_R2 n0 J
  set T : Finset ℚ := (Qset (d.R2 n0 J)).filter (· ≠ 0) with hT
  have hTne : T.Nonempty := ⟨1, by
    simp only [hT, Finset.mem_filter, mem_Qset, ht_one]; exact ⟨by omega, one_ne_zero⟩⟩
  obtain ⟨η, hηT, hηmax⟩ := Finset.exists_max_image T
    (fun c : ℚ => μ.Ic Q (fun x => Y x + (c : ℝ) * Q x) W) hTne
  simp only [hT, Finset.mem_filter, mem_Qset] at hηT
  refine ⟨η, hηT.2, hηT.1, ?_⟩
  have hp := pair_rule hG (by exact_mod_cast hKs1) (by exact_mod_cast hLs2) hR2 μ W Q Y
    (e := μ.Ic Q (fun x => Y x + (η : ℝ) * Q x) W) (fun c hc hcR => hηmax c (by
      simp only [hT, Finset.mem_filter, mem_Qset]; exact ⟨hcR, hc⟩))
  have hL : (0 : ℝ) < d.Ls := by
    have : (0 : ℚ) < d.Ls := by linarith
    exact_mod_cast this
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, ← add_div,
    div_le_iff₀ hL, one_mul, one_mul]
  linarith

end NData

end AK
