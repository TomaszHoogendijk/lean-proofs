import ArithmeticKakeya.NGraph
import ArithmeticKakeya.Table
import ArithmeticKakeya.NHash

/-!
# Part II §3: passing (N1) from graphs to arbitrary pairs

Part 1: the table reduction, with a loss `L · H(Q | Y, W)`.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

namespace AK
open KT KT.FinDist

/-- `K x ≤ u + L e` on graphs, for every bound `e` of the translates of height `≤ R`. -/
def GraphRule (K L : ℝ) (R : ℕ) : Prop :=
  ∀ {α ω : Type} [DecidableEq ω] (μ : FinDist α) (W : α → ω) (Q Y : α → ℝ) (φ : ℝ × ω → ℝ),
    (∀ x ∈ μ.s, Q x = φ (Y x, W x)) → ∀ e : ℝ,
    (∀ c : ℚ, c ≠ 0 → ht c ≤ R → μ.Ic Q (fun x => Y x + (c : ℝ) * Q x) W ≤ e) →
    K * μ.Ic Q Y W ≤ c0C μ Q Y W + L * e

/-- The table reduction: `K x ≤ H(Y) - H(Q) + L e + L·H(Q | Y)`. -/
theorem table_rule {K L : ℝ} {R : ℕ} (hG : GraphRule K L R) (hK : 0 ≤ K) (hL : 1 ≤ L)
    {α ω : Type} [DecidableEq ω] (μ : FinDist α) (W : α → ω) (Q Y : α → ℝ) {e : ℝ}
    (he : ∀ c : ℚ, c ≠ 0 → ht c ≤ R → μ.Ic Q (fun x => Y x + (c : ℝ) * Q x) W ≤ e) :
    K * μ.Ic Q Y W ≤ μ.Hc Y W - μ.Hc Q W + L * e + L * (μ.Hc Q W - μ.Ic Q Y W) := by
  classical
  set ν := tabSpace μ W Q Y with hν
  set Wn : α × (ℝ → ℝ) → ω × (ℝ → ℝ) := fun z => (W z.1, z.2) with hWn
  set Y' : α × (ℝ → ℝ) → ℝ := fun z => Y z.1 with hY'
  set Q' : α × (ℝ → ℝ) → ℝ := fun z => z.2 (Y z.1) with hQ'
  have hlaw := tab_law μ W Q Y
  -- y' = y
  have hy : ν.Hc Y' Wn = μ.Hc Y W := tab_ci μ W Q Y
  -- u' and its comparison with u
  set u' := ν.Hc Y' (fun z => (Wn z, Q' z)) with hu'
  set u := μ.Hc Y (fun x => (W x, Q x)) with hu
  have hu'u : u' ≤ u := by
    refine (ν.Hc_anti (W := fun z => (W z.1, Q' z)) (W' := fun z => (Wn z, Q' z))
      (fun p => (p.1.1, p.2)) (fun _ _ => rfl)).trans (le_of_eq ?_)
    exact Hc_of_sameLaw (hlaw.comp (fun p => (p.2.1, (p.1, p.2.2))))
  have hx' : ν.Ic Q' Y' Wn = ν.Hc Y' Wn - u' := by
    rw [ν.Ic_comm, ν.Ic_eq]
  have hx : μ.Ic Q Y W = μ.Hc Y W - u := by rw [μ.Ic_comm, μ.Ic_eq]
  -- x' ≤ H(Q)
  have hxQ : ν.Ic Q' Y' Wn ≤ μ.Hc Q W := by
    refine (ν.Ic_le_Hc Q' Y' Wn).trans ?_
    refine (ν.Hc_anti (W := fun z => W z.1) (W' := Wn) Prod.fst (fun _ _ => rfl)).trans
      (le_of_eq ?_)
    exact Hc_of_sameLaw (hlaw.comp (fun p => (p.2.2, p.1)))
  -- the translates
  have he' : ∀ c : ℚ, c ≠ 0 → ht c ≤ R →
      ν.Ic Q' (fun z => Y' z + (c : ℝ) * Q' z) Wn ≤ e + (u - u') := by
    intro c hc hcR
    have h1 := he c hc hcR
    rw [ν.Ic_comm, ν.Ic_eq] at *
    rw [μ.Ic_comm, μ.Ic_eq] at h1
    have a1 : ν.Hc (fun z => Y' z + (c : ℝ) * Q' z) Wn ≤
        μ.Hc (fun x => Y x + (c : ℝ) * Q x) W := by
      refine (ν.Hc_anti (W := fun z => W z.1) (W' := Wn) Prod.fst (fun _ _ => rfl)).trans
        (le_of_eq ?_)
      exact Hc_of_sameLaw (hlaw.comp (fun p => (p.2.1 + (c : ℝ) * p.2.2, p.1)))
    have a2 : ν.Hc (fun z => Y' z + (c : ℝ) * Q' z) (fun z => (Wn z, Q' z)) = u' :=
      ν.Hc_congr_of_det _ (fun p => p.1 + (c : ℝ) * p.2.2) (fun p => p.1 - (c : ℝ) * p.2.2)
        (fun _ _ => rfl) (fun _ _ => by ring)
    have a3 : μ.Hc (fun x => Y x + (c : ℝ) * Q x) (fun x => (W x, Q x)) = u :=
      μ.Hc_congr_of_det _ (fun p => p.1 + (c : ℝ) * p.2.2) (fun p => p.1 - (c : ℝ) * p.2.2)
        (fun _ _ => rfl) (fun _ _ => by ring)
    linarith
  have hrule := hG ν Wn Q' Y' (fun p => p.2.2 p.1) (fun _ _ => rfl) _ he'
  have hc0 : c0C ν Q' Y' Wn = u' := rfl
  rw [hc0, hx'] at hrule
  rw [hx]
  rw [hx'] at hxQ
  have hxx : μ.Hc Y W - u ≤ ν.Hc Y' Wn - u' := by rw [hy]; linarith
  have : K * (μ.Hc Y W - u) ≤ K * (ν.Hc Y' Wn - u') := mul_le_mul_of_nonneg_left hxx hK
  rw [hy] at hrule hxQ this
  nlinarith

/-! ### Part 2: helpers for the hashing limit -/

lemma Hc_le_log_fin {Ω γ : Type*} [DecidableEq γ] (ν : FinDist Ω) {p0 r : ℕ} [Fact p0.Prime]
    (X : Ω → Fin r → ZMod p0) (Z : Ω → γ) : ν.Hc X Z ≤ r * Real.log p0 := by
  classical
  refine (ν.Hc_le_H X Z).trans ((ν.H_le_log_card X).trans ?_)
  have hp : (0 : ℝ) < p0 := by exact_mod_cast (Fact.out : p0.Prime).pos
  have hc : ((ν.s.image X).card : ℝ) ≤ (p0 : ℝ) ^ r := by
    have : (ν.s.image X).card ≤ Fintype.card (Fin r → ZMod p0) := Finset.card_le_univ _
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
    exact_mod_cast this
  have hpos : (0 : ℝ) < (ν.s.image X).card := by
    exact_mod_cast (ν.s_nonempty.image X).card_pos
  calc Real.log ((ν.s.image X).card) ≤ Real.log ((p0 : ℝ) ^ r) := Real.log_le_log hpos hc
    _ = r * Real.log p0 := by rw [Real.log_pow]

lemma exists_lin_inj {l : ℕ} (V : Finset (Fin l → ℝ)) :
    ∃ g : (Fin l → ℝ) →ₗ[ℝ] ℝ, Set.InjOn g V := by
  classical
  set Z := ((V ×ˢ V).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 - p.2) with hZ
  obtain ⟨g, hg⟩ := exists_sep (K := ℝ) Z (by
    intro z hz
    simp only [hZ, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hz
    obtain ⟨p, ⟨_, hp⟩, rfl⟩ := hz
    exact sub_ne_zero.2 hp)
  refine ⟨g, fun v hv v' hv' h => ?_⟩
  by_contra hne
  have h' : g (v - v') = 0 := by rw [map_sub, h, sub_self]
  exact hg (v - v') (by
    simp only [hZ, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    exact ⟨(v, v'), ⟨⟨hv, hv'⟩, hne⟩, rfl⟩) h'

section injT
variable {Ω β β' γ ω : Type*} [DecidableEq β] [DecidableEq β'] [DecidableEq γ] [DecidableEq ω]
  [Nonempty β] (ν : FinDist Ω)

lemma Hc_inj_left (X : Ω → β) (Z : Ω → γ) (g : β → β')
    (hg : Set.InjOn g (ν.s.image X : Set β)) : ν.Hc (fun z => g (X z)) Z = ν.Hc X Z := by
  classical
  refine ν.Hc_congr_of_det Z (fun p => g p.1)
    (fun p => Function.invFunOn g (ν.s.image X : Set β) p.1) (fun _ _ => rfl) (fun z hz => ?_)
  exact (hg.leftInvOn_invFunOn (Finset.mem_coe.2 (Finset.mem_image_of_mem X hz))).symm

lemma Hc_inj_cond (X : Ω → γ) (W : Ω → ω) (Y : Ω → β) (g : β → β')
    (hg : Set.InjOn g (ν.s.image Y : Set β)) :
    ν.Hc X (fun z => (W z, g (Y z))) = ν.Hc X (fun z => (W z, Y z)) := by
  classical
  refine ν.Hc_cond_congr (fun p => (p.1, g p.2))
    (fun p => (p.1, Function.invFunOn g (ν.s.image Y : Set β) p.2)) (fun _ _ => rfl)
    (fun z hz => ?_)
  simp only [Prod.mk.injEq, true_and]
  exact (hg.leftInvOn_invFunOn (Finset.mem_coe.2 (Finset.mem_image_of_mem Y hz))).symm

lemma Ic_inj (A B : Ω → β) (W : Ω → ω) (g : β → β') (hA : Set.InjOn g (ν.s.image A : Set β))
    (hB : Set.InjOn g (ν.s.image B : Set β)) :
    ν.Ic (fun z => g (A z)) (fun z => g (B z)) W = ν.Ic A B W := by
  rw [ν.Ic_eq, ν.Ic_eq, Hc_inj_left ν A W g hA, Hc_inj_cond ν _ W B g hB,
    Hc_inj_left ν A _ g hA]

end injT

/-! ### Part 3: one hashing step for a fixed number of copies -/

theorem lift_fixed {K L : ℝ} {R : ℕ} (hG : GraphRule K L R) (hK : 0 ≤ K) (hL : 1 ≤ L)
    {α ω : Type} [DecidableEq ω] (μ : FinDist α) (W : α → ω) (Q Y : α → ℝ) {e : ℝ}
    (he : ∀ c : ℚ, c ≠ 0 → ht c ≤ R → μ.Ic Q (fun x => Y x + (c : ℝ) * Q x) W ≤ e)
    {p0 : ℕ} [Fact p0.Prime] (S : Finset ℝ) (hS : ∀ x ∈ μ.s, Q x ∈ S ∧ Y x ∈ S)
    (ψ : ℝ → ZMod p0) (hinj : Set.InjOn ψ S)
    (hlin : ∀ t : ℚ, t.den ≤ R → ∃ φ : ℝ → ZMod p0, ∀ a ∈ S, ∀ d ∈ S,
        φ (a + (t : ℝ) * d) = ψ a + ((t.num : ZMod p0) * ((t.den : ℕ) : ZMod p0)⁻¹) * ψ d)
    (l : ℕ) (hl : 0 < l) {ε : ℝ} (hε : 0 < ε) (r : ℕ)
    (hr : (r : ℝ) * Real.log p0 ≤ l * (μ.Hc Q (fun x => (Y x, W x)) - 2 * ε))
    (hau : μ.Hc Q (fun x => (Y x, W x)) ≤ μ.Hc Y (fun x => (Q x, W x))) :
    l * (K * μ.Ic Q Y W) ≤ l * (μ.Hc Y W - μ.Hc Q W + L * e) +
      (K + 1 + 2 * L) * ((1 - (1 - densVar μ W Q Y / (l * ε ^ 2))) * (r * Real.log p0) +
        (1 - (1 - densVar μ W Y Q / (l * ε ^ 2))) * (r * Real.log p0) +
        2 * Real.exp (-(l * ε))) +
      L * (l * μ.Hc Q (fun x => (Y x, W x)) - r * Real.log p0) := by
  classical
  set ρ : ℝ := r * Real.log p0 with hρ
  set a := μ.Hc Q (fun x => (Y x, W x)) with ha
  set u := μ.Hc Y (fun x => (Q x, W x)) with hu
  have hinjQ : Set.InjOn ψ (μ.s.image Q : Set ℝ) := hinj.mono (by
    intro z hz; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hz
    obtain ⟨x, hx, rfl⟩ := hz; exact (hS x hx).1)
  have hinjY : Set.InjOn ψ (μ.s.image Y : Set ℝ) := hinj.mono (by
    intro z hz; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hz
    obtain ⟨x, hx, rfl⟩ := hz; exact (hS x hx).2)
  have hl' : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have sq := step_hash_sum μ W Q Y ψ hinjQ l hl hε r hr
  have sy := step_hash_sum μ W Y Q ψ hinjY l hl hε r
    (hr.trans (mul_le_mul_of_nonneg_left (by linarith) hl'))
  have hsum := add_le_add sq sy
  rw [← mul_add, ← Finset.sum_add_distrib] at hsum
  obtain ⟨Φ, -, hΦ⟩ := Finset.exists_le_of_sum_le (s := Finset.univ)
    (f := fun _ : Matrix (Fin r) (Fin l) (ZMod p0) =>
      ((1 - densVar μ W Q Y / (l * ε ^ 2)) * (r * Real.log p0) - Real.exp (-(l * ε))) +
      ((1 - densVar μ W Y Q / (l * ε ^ 2)) * (r * Real.log p0) - Real.exp (-(l * ε))))
    (g := fun Φ => (μ.pw l).Hc (fun f => Φ.mulVec (fun k => ψ (Q (f k))))
          (fun f => (vec l Y f, vec l W f)) +
        (μ.pw l).Hc (fun f => Φ.mulVec (fun k => ψ (Y (f k))))
          (fun f => (vec l Q f, vec l W f))) Finset.univ_nonempty (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact hsum)
  set ν := μ.pw l with hν
  set Wl := vec l W with hWl
  set Ql := vec l Q with hQl
  set Yl := vec l Y with hYl
  set hq : (Fin l → α) → Fin r → ZMod p0 := fun f => Φ.mulVec (fun k => ψ (Q (f k))) with hhq
  set hy : (Fin l → α) → Fin r → ZMod p0 := fun f => Φ.mulVec (fun k => ψ (Y (f k))) with hhy
  set Bq := ν.Hc hq (fun f => (Yl f, Wl f)) with hBq
  set By := ν.Hc hy (fun f => (Ql f, Wl f)) with hBy
  set C : (Fin l → α) → (Fin r → ZMod p0) × (Fin r → ZMod p0) := fun f => (hq f, hy f) with hC
  set HC := ν.Hc C Wl with hHC
  set W' := fun f => (Wl f, C f) with hW'
  have hBqρ : Bq ≤ ρ := Hc_le_log_fin ν hq _
  have hByρ : By ≤ ρ := Hc_le_log_fin ν hy _
  have hHCle : HC ≤ 2 * ρ := by
    have := ν.Hc_pair_le hq hy Wl
    have h1 := Hc_le_log_fin ν hq Wl; have h2 := Hc_le_log_fin ν hy Wl
    simp only [hHC, hC]; linarith
  have hHCge : Bq + By ≤ HC := by
    have c1 := ν.Hc_chain hq hy Wl
    have c2 : Bq ≤ ν.Hc hq Wl :=
      ν.Hc_anti (W := Wl) (W' := fun f => (Yl f, Wl f)) Prod.snd (fun _ _ => rfl)
    have c3 : By ≤ ν.Hc hy (fun f => (Wl f, hq f)) :=
      ν.Hc_anti (W := fun f => (Wl f, hq f)) (W' := fun f => (Ql f, Wl f))
        (fun p => (p.2, Φ.mulVec (fun k => ψ (p.1 k)))) (fun _ _ => rfl)
    simp only [hHC, hC]; linarith
  -- copies
  have py : ν.Hc Yl Wl = l * μ.Hc Y W := pw_Hc μ l Y W
  have pq : ν.Hc Ql Wl = l * μ.Hc Q W := pw_Hc μ l Q W
  have ppair : ∀ (X Z : α → ℝ), ν.Hc (vec l X) (fun f => (vec l Z f, Wl f)) =
      l * μ.Hc X (fun x => (Z x, W x)) := by
    intro X Z
    rw [← pw_Hc μ l X (fun x => (Z x, W x))]
    exact ν.Hc_cond_congr (fun v => (fun i => (v i).1, fun i => (v i).2))
      (fun p => fun i => (p.1 i, p.2 i)) (fun _ _ => rfl) (fun _ _ => rfl)
  have pa : ν.Hc Ql (fun f => (Yl f, Wl f)) = l * a := ppair Q Y
  have pu : ν.Hc Yl (fun f => (Ql f, Wl f)) = l * u := ppair Y Q
  -- the hashed quantities
  have Ey : ν.Hc Yl W' = l * μ.Hc Y W + Bq - HC := by
    have cs := Hc_cond_split ν Yl C Wl
    have hCY : ν.Hc C (fun f => (Wl f, Yl f)) = Bq := by
      rw [ν.Hc_congr_of_det (X := C) (Y := hq) (fun f => (Wl f, Yl f))
        (fun p => (p.1, Φ.mulVec (fun k => ψ (p.2.2 k)))) (fun p => p.1.1)
        (fun _ _ => rfl) (fun _ _ => rfl)]
      exact ν.Hc_cond_congr Prod.swap Prod.swap (fun _ _ => rfl) (fun _ _ => rfl)
    rw [hW', cs, hCY, py]
  have Eq' : ν.Hc Ql W' = l * μ.Hc Q W + By - HC := by
    have cs := Hc_cond_split ν Ql C Wl
    have hCQ : ν.Hc C (fun f => (Wl f, Ql f)) = By := by
      rw [ν.Hc_congr_of_det (X := C) (Y := hy) (fun f => (Wl f, Ql f))
        (fun p => (Φ.mulVec (fun k => ψ (p.2.2 k)), p.1)) (fun p => p.1.2)
        (fun _ _ => rfl) (fun _ _ => rfl)]
      exact ν.Hc_cond_congr Prod.swap Prod.swap (fun _ _ => rfl) (fun _ _ => rfl)
    rw [hW', cs, hCQ, pq]
  have Ea : ν.Hc Ql (fun f => (W' f, Yl f)) = l * a - Bq := by
    have cs := Hc_cond_split ν Ql C (fun f => (Yl f, Wl f))
    have h0 : ν.Hc C (fun f => ((Yl f, Wl f), Ql f)) = 0 :=
      ν.Hc_of_det _ _ (fun p => (Φ.mulVec (fun k => ψ (p.2 k)), Φ.mulVec (fun k => ψ (p.1.1 k))))
        (fun _ _ => rfl)
    have hCY : ν.Hc C (fun f => (Yl f, Wl f)) = Bq :=
      ν.Hc_congr_of_det (X := C) (Y := hq) (fun f => (Yl f, Wl f))
        (fun p => (p.1, Φ.mulVec (fun k => ψ (p.2.1 k)))) (fun p => p.1.1)
        (fun _ _ => rfl) (fun _ _ => rfl)
    have hre : ν.Hc Ql (fun f => (W' f, Yl f)) = ν.Hc Ql (fun f => ((Yl f, Wl f), C f)) :=
      ν.Hc_cond_congr (fun p => ((p.1.2, p.2), p.1.1)) (fun p => ((p.2, p.1.1), p.1.2))
        (fun _ _ => rfl) (fun _ _ => rfl)
    rw [hre, cs, h0, hCY, pa]; ring
  have Eu : ν.Hc Yl (fun f => (W' f, Ql f)) = l * u - By := by
    have cs := Hc_cond_split ν Yl C (fun f => (Ql f, Wl f))
    have h0 : ν.Hc C (fun f => ((Ql f, Wl f), Yl f)) = 0 :=
      ν.Hc_of_det _ _ (fun p => (Φ.mulVec (fun k => ψ (p.1.1 k)), Φ.mulVec (fun k => ψ (p.2 k))))
        (fun _ _ => rfl)
    have hCQ : ν.Hc C (fun f => (Ql f, Wl f)) = By :=
      ν.Hc_congr_of_det (X := C) (Y := hy) (fun f => (Ql f, Wl f))
        (fun p => (Φ.mulVec (fun k => ψ (p.2.1 k)), p.1)) (fun p => p.1.2)
        (fun _ _ => rfl) (fun _ _ => rfl)
    have hre : ν.Hc Yl (fun f => (W' f, Ql f)) = ν.Hc Yl (fun f => ((Ql f, Wl f), C f)) :=
      ν.Hc_cond_congr (fun p => ((p.1.2, p.2), p.1.1)) (fun p => ((p.2, p.1.1), p.1.2))
        (fun _ _ => rfl) (fun _ _ => rfl)
    rw [hre, cs, h0, hCQ, pu]; ring
  -- translates
  set Tl : ℚ → (Fin l → α) → Fin l → ℝ := fun c f i => Y (f i) + (c : ℝ) * Q (f i) with hTl
  have Et : ∀ c : ℚ, c ≠ 0 → ht c ≤ R → ν.Ic Ql (Tl c) W' ≤ l * e + (ρ - Bq) := by
    intro c hc hcR
    obtain ⟨φ, hφ⟩ := hlin c ((den_le_ht c).trans hcR)
    set cb : ZMod p0 := (c.num : ZMod p0) * ((c.den : ℕ) : ZMod p0)⁻¹ with hcb
    set M : (Fin l → α) → Fin r → ZMod p0 := fun f => Φ.mulVec (fun k => φ (Tl c f k)) with hM
    have hMeq : ∀ f ∈ ν.s, M f = hy f + cb • hq f := by
      intro f hf
      have hf' := (pw_mem μ l).1 hf
      simp only [hM, hhy, hhq, hTl]
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add]
      congr 1; funext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact hφ _ (hS _ (hf' k)).2 _ (hS _ (hf' k)).1
    have t1 : ν.Hc C (fun f => (Wl f, Tl c f)) ≤ ρ := by
      refine (ν.Hc_anti (W := fun f => (Wl f, M f)) (W' := fun f => (Wl f, Tl c f))
        (fun p => (p.1, Φ.mulVec (fun k => φ (p.2 k)))) (fun _ _ => rfl)).trans ?_
      rw [ν.Hc_congr_of_det (X := C) (Y := hq) (fun f => (Wl f, M f))
        (fun p => (p.1, p.2.2 - cb • p.1)) (fun p => p.1.1)
        (fun f hf => by simp only [hC, Prod.mk.injEq, true_and]; rw [hMeq f hf]; abel)
        (fun _ _ => rfl)]
      exact Hc_le_log_fin ν hq _
    have t2 := Hc_cond_split ν (Tl c) C Wl
    have t3 : ν.Hc (Tl c) Wl = l * μ.Hc (fun x => Y x + (c : ℝ) * Q x) W :=
      pw_Hc μ l (fun x => Y x + (c : ℝ) * Q x) W
    have t4 : ν.Hc (Tl c) (fun f => (W' f, Ql f)) = ν.Hc Yl (fun f => (W' f, Ql f)) :=
      ν.Hc_congr_of_det _ (fun p => fun i => p.1 i + (c : ℝ) * p.2.2 i)
        (fun p => fun i => p.1 i - (c : ℝ) * p.2.2 i) (fun _ _ => rfl)
        (fun _ _ => by funext i; simp [hTl, hYl, hQl, vec])
    have t5 : ν.Ic Ql (Tl c) W' = ν.Hc (Tl c) W' - ν.Hc (Tl c) (fun f => (W' f, Ql f)) := by
      rw [ν.Ic_comm, ν.Ic_eq]
    have t6 := he c hc hcR
    rw [μ.Ic_comm, μ.Ic_eq] at t6
    have t7 : μ.Hc (fun x => Y x + (c : ℝ) * Q x) (fun x => (W x, Q x)) = u := by
      rw [μ.Hc_congr_of_det (X := fun x => Y x + (c : ℝ) * Q x) (Y := Y) _
        (fun p => p.1 + (c : ℝ) * p.2.2) (fun p => p.1 - (c : ℝ) * p.2.2)
        (fun _ _ => rfl) (fun _ _ => by ring)]
      exact μ.Hc_cond_congr Prod.swap Prod.swap (fun _ _ => rfl) (fun _ _ => rfl)
    have t8 : l * μ.Hc (fun x => Y x + (c : ℝ) * Q x) W ≤ l * (e + u) :=
      mul_le_mul_of_nonneg_left (by linarith) hl'
    rw [t5, t4, Eu]
    simp only [hW'] at t2 ⊢
    rw [t2, t3]
    nlinarith
  -- the encoding
  set V : Finset (Fin l → ℝ) := ν.s.image Ql ∪ ν.s.image Yl ∪
    (Qset R).biUnion (fun c => ν.s.image (Tl c)) with hV
  obtain ⟨g, hg⟩ := exists_lin_inj V
  have hgQ : Set.InjOn g (ν.s.image Ql : Set (Fin l → ℝ)) := hg.mono (by
    intro v hv; simp only [hV, Finset.coe_union, Set.mem_union]; left; left; exact hv)
  have hgY : Set.InjOn g (ν.s.image Yl : Set (Fin l → ℝ)) := hg.mono (by
    intro v hv; simp only [hV, Finset.coe_union, Set.mem_union]; left; right; exact hv)
  have hgT : ∀ c : ℚ, ht c ≤ R → Set.InjOn g (ν.s.image (Tl c) : Set (Fin l → ℝ)) :=
    fun c hc => hg.mono (by
      intro v hv; simp only [hV, Finset.coe_union, Set.mem_union, Finset.coe_biUnion,
        Set.mem_iUnion]
      right; exact ⟨c, mem_Qset.2 hc, hv⟩)
  have hlinT : ∀ (c : ℚ) f, g (Yl f) + (c : ℝ) * g (Ql f) = g (Tl c f) := by
    intro c f
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    congr 1
  have he'' : ∀ c : ℚ, c ≠ 0 → ht c ≤ R →
      ν.Ic (fun f => g (Ql f)) (fun f => g (Yl f) + (c : ℝ) * g (Ql f)) W' ≤ l * e + (ρ - Bq) := by
    intro c hc hcR
    simp only [hlinT]
    rw [Ic_inj ν Ql (Tl c) W' g hgQ (hgT c hcR)]
    exact Et c hc hcR
  have hT := table_rule hG hK hL ν W' (fun f => g (Ql f)) (fun f => g (Yl f)) he''
  rw [Ic_inj ν Ql Yl W' g hgQ hgY, Hc_inj_left ν Yl W' g hgY, Hc_inj_left ν Ql W' g hgQ,
    ν.Ic_eq, Ea, Ey, Eq'] at hT
  have hx : μ.Ic Q Y W = μ.Hc Q W - a := by
    rw [μ.Ic_eq]; congr 1
    exact μ.Hc_cond_congr Prod.swap Prod.swap (fun _ _ => rfl) (fun _ _ => rfl)
  rw [hx]
  have k1 : K * HC ≤ K * (2 * ρ) := mul_le_mul_of_nonneg_left hHCle hK
  have hD : (ρ - Bq) + (ρ - By) ≤ (1 - (1 - densVar μ W Q Y / (l * ε ^ 2))) * ρ +
      (1 - (1 - densVar μ W Y Q / (l * ε ^ 2))) * ρ + 2 * Real.exp (-(l * ε)) := by
    simp only [hBq, hBy, hhq, hhy, hYl, hWl, hQl] at hΦ ⊢
    linarith
  have k2 : (K + 1 + 2 * L) * ((ρ - Bq) + (ρ - By)) ≤ (K + 1 + 2 * L) *
      ((1 - (1 - densVar μ W Q Y / (l * ε ^ 2))) * ρ +
      (1 - (1 - densVar μ W Y Q / (l * ε ^ 2))) * ρ + 2 * Real.exp (-(l * ε))) :=
    mul_le_mul_of_nonneg_left hD (by linarith)
  have k3 : L * (ρ - Bq) ≥ 0 := mul_nonneg (by linarith) (by linarith)
  have k4 : K * (ρ - By) ≥ 0 := mul_nonneg hK (by linarith)
  have k5 : K * (ρ - Bq) ≥ 0 := mul_nonneg hK (by linarith)
  nlinarith

/-! ### Part 4: the limit (Part II §3) -/

lemma densVar_nonneg {α ω : Type} [DecidableEq ω] (μ : FinDist α) (W : α → ω) (A D : α → ℝ) :
    0 ≤ densVar μ W A D :=
  Finset.sum_nonneg fun x hx => mul_nonneg (μ.pos x hx).le (sq_nonneg _)

/-- **(N1) passes from graphs to arbitrary pairs**: `K x ≤ y - H(Q) + L e`. -/
theorem pair_rule {K L : ℝ} {R : ℕ} (hG : GraphRule K L R) (hK : 1 ≤ K) (hL : 2 * K ≤ L)
    (hR : 2 ≤ R) {α ω : Type} [DecidableEq ω] (μ : FinDist α) (W : α → ω) (Q Y : α → ℝ) {e : ℝ}
    (he : ∀ c : ℚ, c ≠ 0 → ht c ≤ R → μ.Ic Q (fun x => Y x + (c : ℝ) * Q x) W ≤ e) :
    K * μ.Ic Q Y W ≤ μ.Hc Y W - μ.Hc Q W + L * e := by
  classical
  set y := μ.Hc Y W with hy
  set HQ := μ.Hc Q W with hHQ
  set a := μ.Hc Q (fun x => (Y x, W x)) with ha
  set u := μ.Hc Y (fun x => (Q x, W x)) with hu
  have hswapQ : μ.Hc Q (fun x => (W x, Y x)) = a :=
    μ.Hc_cond_congr Prod.swap Prod.swap (fun _ _ => rfl) (fun _ _ => rfl)
  have hswapY : μ.Hc Y (fun x => (W x, Q x)) = u :=
    μ.Hc_cond_congr Prod.swap Prod.swap (fun _ _ => rfl) (fun _ _ => rfl)
  have hx : μ.Ic Q Y W = HQ - a := by rw [μ.Ic_eq, hswapQ]
  have hid : HQ + u = y + a := by
    have c1 := μ.Hc_chain Q Y W
    have c2 := μ.Hc_chain Y Q W
    rw [Hc_swap μ Q Y W] at c1
    rw [hswapQ] at c2; rw [hswapY] at c1
    linarith
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  -- each translate costs at most `e + u`
  have htr : ∀ c : ℚ, c ≠ 0 → ht c ≤ R → μ.Hc (fun x => Y x + (c : ℝ) * Q x) W ≤ e + u := by
    intro c hc hcR
    have t6 := he c hc hcR
    rw [μ.Ic_comm, μ.Ic_eq] at t6
    have t7 : μ.Hc (fun x => Y x + (c : ℝ) * Q x) (fun x => (W x, Q x)) = u := by
      rw [μ.Hc_congr_of_det (X := fun x => Y x + (c : ℝ) * Q x) (Y := Y) _
        (fun p => p.1 + (c : ℝ) * p.2.2) (fun p => p.1 - (c : ℝ) * p.2.2)
        (fun _ _ => rfl) (fun _ _ => by ring)]
      exact hswapY
    linarith
  have ht1 : ht (1 : ℚ) ≤ R := by rw [ht_one]; omega
  have ht2 : ht (2 : ℚ) ≤ R := by
    have : ht (2 : ℚ) = 2 := by
      have := ht_intCast 2; simpa using this
    omega
  have he0 : 0 ≤ e := (μ.Ic_nonneg _ _ _).trans (he 1 one_ne_zero ht1)
  rw [hx]
  by_cases hcase : y < HQ
  · -- two translates recover the pair
    have h1 := htr 1 one_ne_zero ht1
    have h2 := htr 2 two_ne_zero ht2
    have h3 : μ.Hc (fun x => (Q x, Y x)) W ≤
        μ.Hc (fun x => (Y x + ((1 : ℚ) : ℝ) * Q x, Y x + ((2 : ℚ) : ℝ) * Q x)) W :=
      μ.Hc_le_of_det W (fun p => (p.1.2 - p.1.1, 2 * p.1.1 - p.1.2))
        (fun x _ => by push_cast; ext <;> simp <;> ring)
    have h4 := μ.Hc_pair_le (fun x => Y x + ((1 : ℚ) : ℝ) * Q x)
      (fun x => Y x + ((2 : ℚ) : ℝ) * Q x) W
    have h5 := μ.Hc_chain Q Y W
    rw [hswapY] at h5
    have : HQ - u ≤ 2 * e := by linarith
    nlinarith
  · push_neg at hcase
    have hau : a ≤ u := by linarith
    have hT0 := table_rule hG hK0 hL1 μ W Q Y he
    rw [hx] at hT0
    refine le_of_forall_pos_le_add fun η hη => ?_
    set ε := η / (2 * L + 1) with hε
    have hε0 : 0 < ε := by positivity
    have hεη : (2 * L + 1) * ε = η := by rw [hε]; field_simp
    by_cases hsmall : a ≤ 2 * ε
    · have : L * a ≤ L * (2 * ε) := mul_le_mul_of_nonneg_left hsmall (by linarith)
      nlinarith
    push_neg at hsmall
    obtain ⟨p0, hp0, ψ, -, hinj, hlin⟩ := exists_hash (μ.s.image Q ∪ μ.s.image Y) R
    haveI : Fact p0.Prime := ⟨hp0⟩
    have hS : ∀ x ∈ μ.s, Q x ∈ μ.s.image Q ∪ μ.s.image Y ∧ Y x ∈ μ.s.image Q ∪ μ.s.image Y :=
      fun x hx => ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem Q hx),
        Finset.mem_union_right _ (Finset.mem_image_of_mem Y hx)⟩
    set c0 := Real.log p0 with hc0
    have hc0p : 0 < c0 := Real.log_pos (by exact_mod_cast hp0.one_lt)
    set Vq := densVar μ W Q Y
    set Vy := densVar μ W Y Q
    have hVq := densVar_nonneg μ W Q Y
    have hVy := densVar_nonneg μ W Y Q
    set M := (L * c0 + (K + 1 + 2 * L) * ((Vq + Vy) * a / ε ^ 2 + 2)) / ε with hM
    obtain ⟨l, hlM⟩ := exists_nat_gt M
    have hM0 : 0 ≤ M := by
      have : 0 ≤ a := by linarith
      positivity
    have hl : 0 < l := by exact_mod_cast hM0.trans_lt hlM
    have hlr : (0 : ℝ) < l := by exact_mod_cast hl
    set r := ⌊l * (a - 2 * ε) / c0⌋₊ with hr
    have hr1 : (r : ℝ) ≤ l * (a - 2 * ε) / c0 := Nat.floor_le (by
      have : 0 ≤ a - 2 * ε := by linarith
      positivity)
    have hr2 : l * (a - 2 * ε) / c0 < r + 1 := Nat.lt_floor_add_one _
    have hρ1 : (r : ℝ) * c0 ≤ l * (a - 2 * ε) := by rwa [le_div_iff₀ hc0p] at hr1
    have hρ2 : l * (a - 2 * ε) < (r + 1) * c0 := by rwa [div_lt_iff₀ hc0p] at hr2
    have key := lift_fixed hG hK0 hL1 μ W Q Y he _ hS ψ hinj hlin l hl hε0 r hρ1 hau
    rw [hx] at key
    set ρ := (r : ℝ) * c0 with hρ
    have hρ0 : 0 ≤ ρ := by positivity
    have hρa : ρ / l ≤ a := by
      rw [div_le_iff₀ hlr]; nlinarith
    have b1 : (1 - (1 - Vq / (l * ε ^ 2))) * ρ ≤ Vq * a / ε ^ 2 :=
      calc (1 - (1 - Vq / (l * ε ^ 2))) * ρ = Vq * (ρ / l) / ε ^ 2 := by
            rw [sub_sub_cancel]; ring
        _ ≤ Vq * a / ε ^ 2 := by gcongr
    have b2 : (1 - (1 - Vy / (l * ε ^ 2))) * ρ ≤ Vy * a / ε ^ 2 :=
      calc (1 - (1 - Vy / (l * ε ^ 2))) * ρ = Vy * (ρ / l) / ε ^ 2 := by
            rw [sub_sub_cancel]; ring
        _ ≤ Vy * a / ε ^ 2 := by gcongr
    have b3 : Real.exp (-(l * ε)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have b4 : (K + 1 + 2 * L) * ((1 - (1 - Vq / (l * ε ^ 2))) * ρ +
        (1 - (1 - Vy / (l * ε ^ 2))) * ρ + 2 * Real.exp (-(l * ε))) ≤
        (K + 1 + 2 * L) * ((Vq + Vy) * a / ε ^ 2 + 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have : (Vq + Vy) * a / ε ^ 2 = Vq * a / ε ^ 2 + Vy * a / ε ^ 2 := by ring
      linarith
    have b5 : L * (l * a - ρ) ≤ L * (2 * ε * l + c0) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have b6 : L * c0 + (K + 1 + 2 * L) * ((Vq + Vy) * a / ε ^ 2 + 2) < l * ε := by
      have := (div_lt_iff₀ hε0).1 (hM ▸ hlM)
      linarith
    have fin : (l : ℝ) * (K * (HQ - a)) ≤ l * (y - HQ + L * e + η) := by
      rw [← hεη]; nlinarith
    exact le_of_mul_le_mul_left fin hlr

end AK
