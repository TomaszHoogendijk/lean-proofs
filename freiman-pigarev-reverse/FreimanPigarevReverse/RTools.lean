import FreimanPigarevReverse.Coords

/-!
# Tools for the reverse direction

* `DecodesS`, `detV_decodeS`: graphs in which the sum of an edge determines the edge.
* `evalv6`: a linear form on `G^6` written out.
* `extM_self_perm'`: a self-extension keeps an invariance of the old law; the compatibility
  of the two maps is only needed on the support of the gluing.
* `extM_sameLaw_snd'`, `Hs_extM_new'`: functions of the glued point that only read the new law.
* `Hs_le_logD`: the difference of two forms with values in `A` has entropy at most
  `log |A - A|`.
-/

open Finset Function
open scoped Pointwise

noncomputable section

set_option linter.unusedSectionVars false

namespace FP

open FinDist

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {K : ℕ}

lemma evalv6 (c : Fin 6 → ℤ) (ω : Fin 6 → G) :
    evalv c ω = c 0 • ω 0 + c 1 • ω 1 + c 2 • ω 2 + c 3 • ω 3 + c 4 • ω 4 + c 5 • ω 5 := by
  simp [evalv, Fin.sum_univ_six]

/-! ### Graphs with distinct sums -/

/-- In `E`, the sum of an edge determines the edge. -/
def DecodesS (E : Finset (G × G)) : Prop :=
  ∀ e ∈ E, ∀ e' ∈ E, e.1 + e.2 = e'.1 + e'.2 → e = e'

section named

variable {N : ℕ} {vec : Fin N → Fin K → ℤ} {μ : FinDist (Fin K → G)} {a : Finset (Fin N)}

lemma detV_decodeS {E : Finset (G × G)} {p q : Fin N} (hE : DecodesS E)
    (he : EdgeIn vec E μ p q) (h : DetV vec μ a (vec p + vec q)) :
    DetV vec μ a (vec p) ∧ DetV vec μ a (vec q) := by
  classical
  obtain ⟨F, hF⟩ := h
  let dec : G → G × G := fun d => if hd : ∃ e ∈ E, e.1 + e.2 = d then hd.choose else 0
  have key : ∀ ω ∈ μ.s, dec (F (tup vec a ω)) = (val vec p ω, val vec q ω) := by
    intro ω hω
    have hmem := he ω hω
    have hsum : val vec p ω + val vec q ω = F (tup vec a ω) := by
      rw [← hF ω hω, evalv_add]
      rfl
    have hd : ∃ e ∈ E, e.1 + e.2 = F (tup vec a ω) := ⟨_, hmem, hsum⟩
    simp only [dec, dif_pos hd]
    exact hE _ hd.choose_spec.1 _ hmem (by rw [hd.choose_spec.2]; exact hsum.symm)
  refine ⟨⟨fun t => (dec (F t)).1, fun ω hω => ?_⟩, ⟨fun t => (dec (F t)).2, fun ω hω => ?_⟩⟩
  · show evalv (vec p) ω = (dec (F (tup vec a ω))).1
    rw [key ω hω]
    rfl
  · show evalv (vec q) ω = (dec (F (tup vec a ω))).2
    rw [key ω hω]
    rfl

/-- The form `n` takes values in `A` on the support. -/
def InA (vec : Fin N → Fin K → ℤ) (μ : FinDist (Fin K → G)) (A : Finset G) (n : Fin N) : Prop :=
  ∀ ω ∈ μ.s, val vec n ω ∈ A

lemma Hs_le_logA {A : Finset G} {n : Fin N} (h : InA vec μ A n) :
    Hs vec μ {n} ≤ Real.log A.card :=
  Hs_le_log μ n A h

/-- The difference of two forms with values in `A` has entropy at most `log |A - A|`. -/
lemma Hs_le_logD {A : Finset G} {n a b : Fin N} (ha : InA vec μ A a) (hb : InA vec μ A b)
    (h : vec n = vec a - vec b) : Hs vec μ {n} ≤ Real.log (A - A).card := by
  apply Hs_le_log μ n (A - A)
  intro ω hω
  have e : val vec n ω = val vec a ω - val vec b ω := by
    simp only [val]
    rw [h, evalv_sub]
  rw [e]
  exact Finset.sub_mem_sub (ha ω hω) (hb ω hω)

end named

/-! ### Gluing -/

section ext

variable {β γ δ : Type*} [DecidableEq γ] [DecidableEq δ]

/-- A self-extension along an equivariant key keeps an invariance of the old law. The two maps
need only agree on pairs of points of the support with the same key. -/
lemma extM_self_perm' {μ : FinDist (Fin K → G)} {f : (Fin K → G) → γ}
    {out : (Fin K → G) → Fin K → G} {S : Finset (Fin K)}
    {τ : (Fin K → G) → (Fin K → G)} (h : Inv μ τ) (Φ : γ → γ)
    (hΦ : Injective Φ) (hf : ∀ x, f (τ x) = Φ (f x)) (θ : (Fin K → G) → (Fin K → G))
    (hθ : ∀ x ∈ μ.s, ∀ x' ∈ μ.s, f x = f x' →
      ovr S (τ x) (out (τ x')) = θ (ovr S x (out x'))) :
    Inv (extM μ μ f f (fun _ => rfl) out S) θ := by
  apply inv_map (inv_glue_self h f Φ hΦ hf)
  intro z hz
  exact hθ z.1 (glue_mem hz).1 z.2 (glue_mem hz).2 (glue_key hz)

/-- A function of the glued point that agrees with a function of the new point on the support
has the law of that function under the new law. -/
lemma extM_sameLaw_snd' {μ : FinDist (Fin K → G)} {ν : FinDist β} {f : (Fin K → G) → γ}
    {g : β → γ} {hfg : ∀ c, μ.mass f c = ν.mass g c} {out : β → Fin K → G}
    {S : Finset (Fin K)} (X : (Fin K → G) → δ) (X' : β → δ)
    (h : ∀ x ∈ μ.s, ∀ y ∈ ν.s, f x = g y → X (ovr S x (out y)) = X' y) :
    SameLaw (extM μ ν f g hfg out S) X ν X' := by
  intro d
  rw [extM_mass, (glue μ ν f g hfg).mass_congr (X' := fun z => X' z.2)
    (fun z hz => h z.1 (glue_mem hz).1 z.2 (glue_mem hz).2 (glue_key hz))]
  exact glue_mass_snd X' d

/-- A function of the glued point that agrees with a function of the old point on the support
has the law of that function under the old law. -/
lemma extM_sameLaw_fst' {μ : FinDist (Fin K → G)} {ν : FinDist β} {f : (Fin K → G) → γ}
    {g : β → γ} {hfg : ∀ c, μ.mass f c = ν.mass g c} {out : β → Fin K → G}
    {S : Finset (Fin K)} (X : (Fin K → G) → δ) (X' : (Fin K → G) → δ)
    (h : ∀ x ∈ μ.s, ∀ y ∈ ν.s, f x = g y → X (ovr S x (out y)) = X' x) :
    SameLaw (extM μ ν f g hfg out S) X μ X' := by
  intro d
  rw [extM_mass, (glue μ ν f g hfg).mass_congr (X' := fun z => X' z.1)
    (fun z hz => h z.1 (glue_mem hz).1 z.2 (glue_mem hz).2 (glue_key hz))]
  exact glue_mass_fst X' d

variable {N : ℕ} {vec : Fin N → Fin K → ℤ}

/-- Named sets that, on the support, only read the new law keep their entropy. -/
theorem Hs_extM_new' {μ : FinDist (Fin K → G)} {ν : FinDist (Fin K → G)} {f : (Fin K → G) → γ}
    {g : (Fin K → G) → γ} {hfg : ∀ c, μ.mass f c = ν.mass g c} {out : (Fin K → G) → Fin K → G}
    {S : Finset (Fin K)} (T : Finset (Fin N))
    (h : ∀ x ∈ μ.s, ∀ y ∈ ν.s, f x = g y → tup vec T (ovr S x (out y)) = tup vec T y) :
    Hs vec (extM μ ν f g hfg out S) T = Hs vec ν T :=
  (extM_sameLaw_snd' (tup vec T) (tup vec T) h).H_eq

end ext

end FP
