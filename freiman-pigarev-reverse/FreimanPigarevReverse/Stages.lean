import FreimanPigarevReverse.Forms

/-!
# Self-extensions along a linear key

Helpers for the constructions of the proof. Each construction adds coordinates by
`extM μ μ (lin Kmat) (lin Kmat) _ out S`: a conditionally independent copy of some old
coordinates, glued along the linear key `lin Kmat`.

* `sameLaw_copy`: the copy law (a new form and the key have the law of an old form and the key).
* `extM_ci_lin`: the conditional independence row, for named sets.
* `Hs_inv_lin`: an invariance of the law under a linear map moves named sets along the map.
* `Hs_old`: named sets that do not read the new coordinates keep their entropy.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false

namespace FP

open FinDist

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {K : ℕ}

lemma lin_cons {q : ℕ} (z : Fin K → ℤ) (M : Fin q → Fin K → ℤ) (ω : Fin K → G) :
    lin (Matrix.vecCons z M) ω = Matrix.vecCons (evalv z ω) (lin M ω) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [lin]
  · simp [lin]

lemma lin_ovr_out {q : ℕ} (M : Fin q → Fin K → ℤ) (S : Finset (Fin K))
    (hM : ∀ r, ∀ i ∈ S, M r i = 0) (ω v : Fin K → G) : lin M (ovr S ω v) = lin M ω := by
  funext r
  exact evalv_ovr_out (M r) S ω v (hM r)

/-- The copy law of a self-extension along a linear key: a form `z` of the new coordinates,
together with the key, has the law of the form `z'` of the old point together with the key. -/
theorem sameLaw_copy {q : ℕ} (μ : FinDist (Fin K → G)) (Kmat : Fin q → Fin K → ℤ)
    (out : (Fin K → G) → Fin K → G) (S : Finset (Fin K))
    (hK : ∀ r, ∀ i ∈ S, Kmat r i = 0) (z z' : Fin K → ℤ) (hzS : ∀ i ∉ S, z i = 0)
    (hz : ∀ y, evalv z (ovr S 0 (out y)) = evalv z' y) :
    SameLaw (extM μ μ (lin Kmat) (lin Kmat) (fun _ => rfl) out S) (lin (Matrix.vecCons z Kmat))
      μ (lin (Matrix.vecCons z' Kmat)) := by
  have h := extM_sameLaw_new (μ := μ) (ν := μ) (f := lin Kmat) (g := lin Kmat)
    (hfg := fun _ => rfl) (out := out) (S := S) (lin_ovr_out Kmat S hK) (fun ω => evalv z ω)
    (fun ω v => evalv_ovr_in z S ω v hzS) (fun p => Matrix.vecCons p.2 p.1)
  have e1 : (lin (Matrix.vecCons z Kmat) : (Fin K → G) → Fin (q + 1) → G) =
      fun ω => Matrix.vecCons (evalv z ω) (lin Kmat ω) := funext (lin_cons z Kmat)
  have e2 : (lin (Matrix.vecCons z' Kmat) : (Fin K → G) → Fin (q + 1) → G) =
      fun y => Matrix.vecCons (evalv z (ovr S 0 (out y))) (lin Kmat y) := by
    funext y
    rw [lin_cons, hz]
  rw [e1, e2]
  exact h

variable {N : ℕ} {vec : Fin N → Fin K → ℤ}

/-- The conditional independence row of a self-extension along a linear key listed by the
named forms `σ`: `P` does not read the new coordinates and `Z` reads only them. -/
theorem extM_ci_lin {q : ℕ} (μ : FinDist (Fin K → G)) (Kmat : Fin q → Fin K → ℤ)
    (out : (Fin K → G) → Fin K → G) (S : Finset (Fin K)) (hK : ∀ r, ∀ i ∈ S, Kmat r i = 0)
    (P Z C PC ZC PZC : Finset (Fin N)) (σ : Fin q → Fin N) (hC : C = Finset.univ.image σ)
    (hσ : ∀ r, vec (σ r) = Kmat r)
    (hP : ∀ n ∈ P, ∀ i ∈ S, vec n i = 0) (hZ : ∀ n ∈ Z, ∀ i ∉ S, vec n i = 0)
    (h1 : P ∪ C = PC) (h2 : Z ∪ C = ZC) (h3 : P ∪ Z ∪ C = PZC) :
    Hs vec (extM μ μ (lin Kmat) (lin Kmat) (fun _ => rfl) out S) PC
      + Hs vec (extM μ μ (lin Kmat) (lin Kmat) (fun _ => rfl) out S) ZC
      - Hs vec (extM μ μ (lin Kmat) (lin Kmat) (fun _ => rfl) out S) C
      - Hs vec (extM μ μ (lin Kmat) (lin Kmat) (fun _ => rfl) out S) PZC = 0 := by
  classical
  subst h1 h2 h3
  have hmem : ∀ n, n ∈ C ↔ ∃ r, σ r = n := by
    intro n
    rw [hC]
    simp
  apply extM_ci_Hs P C Z hP hZ (fun t r => t (σ r))
    (fun k n => if h : ∃ r, σ r = n then k h.choose else 0)
  · intro ω _
    funext r
    simp only [lin, tup, val]
    rw [if_pos ((hmem _).2 ⟨r, rfl⟩), hσ]
  · intro ω _
    funext n
    by_cases hn : n ∈ C
    · have he := (hmem n).1 hn
      have hv : vec n = Kmat he.choose := by
        have := hσ he.choose
        rwa [he.choose_spec] at this
      simp only [tup, val, lin, hn, if_true, dif_pos he]
      rw [hv]
    · have he : ¬ ∃ r, σ r = n := fun h => hn ((hmem n).2 h)
      simp only [tup, hn, if_false, dif_neg he]
  · exact lin_ovr_out Kmat S hK

/-- Named sets that do not read the overwritten coordinates keep their entropy. -/
theorem Hs_old {β γ : Type*} [DecidableEq γ] {μ : FinDist (Fin K → G)} {ν : FinDist β}
    {f : (Fin K → G) → γ} {g : β → γ} {hfg : ∀ c, μ.mass f c = ν.mass g c}
    {out : β → Fin K → G} {T : Finset (Fin K)} (S : Finset (Fin N))
    (hS : ∀ n ∈ S, ∀ i ∈ T, vec n i = 0) :
    Hs vec (extM μ ν f g hfg out T) S = Hs vec μ S :=
  Hs_extM_old hS

/-- Invariance under a linear map of the sample space moves named sets along the map. -/
theorem Hs_inv_lin {μ : FinDist (Fin K → G)} (Θ : Fin K → Fin K → ℤ) (h : Inv μ (lin Θ))
    {q : ℕ} (σ σ' : Fin q → Fin N) (S S' : Finset (Fin N)) (hS : S = Finset.univ.image σ)
    (hS' : S' = Finset.univ.image σ') (hσ : ∀ r, vec (σ' r) = ∑ i, vec (σ r) i • Θ i) :
    Hs vec μ S = Hs vec μ S' := by
  rw [Hs_eq_H_lin σ S hS, Hs_eq_H_lin σ' S' hS']
  have e : (lin (fun r => vec (σ' r)) : (Fin K → G) → Fin q → G) =
      fun ω => lin (fun r => vec (σ r)) (lin Θ ω) := by
    funext ω r
    simp only [lin]
    rw [evalv_lin, hσ]
  rw [e]
  exact (h.sameLaw (lin (fun r => vec (σ r)))).H_eq

end FP
