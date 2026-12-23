import FreimanPigarevReverse.Stages

/-!
# Tools for gluing a law to another one along a linear key

`extM μ ν (lin Kmat) (lin Kmat') hfg out S` keeps the old point of `μ` and writes the
coordinates `S` from a point of `ν` with the same key. The two laws differ here, so these are
the general versions of `sameLaw_copy` and `extM_ci_lin`, plus the transport of named sets
through a linear image of the sample space.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false

namespace FP

open FinDist

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {K : ℕ}

/-- The key together with new coordinates has the law of the corresponding tuple under `ν`. -/
theorem sameLaw_ext {K' q p : ℕ} (μ : FinDist (Fin K → G)) (ν : FinDist (Fin K' → G))
    (Kmat : Fin q → Fin K → ℤ) (Kmat' : Fin q → Fin K' → ℤ)
    (hfg : ∀ c, μ.mass (lin Kmat) c = ν.mass (lin Kmat') c)
    (out : (Fin K' → G) → Fin K → G) (S : Finset (Fin K)) (hK : ∀ r, ∀ i ∈ S, Kmat r i = 0)
    (Z : Fin p → Fin K → ℤ) (Z' : Fin p → Fin K' → ℤ) (hZS : ∀ r, ∀ i ∉ S, Z r i = 0)
    (hZ : ∀ r y, evalv (Z r) (ovr S 0 (out y)) = evalv (Z' r) y)
    (M : Fin (q + p) → Fin K → ℤ) (M' : Fin (q + p) → Fin K' → ℤ)
    (hM : M = Fin.append Kmat Z) (hM' : M' = Fin.append Kmat' Z') :
    SameLaw (extM μ ν (lin Kmat) (lin Kmat') hfg out S) (lin M) ν (lin M') := by
  have h := extM_sameLaw_new (μ := μ) (ν := ν) (f := lin Kmat) (g := lin Kmat')
    (hfg := hfg) (out := out) (S := S) (lin_ovr_out Kmat S hK) (lin Z)
    (fun ω v => funext fun r => evalv_ovr_in (Z r) S ω v (hZS r))
    (fun pr => Fin.append pr.1 pr.2)
  subst hM hM'
  have e1 : (lin (Fin.append Kmat Z) : (Fin K → G) → Fin (q + p) → G) =
      fun ω => Fin.append (lin Kmat ω) (lin Z ω) := by
    funext ω i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [lin, Fin.append_left]
    · simp only [lin, Fin.append_right]
  have e2 : (lin (Fin.append Kmat' Z') : (Fin K' → G) → Fin (q + p) → G) =
      fun y => Fin.append (lin Kmat' y) (lin Z (ovr S 0 (out y))) := by
    funext y i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [lin, Fin.append_left]
    · simp only [lin, Fin.append_right]
      exact (hZ j y).symm
  rw [e1, e2]
  exact h

variable {N : ℕ} {vec : Fin N → Fin K → ℤ}

/-- The conditional independence row of a gluing along a linear key listed by the named
forms `σ`: `P` does not read the new coordinates and `Z` reads only them. -/
theorem extM_ci_lin2 {K' q : ℕ} (μ : FinDist (Fin K → G)) (ν : FinDist (Fin K' → G))
    (Kmat : Fin q → Fin K → ℤ) (Kmat' : Fin q → Fin K' → ℤ)
    (hfg : ∀ c, μ.mass (lin Kmat) c = ν.mass (lin Kmat') c)
    (out : (Fin K' → G) → Fin K → G) (S : Finset (Fin K)) (hK : ∀ r, ∀ i ∈ S, Kmat r i = 0)
    (P Z C PC ZC PZC : Finset (Fin N)) (σ : Fin q → Fin N) (hC : C = Finset.univ.image σ)
    (hσ : ∀ r, vec (σ r) = Kmat r)
    (hP : ∀ n ∈ P, ∀ i ∈ S, vec n i = 0) (hZ : ∀ n ∈ Z, ∀ i ∉ S, vec n i = 0)
    (h1 : P ∪ C = PC) (h2 : Z ∪ C = ZC) (h3 : P ∪ Z ∪ C = PZC) :
    Hs vec (extM μ ν (lin Kmat) (lin Kmat') hfg out S) PC
      + Hs vec (extM μ ν (lin Kmat) (lin Kmat') hfg out S) ZC
      - Hs vec (extM μ ν (lin Kmat) (lin Kmat') hfg out S) C
      - Hs vec (extM μ ν (lin Kmat) (lin Kmat') hfg out S) PZC = 0 := by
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

/-- Named sets of a linear image of the sample space are named sets of the old space. -/
theorem Hs_map_lin {K' N' : ℕ} {vec' : Fin N' → Fin K' → ℤ} (μ : FinDist (Fin K' → G))
    (Φ : Fin K → Fin K' → ℤ) {q : ℕ} (σ : Fin q → Fin N) (σ' : Fin q → Fin N')
    (S : Finset (Fin N)) (S' : Finset (Fin N')) (hS : S = Finset.univ.image σ)
    (hS' : S' = Finset.univ.image σ') (hσ : ∀ r, vec' (σ' r) = ∑ i, vec (σ r) i • Φ i) :
    Hs vec (μ.map (lin Φ)) S = Hs vec' μ S' := by
  rw [Hs_eq_H_lin σ S hS, Hs_eq_H_lin σ' S' hS', map_H]
  congr 1
  funext ω r
  show evalv (vec (σ r)) (lin Φ ω) = evalv (vec' (σ' r)) ω
  rw [evalv_lin, hσ]

end FP
