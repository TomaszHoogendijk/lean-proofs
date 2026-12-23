import KatzTaoFourSlopes.Names

/-!
# Tuples of linear forms and their laws

`lin M ω` is the tuple of the linear forms given by the rows of the integer matrix `M`.
An equality of laws between two such tuples transfers to every integer image of them
(`sameLaw_mmul`), and the entropy of a named set is the entropy of any tuple listing it
(`Hs_eq_H_lin`). Together these turn each law used by the certificate into a short
computation that `decide` checks.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false

namespace KT

open FinDist

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma evalv_sum {p : ℕ} (f : Fin p → Fin 10 → ℤ) (ω : Fin 10 → G) :
    evalv (∑ j, f j) ω = ∑ j, evalv (f j) ω := by
  unfold evalv
  simp only [Finset.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

lemma evalv_unit (c : Fin 10 → ℤ) (k : Fin 10) (hc : ∀ i, c i = if i = k then 1 else 0)
    (ω : Fin 10 → G) : evalv c ω = ω k := by
  unfold evalv
  simp only [hc, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The tuple of linear forms given by the rows of `M`. -/
def lin {p : ℕ} (M : Fin p → Fin 10 → ℤ) (ω : Fin 10 → G) : Fin p → G :=
  fun i => evalv (M i) ω

/-- An integer matrix acting on a tuple. -/
def lapp {p q : ℕ} (T : Fin q → Fin p → ℤ) (x : Fin p → G) : Fin q → G :=
  fun i => ∑ j, T i j • x j

/-- Product of an integer matrix with the rows of `M`. -/
def mmul {p q : ℕ} (T : Fin q → Fin p → ℤ) (M : Fin p → Fin 10 → ℤ) : Fin q → Fin 10 → ℤ :=
  fun i => ∑ j, T i j • M j

lemma lin_mmul {p q : ℕ} (T : Fin q → Fin p → ℤ) (M : Fin p → Fin 10 → ℤ) :
    (lin (mmul T M) : (Fin 10 → G) → Fin q → G) = fun ω => lapp T (lin M ω) := by
  funext ω i
  simp only [lin, mmul, lapp, evalv_sum, evalv_zsmul]

lemma lin_update {p : ℕ} (M : Fin p → Fin 10 → ℤ) (k : Fin 10) (hM : ∀ i, M i k = 0)
    (ω : Fin 10 → G) (v : G) : lin M (update ω k v) = lin M ω :=
  funext fun i => evalv_update _ _ _ _ (hM i)

variable {α : Type*} {μ : FinDist (Fin 10 → G)} {ν : FinDist α}

/-- An equality of laws passes to integer images. -/
theorem sameLaw_mmul {p q : ℕ} {M : Fin p → Fin 10 → ℤ} {X : α → Fin p → G}
    (h : SameLaw μ (lin M) ν X) (T : Fin q → Fin p → ℤ) {P : Fin q → Fin 10 → ℤ}
    (hP : P = mmul T M) : SameLaw μ (lin P) ν (fun y => lapp T (X y)) := by
  subst hP
  rw [lin_mmul]
  exact h.comp (lapp T)

/-- An equality of laws between two tuples of forms passes to integer images. -/
theorem sameLaw_lin {μ' : FinDist (Fin 10 → G)} {p q : ℕ} {M M' : Fin p → Fin 10 → ℤ}
    (h : SameLaw μ (lin M) μ' (lin M')) (T : Fin q → Fin p → ℤ) {P P' : Fin q → Fin 10 → ℤ}
    (hP : P = mmul T M) (hP' : P' = mmul T M') : SameLaw μ (lin P) μ' (lin P') := by
  subst hP'
  rw [lin_mmul]
  exact sameLaw_mmul h T hP

/-- The entropy of a named set is the entropy of any tuple that lists it. -/
theorem Hs_eq_H_lin {q : ℕ} (σ : Fin q → Fin NN) (S : Finset (Fin NN))
    (hS : S = Finset.univ.image σ) :
    Hs vec μ S = μ.H (lin (fun i => vec (σ i))) := by
  classical
  unfold Hs
  have hmem : ∀ n, n ∈ S ↔ ∃ i, σ i = n := by
    intro n
    rw [hS]
    simp
  apply μ.H_eq_of_det (fun t i => t (σ i))
    (fun x n => if h : ∃ i, σ i = n then x h.choose else 0)
  · intro ω _
    funext i
    simp only [lin, tup, val]
    rw [if_pos ((hmem _).2 ⟨i, rfl⟩)]
  · intro ω _
    funext n
    by_cases hn : n ∈ S
    · have he := (hmem n).1 hn
      simp only [tup, val, lin, hn, if_true, dif_pos he]
      rw [he.choose_spec]
    · have he : ¬ ∃ i, σ i = n := fun h => hn ((hmem n).2 h)
      simp only [tup, hn, if_false, dif_neg he]

/-- Named sets listed by tuples with the same law have the same entropy. -/
theorem Hs_eq_of_sameLaw {μ' : FinDist (Fin 10 → G)} {q : ℕ} (σ σ' : Fin q → Fin NN)
    (S S' : Finset (Fin NN))
    (h : SameLaw μ (lin (fun i => vec (σ i))) μ' (lin (fun i => vec (σ' i))))
    (hS : S = Finset.univ.image σ) (hS' : S' = Finset.univ.image σ') :
    Hs vec μ S = Hs vec μ' S' := by
  rw [Hs_eq_H_lin σ S hS, Hs_eq_H_lin σ' S' hS']
  exact h.H_eq

end KT
