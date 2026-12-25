import ArithmeticKakeya.SamplesC

/-!
# Conditionally independent copies (for Part II §2)

`n` copies of `Y`, conditionally independent given `(W, Q)`, and the entropy of any subfamily.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace KT.FinDist

section mask
variable {β ω : Type*} [DecidableEq ω] (ν : FinDist β)

/-- The coordinates in `S`, the others replaced by `0`. -/
def mask {n : ℕ} (S : Finset (Fin n)) (X : β → Fin n → ℝ) : β → Fin n → ℝ :=
  fun z i => if i ∈ S then X z i else 0

lemma Hc_mask_le {n : ℕ} (X : β → Fin n → ℝ) (C : β → ω) (S : Finset (Fin n)) :
    ν.Hc (mask S X) C ≤ ∑ i ∈ S, ν.Hc (fun z => X z i) C := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [ν.Hc_of_det (mask ∅ X) C (fun _ => fun _ => 0) (fun z _ => by funext i; simp [mask])]
    simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    have e : ν.Hc (mask (insert a S) X) C = ν.Hc (fun z => (X z a, mask S X z)) C :=
      ν.Hc_congr_of_det C (fun p => fun i => if i = a then p.1.1 else p.1.2 i)
        (fun p => (p.1 a, fun i => if i ∈ S then p.1 i else 0))
        (fun z _ => by
          funext i; simp only [mask, Finset.mem_insert]
          by_cases h : i = a
          · subst h; simp
          · simp [h])
        (fun z _ => by
          simp only [mask, Finset.mem_insert, true_or, if_true, Prod.mk.injEq, true_and]
          funext i
          by_cases h : i ∈ S
          · simp [mask, h]
          · simp [mask, h])
    rw [e]
    exact (ν.Hc_pair_le _ _ C).trans (by linarith)

lemma Hc_split_mask {n : ℕ} (X : β → Fin n → ℝ) (C : β → ω) (S : Finset (Fin n)) :
    ν.Hc X C ≤ ν.Hc (mask S X) C + ν.Hc (mask Sᶜ X) C := by
  classical
  have e : ν.Hc X C = ν.Hc (fun z => (mask S X z, mask Sᶜ X z)) C :=
    ν.Hc_congr_of_det C (fun p => fun i => p.1.1 i + p.1.2 i)
      (fun p => (fun i => if i ∈ S then p.1 i else 0, fun i => if i ∈ Sᶜ then p.1 i else 0))
      (fun z _ => by
        funext i; simp only [mask, Finset.mem_compl]
        by_cases h : i ∈ S <;> simp [h])
      (fun z _ => rfl)
  rw [e]; exact ν.Hc_pair_le _ _ C

/-- If the copies are independent (subadditivity is an equality), every subfamily is too. -/
lemma Hc_mask_eq {n : ℕ} (X : β → Fin n → ℝ) (C : β → ω) (c : ℝ)
    (hi : ∀ i, ν.Hc (fun z => X z i) C = c) (hall : ν.Hc X C = n * c) (S : Finset (Fin n)) :
    ν.Hc (mask S X) C = S.card * c := by
  have h1 := Hc_mask_le ν X C S
  have h2 := Hc_mask_le ν X C Sᶜ
  have h3 := Hc_split_mask ν X C S
  simp only [hi, Finset.sum_const, nsmul_eq_mul] at h1 h2
  have hc : (S.card : ℝ) + (Sᶜ.card : ℝ) = n := by
    rw [Finset.card_compl, Fintype.card_fin]
    have := Finset.card_le_univ S; rw [Fintype.card_fin] at this
    push_cast [this]; ring
  have : (n : ℝ) * c = S.card * c + Sᶜ.card * c := by rw [← add_mul, hc]
  linarith

end mask
end KT.FinDist

namespace AK
open KT KT.FinDist

section copies
variable {α : Type} {ω : Type} [DecidableEq ω] (μ : FinDist α) (Q Y : α → ℝ) (W : α → ω)

/-- `m + 1` copies of `Y`, conditionally independent given `(W, Q)`. -/
def Copies (m : ℕ) : Prop :=
  ∃ (β : Type) (ν : FinDist β) (K : β → ℝ) (Wt : β → Fin (m+1) → ℝ) (Wn : β → ω),
    (∀ i, SameLaw ν (fun b => (Wt b i, Wn b, K b)) μ (fun a => (Y a, W a, Q a))) ∧
    ν.Hc Wt (fun b => (Wn b, K b)) = (m+1) * c0C μ Q Y W

lemma copies_exist : ∀ m, Copies μ Q Y W m
  | 0 => by
    obtain ⟨β, ν, K, Wt, Wn, hm, hinv, -⟩ := stageC_zero μ Q Y W 0
    exact ⟨β, ν, K, Wt, Wn, hm, hinv⟩
  | m + 1 => by
    obtain ⟨β, ν, K, Wt, Wn, hm, hinv⟩ := copies_exist m
    refine ⟨β × α, glC μ Q Y W ν K Wt Wn hm, fun z => K z.1, WnC Y Wt, fun z => Wn z.1,
      stageC_marg μ Q Y W ν K Wt Wn hm, ?_⟩
    rw [stageC_inv μ Q Y W ν K Wt Wn hm, hinv]; push_cast; ring

end copies

end AK
