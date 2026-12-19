import BatchCodesEvenQ.Valuation
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Perm.Subgroup

/-!
# Nonvanishing of a permanent

Each request gets a separate label, even when two vectors coincide. In the
permanent of a matrix with entries 1+q*aᵢⱼ, the contribution from choosing 1
in every row is m!. Choosing the q-term in j rows gives a multiple of
q^j (m-j)!, since the unselected rows may be permuted freely.
-/

namespace BatchCodesEvenQ
open Equiv Finset Nat

/-- An integer-valued function constant on left cosets sums to a multiple
of the order of the subgroup. -/
private theorem dvd_sum_cosets {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] (f : G → ℤ)
    (hf : ∀ g h, h ∈ H → f (g * h) = f g) :
    (Fintype.card H : ℤ) ∣ ∑ g, f g := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H)
  let t : (G ⧸ H) × H → G := fun z => z.1.out * z.2.val
  have ht : Function.Bijective t := by
    refine (Fintype.bijective_iff_surjective_and_card t).2
      ⟨?_, Fintype.card_congr Subgroup.groupEquivQuotientProdSubgroup.symm⟩
    intro g
    have hg : (Quotient.out (g : G ⧸ H))⁻¹ * g ∈ H :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' (g : G ⧸ H))
    exact ⟨((g : G ⧸ H), ⟨_, hg⟩), mul_inv_cancel_left _ _⟩
  rw [← (Equiv.ofBijective t ht).sum_comp f, Fintype.sum_prod_type]
  apply Finset.dvd_sum
  intro x _
  change (Fintype.card H : ℤ) ∣ ∑ h : H, f (x.out * h.val)
  simp_rw [fun h : H => hf x.out h h.property]
  rw [sum_const, Finset.card_univ, nsmul_eq_mul]
  exact dvd_mul_right _ _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem unused_factorial_dvd (A : ι → ι → ℤ) (s : Finset ι) :
    ((Fintype.card ι - s.card).factorial : ℤ) ∣
      ∑ σ : Perm ι, ∏ i ∈ s, A i (σ i) := by
  classical
  let j : Perm (↥(sᶜ : Finset ι)) →* Perm ι := Perm.ofSubtype
  let _ := Fintype.ofFinite j.range
  have hc : Fintype.card j.range = (Fintype.card ι - s.card).factorial := by
    rw [← Fintype.card_congr (MonoidHom.ofInjective
        (show Function.Injective j from Perm.ofSubtype_injective)).toEquiv,
      Fintype.card_perm, Fintype.card_coe, card_compl]
  rw [← hc]
  apply dvd_sum_cosets j.range
  rintro σ _ ⟨τ, rfl⟩
  refine prod_congr rfl fun i hi => ?_
  have hfix : j τ i = i := Perm.ofSubtype_apply_of_not_mem τ (by simpa using hi)
  rw [Perm.mul_apply, hfix]

variable {p e m : ℕ} [hp : Fact p.Prime]

/-- Every nonconstant contribution is divisible by one more power of p
than the constant contribution. -/
theorem FactorialBound.correction (h : FactorialBound p e m) {j : ℕ}
    (hj : 0 < j) (hjm : j ≤ m) :
    p ^ (padicValNat p m.factorial + 1) ∣ (p ^ e) ^ j * (m-j).factorial := by
  have hp0 := hp.out.pos
  have hval := h (m-j) (by omega)
  rw [← pow_mul, padicValNat_dvd_iff_le (by positivity),
    padicValNat.mul (by positivity) (factorial_ne_zero _), padicValNat.prime_pow]
  have hmul : e * (m-j) + e * j = e * m := by rw [← Nat.mul_add, Nat.sub_add_cancel hjm]
  omega

/-- A labelled permanent with entries congruent to one modulo q = p^e. -/
theorem permanent_ne_zero (h : FactorialBound p e (Fintype.card ι))
    (A : ι → ι → ℤ) :
    (∑ σ : Perm ι, ∏ i, (((p ^ e : ℕ) : ℤ) * A i (σ i) + 1)) ≠ 0 := by
  let m := Fintype.card ι
  let D := p ^ (padicValNat p m.factorial + 1)
  let term (s : Finset ι) := ((p ^ e : ℕ) : ℤ) ^ s.card *
    ∑ σ : Perm ι, ∏ i ∈ s, A i (σ i)
  have hc : term ∅ = (m.factorial : ℤ) := by
    simp [term, Fintype.card_perm, m]
  have hd : (D : ℤ) ∣ ∑ s ∈ (univ : Finset (Finset ι)).erase ∅, term s := by
    apply Finset.dvd_sum
    intro s hs
    have hj := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1)
    have hc' := Int.natCast_dvd_natCast.mpr (h.correction hj (card_le_univ s))
    rw [Nat.cast_mul, Nat.cast_pow (p ^ e)] at hc'
    exact hc'.trans (mul_dvd_mul (dvd_refl _) (unused_factorial_dvd A s))
  have hex : (∑ σ : Perm ι, ∏ i, (((p ^ e : ℕ) : ℤ) * A i (σ i) + 1)) =
      ∑ s : Finset ι, term s := by
    simp_rw [Finset.prod_add_one, powerset_univ, prod_mul_distrib, prod_const]
    rw [sum_comm]
    simp only [term, mul_sum]
  rw [hex, ← sum_erase_add _ _ (mem_univ ∅), hc]
  intro hz
  have hn : (D : ℤ) ∣ (m.factorial : ℤ) := by
    rw [show (m.factorial : ℤ) = -∑ s ∈ (univ : Finset (Finset ι)).erase ∅, term s
        from eq_neg_of_add_eq_zero_right hz]
    exact dvd_neg.mpr hd
  exact pow_succ_padicValNat_not_dvd (p := p) (factorial_ne_zero m)
    (Int.natCast_dvd_natCast.mp hn)

end BatchCodesEvenQ
