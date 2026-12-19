import BatchCodesEvenQ.Model
import BatchCodesEvenQ.OrbitMatrix
import Mathlib.FieldTheory.Finite.Basic

/-!
# Serving every list on a doubled projective space

Rows use the first copy and columns the second. Delete the dummy zero
orbit and, if a request is already on an assigned point, keep just that
server. Both operations preserve disjointness.
-/

namespace BatchCodesEvenQ
open scoped Classical
open Equiv
noncomputable section

abbrev Server (K : Type*) [Field K] (s : ℕ) := Point K s ⊕ Point K s

variable {K : Type*} [Field K] {s : ℕ}

/-- The two indexed columns at p can be any nonzero vectors on p. -/
def Doubled (C : Server K s → Vec K s) : Prop :=
  ∀ p : Point K s, orbit (C (.inl p)) = some p ∧ orbit (C (.inr p)) = some p

private def assigned (u v : Index K s) : Server K s → Prop
  | .inl p => u = some p
  | .inr p => v = some p

/-- Turn the orbit relation into an equation between actual vectors. -/
private theorem relation {u v : Index K s} {r : Vec K s}
    (h : ∃ t : K, t ≠ 0 ∧ orbit (vec u + t • r) = v) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ r = a • vec u + b • vec v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨c, hc, hh⟩ := (orbit_eq_iff _ _).mp (h.trans (orbit_vec v).symm)
  have he : t • r = c • vec v - vec u :=
    eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hh)
  refine ⟨-t⁻¹, t⁻¹ * c, neg_ne_zero.mpr (inv_ne_zero ht), mul_ne_zero (inv_ne_zero ht) hc, ?_⟩
  calc
    r = t⁻¹ • (t • r) := (inv_smul_smul₀ ht r).symm
    _ = _ := by rw [he, smul_sub, neg_smul, mul_smul, sub_eq_neg_add]

private theorem recover_assigned {C : Server K s → Vec K s} (hc : Doubled C)
    (u v : Index K s) (r : Vec K s) (hr : r ≠ 0)
    (h : ∃ t : K, t ≠ 0 ∧ orbit (vec u + t • r) = v) :
    ∃ A : Finset (Server K s), (∀ x ∈ A, assigned u v x) ∧ LocalRecovery C r A := by
  have single (x : Server K s) (hx : assigned u v x) (he : orbit r = orbit (C x)) :
      ∃ A : Finset (Server K s), (∀ y ∈ A, assigned u v y) ∧ LocalRecovery C r A :=
    ⟨{x}, by simpa using hx, Or.inl ⟨x, rfl, (orbit_eq_iff _ _).mp he⟩⟩
  obtain ⟨a, b, ha, hb, he⟩ := relation h
  cases u with
  | none =>
    cases v with
    | none => exact (hr (by simpa using he)).elim
    | some q =>
      apply single (.inr q) rfl
      rw [(hc q).2, he]
      simp [orbit_smul hb]
  | some p =>
    by_cases hp : orbit r = some p
    · exact single (.inl p) rfl (hp.trans (hc p).1.symm)
    cases v with
    | none =>
      exfalso
      apply hp
      rw [he]
      simp [orbit_smul ha]
    | some q =>
      by_cases hq : orbit r = some q
      · exact single (.inr q) rfl (hq.trans (hc q).2.symm)
      have hpq : p ≠ q := by
        rintro rfl
        have hsum : r = (a + b) • p.rep := by rw [add_smul]; exact he
        have hn : a + b ≠ 0 := by
          intro hzero
          rw [hzero, zero_smul] at hsum
          exact hr hsum
        exact hp (by rw [hsum, orbit_smul hn, orbit_rep])
      obtain ⟨c, hc', hcp⟩ := (orbit_eq_iff _ _).mp ((orbit_rep p).trans (hc p).1.symm)
      obtain ⟨d, hd, hdq⟩ := (orbit_eq_iff _ _).mp ((orbit_rep q).trans (hc q).2.symm)
      refine ⟨{.inl p, .inr q}, ?_, Or.inr ⟨.inl p, .inr q, by ext x; simp, by simp,
        ?_, ?_, ?_, a*c, b*d, mul_ne_zero ha hc', mul_ne_zero hb hd, ?_⟩⟩
      · simp [assigned]
      · rw [(hc p).1, (hc q).2]; exact fun h => hpq (Option.some.inj h)
      · rwa [(hc p).1]
      · rwa [(hc q).2]
      · rw [he, vec_some, vec_some, hcp, hdq, mul_smul, mul_smul]

/-- Every list of N+1 nonzero vectors is served with locality two by
**any** doubled choice of projective representatives. -/
theorem doubled_serves [Fintype K] (hq : 2 < Fintype.card K) (hs : 0 < s)
    {C : Server K s → Vec K s} (hc : Doubled C)
    {I : Type*} [Fintype I] (hI : Fintype.card I = N (Fintype.card K) s + 1)
    (r : I → Vec K s) (hr : ∀ i, r i ≠ 0) : ServesLocally C r := by
  obtain ⟨p, _, e, hp, hk⟩ := FiniteField.card' K
  have : Fact p.Prime := ⟨hp⟩
  let E : I ≃ Index K s := Fintype.equivOfCardEq (hI.trans (index_count K s).symm)
  obtain ⟨row, col, hm⟩ := orbit_matching hk (hq.trans_eq hk) hs (r ∘ E.symm)
  have h (i : I) := recover_assigned hc (row (E i)) (col (E i)) (r i) (hr i)
    (by simpa using hm (E i))
  choose A hslot hrec using h
  refine ⟨A, ?_, hrec⟩
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro x hxi hxj
  have hi := hslot i x hxi
  have hj := hslot j x hxj
  cases x with
  | inl a => exact hij (E.injective (row.injective (hi.trans hj.symm)))
  | inr a => exact hij (E.injective (col.injective (hi.trans hj.symm)))

/-- The projective formulation, allowing arbitrary repetitions in the list. -/
theorem projective_serving [Fintype K] (hq : 2 < Fintype.card K) (hs : 0 < s)
    {C : Server K s → Vec K s} (hc : Doubled C)
    (r : Fin (N (Fintype.card K) s + 1) → Point K s) :
    ServesLocally C (fun i => (r i).rep) :=
  doubled_serves hq hs hc (Fintype.card_fin _) _ (fun i => (r i).rep_nonzero)

end
end BatchCodesEvenQ
