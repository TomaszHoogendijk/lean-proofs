import BatchCodesEvenQ.Valuation
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Data.Matrix.Mul

/-!
# Vectors, projective points and the zero orbit

A row or column of the quotient matrix is either the zero orbit or a point
of the projective space. Two indices are distinguished by a dot-product
test against some vector. No nondegeneracy of a quadratic form is needed.
-/

namespace BatchCodesEvenQ
open scoped LinearAlgebra.Projectivization Classical
open Projectivization
noncomputable section

abbrev Vec (K : Type*) (s : ℕ) := Fin s → K
abbrev Point (K : Type*) [Field K] (s : ℕ) := ℙ K (Vec K s)
abbrev Index (K : Type*) [Field K] (s : ℕ) := Option (Point K s)

variable {K : Type*} [Field K] {s : ℕ}

scoped instance pointsFintype [Finite K] : Fintype (Point K s) := Fintype.ofFinite _

theorem point_count (K : Type*) [Field K] [Fintype K] (s : ℕ) :
    Fintype.card (Point K s) = N (Fintype.card K) s := by
  rw [← Nat.card_eq_fintype_card, Projectivization.card'', Nat.card_fun]
  simp [Nat.card_eq_fintype_card, N]

theorem index_count (K : Type*) [Field K] [Fintype K] (s : ℕ) :
    Fintype.card (Index K s) = N (Fintype.card K) s + 1 := by
  rw [Fintype.card_option, point_count]

/-- Class of a vector up to nonzero scaling, including zero. -/
def orbit (v : Vec K s) : Index K s :=
  if h : v = 0 then none else some (Projectivization.mk K v h)

/-- Chosen row or column representative. -/
def vec : Index K s → Vec K s
  | none => 0
  | some p => p.rep

@[simp] theorem orbit_zero : orbit (0 : Vec K s) = none := by simp [orbit]
@[simp] theorem vec_none : vec (none : Index K s) = 0 := rfl
@[simp] theorem vec_some (p : Point K s) : vec (some p) = p.rep := rfl

theorem orbit_of_ne {v : Vec K s} (h : v ≠ 0) :
    orbit v = some (Projectivization.mk K v h) := by simp [orbit, h]

@[simp] theorem orbit_rep (p : Point K s) : orbit p.rep = some p := by
  rw [orbit_of_ne p.rep_nonzero, mk_rep]

@[simp] theorem orbit_vec (i : Index K s) : orbit (vec i) = i := by
  cases i <;> simp

theorem vec_orbit (v : Vec K s) : ∃ a : K, a ≠ 0 ∧ vec (orbit v) = a • v := by
  by_cases hv : v = 0
  · exact ⟨1, one_ne_zero, by simp [hv]⟩
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  rw [orbit_of_ne hv]
  exact ⟨a, a.ne_zero, ha.symm⟩

theorem orbit_smul {a : K} (ha : a ≠ 0) (v : Vec K s) : orbit (a • v) = orbit v := by
  by_cases hv : v = 0
  · simp [hv]
  rw [orbit_of_ne (smul_ne_zero ha hv), orbit_of_ne hv]
  exact congrArg some ((mk_eq_mk_iff' K _ _ _ _).mpr ⟨a, rfl⟩)

theorem orbit_eq_iff (v w : Vec K s) :
    orbit v = orbit w ↔ ∃ a : K, a ≠ 0 ∧ v = a • w := by
  constructor
  · intro h
    obtain ⟨a, ha, hv⟩ := vec_orbit v
    obtain ⟨b, hb, hw⟩ := vec_orbit w
    rw [h, hw] at hv
    refine ⟨a⁻¹ * b, mul_ne_zero (inv_ne_zero ha) hb, ?_⟩
    rw [mul_smul, hv, inv_smul_smul₀ ha]
  · rintro ⟨a, ha, rfl⟩
    exact orbit_smul ha _

/-- Proportionality from equality of the two kernels. Test on vectors
supported on at most two coordinates. -/
theorem orbit_eq_of_orthogonal (x y : Vec K s)
    (h : ∀ r : Vec K s, x ⬝ᵥ r = 0 ↔ y ⬝ᵥ r = 0) : orbit x = orbit y := by
  have hc (i : Fin s) : x i = 0 ↔ y i = 0 := by
    simpa only [dotProduct_single_one] using h (Pi.single i 1)
  by_cases hx : x = 0
  · have hy : y = 0 := funext fun i => (hc i).mp (congrFun hx i)
    rw [hx, hy]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  have hiy : y i ≠ 0 := mt (hc i).mpr hi
  symm
  refine (orbit_eq_iff y x).mpr ⟨y i / x i, div_ne_zero hiy hi, ?_⟩
  funext j
  have ht := h (Pi.single i (x j) - Pi.single j (x i))
  simp only [dotProduct_sub, dotProduct_single, sub_eq_zero] at ht
  symm
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hi]
  exact ht.mp (mul_comm _ _)

end
end BatchCodesEvenQ
