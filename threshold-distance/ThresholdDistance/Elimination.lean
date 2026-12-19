import ThresholdDistance.Inertia
import ThresholdDistance.Pivots
import Mathlib.Tactic.FieldSimp

/-!
# Exact elimination at the level of real quadratic forms

The off-diagonal r only enters through r² = 2. At a zero pivot we split
off a hyperbolic plane, including its coupling to the next coordinate.
Unused coordinates of the sequence have zero coefficients.
-/

noncomputable section
namespace ThresholdDistance.Path
open Pivots LinearMap

abbrev Seq := ℕ → ℝ

def tail : Seq →ₗ[ℝ] Seq := LinearMap.funLeft ℝ ℝ Nat.succ

def front : List ℤ → Seq →ₗ[ℝ] ℝ
  | [] => 0
  | _ :: _ => LinearMap.proj 0

def prepend {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] Seq) : E →ₗ[ℝ] Seq where
  toFun x := fun | 0 => f x | i+1 => g x i
  map_add' x y := by ext i; cases i <;> simp
  map_smul' c x := by ext i; cases i <;> simp

@[simp] theorem prepend_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] Seq) (x : E) : prepend f g x 0 = f x := rfl

@[simp] theorem tail_prepend {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] Seq) (x : E) : tail (prepend f g x) = g x := rfl

/-- Tridiagonal quadratic form of an integer list. -/
def form (r : ℝ) : List ℤ → Seq → ℝ
  | [], _ => 0
  | a :: l, x => a * x 0 ^ 2 + 2*r*x 0*front l (tail x) + form r l (tail x)

/-- Subtract the incoming rational correction at the first coordinate. -/
def corrected (r : ℝ) (δ : ℚ) (l : List ℤ) (x : Seq) : ℝ :=
  form r l x - (δ : ℝ) * front l x ^ 2

@[simp] theorem corrected_zero (r : ℝ) (l : List ℤ) : corrected r 0 l = form r l := by
  ext x
  simp [corrected]

theorem corrected_cons (r : ℝ) (δ : ℚ) (a : ℤ) (l : List ℤ) (x : Seq) :
    corrected r δ (a :: l) x = (((a : ℚ) - δ : ℚ) : ℝ) * x 0 ^ 2 +
      2*r*x 0*front l (tail x) + form r l (tail x) := by
  simp [corrected, form, front]
  ring

private theorem scalar_index (d : ℚ) :
    HasIndex (fun x : ℝ => (d : ℝ)*x^2) (if 0 < d then 1 else 0) := by
  split
  next hd =>
    rw [← Module.finrank_self ℝ]
    apply HasIndex.posDef (by simp)
    exact fun x hx => mul_pos (by exact_mod_cast hd) (sq_pos_of_ne_zero hx)
  next hd =>
    apply HasIndex.nonpos (by simp)
    exact fun x => mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_gt hd)
      (sq_nonneg x)

/-- The hyperbolic plane has exactly one positive direction. -/
private theorem plane_index {r : ℝ} (hr : r^2 = 2) :
    HasIndex (fun x : ℝ × ℝ => 2*r*x.1*x.2) 1 := by
  refine ⟨by simp, ?_, ?_⟩
  · apply Upper.of_map (LinearMap.snd ℝ ℝ ℝ) _ (Module.finrank_self ℝ)
    intro x hx
    change x.2 = 0 at hx
    simp [hx]
  · apply Lower.of_map ((r • LinearMap.id : ℝ →ₗ[ℝ] ℝ).prod LinearMap.id) _
      (Module.finrank_self ℝ)
    intro x hx
    change 0 < 2*r*(r*x)*x
    rw [show 2*r*(r*x)*x = 2*r^2*x^2 by ring, hr]
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero hx)

private theorem square_identity {r : ℝ} (hr : r^2 = 2) {d : ℚ} (hd : d ≠ 0)
    (u v : ℝ) :
    (d : ℝ)*u^2 + 2*r*u*v =
      (d : ℝ)*(u + (r/d)*v)^2 - ((2/d : ℚ) : ℝ)*v^2 := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  push_cast
  field_simp
  nlinarith only [congrArg (fun z : ℝ => z*v^2) hr]

/-- A nonzero pivot splits off one scalar form. -/
private theorem single_step {r : ℝ} (hr : r^2 = 2) (a : ℤ) (δ : ℚ)
    (l : List ℤ) (hd : (a : ℚ) - δ ≠ 0) {k : ℕ}
    (ih : HasIndex (corrected r (2/((a : ℚ) - δ)) l) k) :
    HasIndex (corrected r δ (a :: l)) (k + (if 0 < (a : ℚ) - δ then 1 else 0)) := by
  let d : ℚ := (a : ℚ) - δ
  let t : Seq →ₗ[ℝ] ℝ := (r / (d : ℝ)) • front l
  let f : Seq →ₗ[ℝ] (Seq × ℝ) := tail.prod (LinearMap.proj 0 + t.comp tail)
  let g : (Seq × ℝ) →ₗ[ℝ] Seq :=
    prepend (LinearMap.snd _ _ _ - t.comp (LinearMap.fst _ _ _)) (LinearMap.fst _ _ _)
  have he (x : Seq) : corrected r δ (a :: l) x =
      corrected r (2/d) l (tail x) + (d : ℝ) * (x 0 + t (tail x))^2 := by
    rw [corrected_cons, square_identity hr hd]
    change _ = (form r l (tail x) - ((2/d : ℚ) : ℝ) * front l (tail x)^2) +
      (d : ℝ) * (x 0 + (r/(d : ℝ))*front l (tail x))^2
    unfold d
    ring
  apply (ih.sum (scalar_index d)).transfer f g he
  intro x
  rw [he]
  simp [g, d]

/-- At zero we absorb the next diagonal and the outgoing edge by
translating the first coordinate. No division by a pivot occurs. -/
private theorem double_step {r : ℝ} (hr : r^2 = 2) (a b : ℤ) (δ : ℚ)
    (l : List ℤ) (hd : (a : ℚ) - δ = 0) {k : ℕ} (ih : HasIndex (form r l) k) :
    HasIndex (corrected r δ (a :: b :: l)) (k + 1) := by
  let t : Seq →ₗ[ℝ] ℝ := ((b : ℝ)*r/4) • LinearMap.proj 0 + (front l).comp tail
  let f : Seq →ₗ[ℝ] (Seq × ℝ × ℝ) :=
    (tail.comp tail).prod ((LinearMap.proj 0 + t.comp tail).prod ((LinearMap.proj 0).comp tail))
  let p : (Seq × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := LinearMap.snd _ _ _
  let u := (LinearMap.fst ℝ ℝ ℝ).comp p
  let v := (LinearMap.snd ℝ ℝ ℝ).comp p
  let rest : (Seq × ℝ × ℝ) →ₗ[ℝ] Seq := prepend v (LinearMap.fst _ _ _)
  let g := prepend (u - t.comp rest) rest
  have he (x : Seq) : corrected r δ (a :: b :: l) x =
      form r l (tail (tail x)) + 2*r*(x 0 + t (tail x))*(tail x 0) := by
    rw [corrected_cons, hd, form]
    simp only [Rat.cast_zero, zero_mul, zero_add, front, t, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply, LinearMap.comp_apply]
    linarith only [congrArg (fun z : ℝ => z*(b : ℝ)*(tail x 0)^2) hr]
  apply (ih.sum (plane_index hr)).transfer f g he
  intro x
  rw [he]
  simp [g, rest, u, v, p]

/-- Exact rational elimination, including a terminal zero and every possible
two-by-two restart. -/
theorem corrected_index {r : ℝ} (hr : r^2 = 2) (l : List ℤ) (δ : ℚ) :
    HasIndex (corrected r δ l) (count (some δ) l) := by
  induction l using List.twoStepInduction generalizing δ with
  | nil =>
    simp only [count]
    exact HasIndex.nonpos (by simp [corrected, form, front]) (by simp [corrected, form, front])
  | singleton a =>
    simp only [count, gain, zero_add]
    by_cases h : (a : ℚ) - δ = 0
    · rw [h, ite_eq_right (lt_irrefl _)]
      apply HasIndex.nonpos
      · simp [corrected_cons, h, form, front]
      · intro x
        simp [corrected_cons, h, form, front]
    · have h0 : HasIndex (corrected r (2/((a : ℚ)-δ)) []) 0 :=
        HasIndex.nonpos (by simp [corrected, form, front]) (by simp [corrected, form, front])
      simpa using single_step hr a δ [] h h0
  | cons_cons a b l ih ih' =>
    rw [count, next, gain]
    by_cases h : (a : ℚ) - δ = 0
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le), add_zero, count, next, gain]
      apply double_step hr a b δ l h
      simpa using ih 0
    · rw [ite_eq_right h]
      exact single_step hr a δ (b :: l) h (ih' b _)

theorem index {r : ℝ} (hr : r^2 = 2) (l : List ℤ) :
    HasIndex (form r l) (count (some 0) l) := by
  simpa using corrected_index hr l 0

end ThresholdDistance.Path
