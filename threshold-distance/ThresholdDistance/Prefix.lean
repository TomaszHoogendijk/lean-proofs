import ThresholdDistance.Inertia

/-!
# A direct six-vertex bound

For a zero-diagonal symmetric matrix with constant columns above the
diagonal, only the prefix sums of a vector matter. This argument works
even if all the column constants are arbitrary reals in [1, 2].
-/

noncomputable section
namespace ThresholdDistance
open Finset Matrix
namespace Prefix

/-- Weight assigned to the square of a prefix of length i. -/
def weight (i : ℕ) : ℝ :=
  match i % 6 with
  | 2 => 1/2
  | 3 => 2/3
  | 4 => 3/4
  | 5 => 1
  | _ => 0

private theorem edge_ends (i : ℕ) (x y : ℝ)
    (hx : i % 6 = 0 → x = 0) (hy : (i+1) % 6 = 0 → y = 0) :
    weight i * x^2 + x*(y-x) ≤ weight (i+1) * y^2 ∧
    weight i * x^2 + 2*x*(y-x) ≤ weight (i+1) * y^2 := by
  have h : i % 6 = 0 ∨ i % 6 = 1 ∨ i % 6 = 2 ∨ i % 6 = 3 ∨ i % 6 = 4 ∨ i % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h
  · have := hx h
    norm_num [weight, Nat.add_mod i 1 6, h, this]
  · norm_num [weight, Nat.add_mod i 1 6, h]
    constructor
    · linarith only [sq_nonneg (y-x), sq_nonneg x]
    · linarith only [sq_nonneg (y-2*x)]
  · norm_num [weight, Nat.add_mod i 1 6, h]
    constructor
    · linarith only [sq_nonneg (x-y), sq_nonneg y]
    · linarith only [sq_nonneg (2*y-3*x)]
  · norm_num [weight, Nat.add_mod i 1 6, h]
    constructor
    · linarith only [sq_nonneg (3*y-2*x)]
    · linarith only [sq_nonneg (3*y-4*x)]
  · norm_num [weight, Nat.add_mod i 1 6, h]
    constructor
    · linarith only [sq_nonneg (2*y-x)]
    · linarith only [sq_nonneg (y-x), sq_nonneg x]
  · have := hy (by omega)
    norm_num [weight, Nat.add_mod i 1 6, h, this]
    constructor <;> linarith only [sq_nonneg x]

theorem edge (i : ℕ) (x y c : ℝ) (hc : 1 ≤ c ∧ c ≤ 2)
    (hx : i % 6 = 0 → x = 0) (hy : (i+1) % 6 = 0 → y = 0) :
    weight i * x^2 + c*x*(y-x) ≤ weight (i+1) * y^2 := by
  obtain ⟨hl, hr⟩ := edge_ends i x y hx hy
  rcases le_total 0 (x*(y-x)) with h | h
  · linarith only [hr, mul_le_mul_of_nonneg_right hc.2 h]
  · linarith only [hl, mul_le_mul_of_nonpos_right hc.1 h]

theorem energy (c p : ℕ → ℝ) (m : ℕ) (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 2)
    (hz : ∀ i ≤ m, i % 6 = 0 → p i = 0) :
    ∑ i ∈ range m, c i * p i * (p (i+1) - p i) ≤ weight m * p m ^ 2 := by
  induction m with
  | zero => simp [weight]
  | succ m ih =>
    rw [sum_range_succ]
    have h := ih (fun i hi => hz i (by omega))
    exact (add_le_add_left h _).trans (edge m _ _ _ (hc m) (hz m (by omega)) (hz _ le_rfl))

def partialSum (x : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ range i, x j

/-- Impose a zero prefix at each multiple of six up to m and at m itself. -/
def cuts (m : ℕ) : (ℕ → ℝ) →ₗ[ℝ] Vec ((m+5)/6) where
  toFun x k := partialSum x (min (6*(k.val+1)) m)
  map_add' x y := by ext; simp [partialSum, sum_add_distrib]
  map_smul' c x := by ext; simp [partialSum, mul_sum]

theorem cuts_zero (m : ℕ) (x : ℕ → ℝ) (h : cuts m x = 0)
    (i : ℕ) (hi : i ≤ m) (hd : i % 6 = 0 ∨ i = m) : partialSum x i = 0 := by
  by_cases h0 : i = 0
  · simp [partialSum, h0]
  let k : Fin ((m+5)/6) := ⟨(i-1)/6, by omega⟩
  have he : min (6*(k.val+1)) m = i := by
    change min (6*((i-1)/6+1)) m = i
    omega
  rw [← he]
  exact congrFun h k

theorem nonpos (c x : ℕ → ℝ) (m : ℕ) (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 2)
    (h : cuts m x = 0) :
    ∑ i ∈ range (m+1), c i * partialSum x i * x i ≤ 0 := by
  have hz := cuts_zero m x h
  have he := energy c (partialSum x) m hc (fun i hi hd => hz i hi (.inl hd))
  have hs (i : ℕ) : partialSum x (i+1) - partialSum x i = x i := by
    simp [partialSum, sum_range_succ]
  simp_rw [hs] at he
  rw [sum_range_succ, hz m le_rfl (.inr rfl), mul_zero, zero_mul, add_zero]
  rwa [hz m le_rfl (.inr rfl), zero_pow (by decide : 2 ≠ 0), mul_zero] at he

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Read the coordinates in the given order and extend by zeros. -/
def readVec (e : Fin n ≃ ι) : (ι → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun v i := if h : i < n then v (e ⟨i, h⟩) else 0
  map_add' x y := by ext i; by_cases h : i < n <;> simp [h]
  map_smul' c x := by ext i; by_cases h : i < n <;> simp [h]

omit [Fintype ι] in
@[simp] theorem readVec_val (e : Fin n ≃ ι) (v : ι → ℝ) (i : Fin n) :
    readVec e v i.val = v (e i) := by simp [readVec, i.isLt]

/-- Expand the quadratic form once over the strict upper triangle. -/
theorem expand (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (e : Fin n ≃ ι)
    (c : ℕ → ℝ) (h0 : ∀ i, A i i = 0)
    (hcol : ∀ i j : Fin n, i < j → A (e i) (e j) = c j.val) (v : ι → ℝ) :
    qf A v = 2 * ∑ j ∈ range n, c j * partialSum (readVec e v) j * readVec e v j := by
  let x := readVec e v
  let B (i j : ℕ) := if i < j then c j * x i * x j else 0
  have hb (j : ℕ) (hj : j ∈ range n) :
      ∑ i ∈ range n, B i j = c j * partialSum x j * x j := by
    rw [← sum_range_add_sum_Ico (fun i => B i j) (mem_range.mp hj).le]
    have tail : ∑ i ∈ Ico j n, B i j = 0 := by
      exact sum_eq_zero fun i hi => ite_eq_right (not_lt.mpr (mem_Ico.mp hi).1)
    rw [tail, add_zero, partialSum, mul_sum, sum_mul]
    exact sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
  have he : qf A v = ∑ i ∈ range n, ∑ j ∈ range n, (B i j + B j i) := by
    simp only [qf, Matrix.mulVec, dotProduct]
    rw [← e.sum_comp, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    rw [← e.sum_comp, mul_sum, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [B, x, hij, not_lt.mpr hij.le,
        hcol i j hij]
      ring
    · subst j
      simp [B, h0]
    · have hji : A (e i) (e j) = c i.val := by
        rw [← hA.apply, hcol j i hij, star_trivial]
      simp [B, x, hij, not_lt.mpr hij.le, hji]
      ring
  rw [he]
  simp_rw [sum_add_distrib]
  rw [sum_comm (f := B), ← two_mul]
  exact congrArg (2 * ·) (sum_congr rfl hb)

/-- The weighted, order-only version of the distance bound. -/
theorem upper (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (e : Fin n ≃ ι)
    (c : ℕ → ℝ) (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 2) (h0 : ∀ i, A i i = 0)
    (hcol : ∀ i j : Fin n, i < j → A (e i) (e j) = c j.val) :
    Upper (qf A) ((n+4)/6) := by
  cases n with
  | zero =>
    refine ⟨0, fun v _ => ?_⟩
    simp [expand A hA e c h0 hcol]
  | succ m =>
    refine ⟨(cuts m).comp (readVec e), fun v hv => ?_⟩
    rw [expand A hA e c h0 hcol]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (nonpos c _ m hc hv)

end Prefix
end ThresholdDistance
