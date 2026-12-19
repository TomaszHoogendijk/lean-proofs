module

public import FormalConjecturesForMathlib.Geometry.«2d»
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Determinant signs and a supporting edge

For fixed u and v, the determinant is affine in the test point. An open
half-plane together with just one point on its boundary is still convex.
-/

@[expose] public section

open EuclideanGeometry

namespace Erdos216.Plane

/-- Twice the signed area of the ordered triangle. -/
noncomputable def det (u v z : ℝ²) : ℝ :=
  (v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)

@[simp] lemma det_left (u v : ℝ²) : det u v u = 0 := by simp [det]

@[simp] lemma det_right (u v : ℝ²) : det u v v = 0 := by unfold det; ring

lemma det_zero_of_collinear {u v z : ℝ²} (h : Collinear ℝ {u,v,z}) : det u v z = 0 := by
  obtain ⟨w, hw⟩ := (collinear_iff_of_mem (by simp : u ∈ ({u,v,z} : Set ℝ²))).mp h
  obtain ⟨r, hr⟩ := hw v (by simp)
  obtain ⟨s, hs⟩ := hw z (by simp)
  rw [hr, hs]
  simp only [det, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma collinear_of_det_zero {u v z : ℝ²} (huv : u ≠ v) (hd : det u v z = 0) :
    Collinear ℝ {u,v,z} := by
  have hline : ∃ t : ℝ, z = t • (v - u) + u := by
    unfold det at hd
    by_cases h : v 0 - u 0 = 0
    · have h' : v 1 - u 1 ≠ 0 := by
        intro he
        apply huv
        apply PiLp.ext
        intro i
        fin_cases i
        · exact (sub_eq_zero.mp h).symm
        · exact (sub_eq_zero.mp he).symm
      refine ⟨(z 1 - u 1) / (v 1 - u 1), PiLp.ext ?_⟩
      intro i
      fin_cases i <;> simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, Fin.zero_eta, Fin.mk_one] <;> field_simp <;> linarith only [hd]
    · refine ⟨(z 0 - u 0) / (v 0 - u 0), PiLp.ext ?_⟩
      intro i
      fin_cases i <;> simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, Fin.zero_eta, Fin.mk_one] <;> field_simp <;> linarith only [hd]
  rw [collinear_iff_of_mem (by simp : u ∈ ({u,v,z} : Set ℝ²))]
  refine ⟨v - u, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [vadd_eq_add]⟩
  · simpa only [vadd_eq_add] using hline

private lemma det_mix (u v x y : ℝ²) {r s : ℝ} (h : r + s = 1) :
    det u v (r • x + s • y) = r * det u v x + s * det u v y := by
  have : s = 1 - r := by linarith
  rw [this]
  simp only [det, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A positive half-plane with one boundary point adjoined. -/
private lemma convex_side (u v e : ℝ²) (w : ℝ) (he : det u v e = 0) :
    Convex ℝ {z | z = e ∨ 0 < w * det u v z} := by
  rw [convex_iff_forall_pos]
  intro x hx y hy r s hr hs hrs
  change x = e ∨ 0 < w * det u v x at hx
  change y = e ∨ 0 < w * det u v y at hy
  change r • x + s • y = e ∨ 0 < w * det u v (r • x + s • y)
  rw [det_mix u v x y hrs, show w * (r * det u v x + s * det u v y) =
      r * (w * det u v x) + s * (w * det u v y) by ring]
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · left
    rw [← add_smul, hrs, one_smul]
  · right
    simpa [he] using mul_pos hs hy
  · right
    simpa [he] using mul_pos hr hx
  · exact .inr (add_pos (mul_pos hr hx) (mul_pos hs hy))

/-- If all points other than x and e are strictly on the positive side,
deleting x leaves a hull that misses x. -/
lemma endpoint {S : Set ℝ²} {u v x e : ℝ²} {w : ℝ} (hne : x ≠ e)
    (hx : det u v x = 0) (he : det u v e = 0)
    (hside : ∀ z ∈ S, z = x ∨ z = e ∨ 0 < w * det u v z) :
    x ∉ convexHull ℝ (S \ {x}) := by
  have hsub : S \ {x} ⊆ {z | z = e ∨ 0 < w * det u v z} :=
    fun z hz => (hside z hz.1).resolve_left hz.2
  intro h
  have hpos := (convexHull_min hsub (convex_side u v e w he) h).resolve_left hne
  simp [hx] at hpos

/-- Three nonzero determinants occupy only two open half-planes. -/
lemma same_side {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    0 < x * y ∨ 0 < x * z ∨ 0 < y * z := by
  rw [mul_pos_iff, mul_pos_iff, mul_pos_iff]
  rcases lt_or_gt_of_ne hx with h | h <;> rcases lt_or_gt_of_ne hy with k | k <;>
    rcases lt_or_gt_of_ne hz with l | l <;> tauto

end Erdos216.Plane
