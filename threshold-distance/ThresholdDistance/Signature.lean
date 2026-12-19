import ThresholdDistance.Graph
import ThresholdDistance.Tridiagonal
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Signatures and the dual matrix

Cells are numbered from zero, so the even cells are the zero runs, and
the odd cells are the one runs. All 2h run lengths are positive.
-/
noncomputable section
namespace ThresholdDistance

open Matrix Finset SimpleGraph

structure Signature where
  h : ℕ
  levels : 1 ≤ h
  size : Fin (2*h) → ℕ
  positive : ∀ i, 1 ≤ size i

/-- Distances off the diagonal depend on the later cell. -/
def cellWeight {m : ℕ} (i : Fin m) : ℝ := if i.val % 2 = 1 then 1 else 2

theorem cellWeight_pos {m : ℕ} (i : Fin m) : 0 < cellWeight i := by
  unfold cellWeight
  split <;> norm_num

namespace Signature
variable (s : Signature)

abbrev Cell := Fin (2*s.h)

def order : ℕ := ∑ i, s.size i

def first : s.Cell := ⟨0, by have := s.levels; omega⟩

def last : s.Cell := ⟨2*s.h-1, by have := s.levels; omega⟩

theorem first_ne_last : s.first ≠ s.last := by
  have := s.levels
  simp only [first, last, ne_eq, Fin.mk.injEq]
  omega

theorem last_odd : s.last.val % 2 = 1 := by
  have := s.levels
  change (2*s.h-1) % 2 = 1
  omega

theorem le_last (i : s.Cell) : i ≤ s.last := by
  change i.val ≤ 2*s.h-1
  omega

/-- The diagonal of S₀. Both subtractions are present also when h = 1. -/
def entry (i : s.Cell) : ℤ :=
  (s.size i : ℤ) - (if i = s.first then 2 else 0) - (if i = s.last then 2 else 0)

def S₀ : Matrix s.Cell s.Cell ℝ := tridiagonal s.entry (Real.sqrt 2)

theorem hermitian : s.S₀.IsHermitian := tridiagonal_hermitian _ _

def dualIndex : ℕ := iPlus s.S₀ s.hermitian

theorem dual_count : s.dualIndex = Pivots.count (some 0) (List.ofFn s.entry) :=
  tridiagonal_count s.entry (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))

theorem sum_entry : ∑ i, s.entry i = (s.order : ℤ) - 4 := by
  simp [entry, order, sum_sub_distrib]
  ring

theorem dual_bound : 6 * (s.dualIndex : ℤ) ≤ (s.order : ℤ) + 6 * s.h - 2 := by
  have hh := s.levels
  have ha (i : s.Cell) : -1 ≤ s.entry i := by
    have := s.positive i
    have hne := s.first_ne_last
    unfold entry
    split_ifs <;> first | omega | grind
  have hi (i : s.Cell) (h1 : 0 < i.val) (h2 : i.val + 1 < 2*s.h) : 1 ≤ s.entry i := by
    have hf : i ≠ s.first := fun h => by rw [h] at h1; exact (lt_irrefl 0) h1
    have hl : i ≠ s.last := by
      intro h
      rw [h] at h2
      change 2*s.h-1+1 < 2*s.h at h2
      omega
    simpa [entry, hf, hl] using s.positive i
  have hb := tridiagonal_bound s.entry (by omega) ha hi
    (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  rw [s.sum_entry] at hb
  unfold dualIndex S₀
  omega

/-- Applying the positive-index identity in additive form avoids truncated subtraction. -/
theorem bound_of_identity {k : ℕ} (he : k + (s.h-1) = s.dualIndex) :
    k ≤ (s.order + 4) / 6 := by
  have := s.levels
  have := s.dual_bound
  omega

variable {V : Type*} [Fintype V]

/-- A signature on any vertex labeling. The two data are the sizes of
the fibers and the threshold adjacency rule between and inside cells. -/
structure Realizes (G : SimpleGraph V) (cell : V → s.Cell) : Prop where
  sizes : ∀ i, #{v | cell v = i} = s.size i
  adj : ∀ u v, G.Adj u v ↔ u ≠ v ∧ (max (cell u) (cell v)).val % 2 = 1

namespace Realizes
variable {s} {G : SimpleGraph V} {cell : V → s.Cell}
    (h : s.Realizes G cell)
include h

theorem sum_cells {A : Type*} [AddCommMonoid A] (f : s.Cell → A) :
    ∑ v, f (cell v) = ∑ i, s.size i • f i := by
  rw [← Finset.sum_fiberwise' univ cell f]
  simp only [sum_const, h.sizes]

theorem card_eq : Fintype.card V = s.order := by
  simpa [order] using h.sum_cells (fun _ => (1 : ℕ))

theorem onto : Function.Surjective cell := by
  intro i
  have hp : 0 < #{v | cell v = i} := by rw [h.sizes]; exact s.positive i
  obtain ⟨v, hv⟩ := card_pos.mp hp
  exact ⟨v, (mem_filter.mp hv).2⟩

theorem universal : ∃ w, ∀ v, v ≠ w → G.Adj v w := by
  obtain ⟨w, hw⟩ := h.onto s.last
  refine ⟨w, fun v hv => (h.adj v w).mpr ⟨hv, ?_⟩⟩
  rw [hw, max_eq_right (s.le_last _), s.last_odd]

theorem connected : G.Connected := by
  obtain ⟨w, hw⟩ := h.universal
  have : Nonempty V := ⟨w⟩
  have aux (v : V) : G.Reachable v w := by
    by_cases hv : v = w
    · rw [hv]
    · exact (hw v hv).reachable
  exact ⟨fun u v => (aux u).trans (aux v).symm⟩

theorem threshold : IsThreshold G := by
  let e := (Fintype.equivFin V).symm
  let f := cell ∘ e
  let p := (Tuple.sort f).trans e
  have hm : Monotone (cell ∘ p) := Tuple.monotone_sort f
  let b (i : ℕ) := if hi : 0 < i ∧ i < Fintype.card V then
      decide ((cell (p ⟨i, hi.2⟩)).val % 2 = 1) else false
  refine ⟨_, p, b, by simp [b], ?_⟩
  intro i j hij
  have hj : 0 < j.val ∧ j.val < Fintype.card V := ⟨by omega, j.isLt⟩
  rw [h.adj, max_eq_right (show cell (p i) ≤ cell (p j) from hm hij.le)]
  simp [b, hj, p.injective.ne hij.ne]

theorem distance [DecidableEq V] (u v : V) :
    distanceMatrix G u v = if u = v then 0 else cellWeight (max (cell u) (cell v)) := by
  classical
  by_cases huv : u = v
  · subst v
    simp
  rw [ite_eq_right huv]
  change (G.dist u v : ℝ) = _
  unfold cellWeight
  split
  next hb => rw [dist_eq_one_iff_adj.mpr ((h.adj u v).mpr ⟨huv, hb⟩)]; norm_num
  next hb =>
    have hna : ¬G.Adj u v := fun ha => hb ((h.adj u v).mp ha).2
    obtain ⟨w, hw⟩ := h.universal
    have hu : u ≠ w := fun hu => hna (hu.symm ▸ (hw v (hu ▸ Ne.symm huv)).symm)
    have hv : v ≠ w := fun hv => hna (hv.symm ▸ hw u (hv ▸ huv))
    rw [distance_two huv hna (hw u hu) (hw v hv)]
    norm_num

end Realizes

/-- Canonical graph, with vertices labeled by cell and within-cell position. -/
abbrev Vertex := Σ i : s.Cell, Fin (s.size i)

def graph : SimpleGraph s.Vertex where
  Adj u v := u ≠ v ∧ (max u.1 v.1).val % 2 = 1
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [max_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem realizes_graph : s.Realizes s.graph Sigma.fst where
  sizes i := by
    rw [Finset.card_filter, Fintype.sum_sigma]
    rw [sum_eq_single_of_mem i (mem_univ _) ?_]
    · simp
    · intro j _ hj
      simp [hj]
  adj _ _ := Iff.rfl

end Signature
end ThresholdDistance
