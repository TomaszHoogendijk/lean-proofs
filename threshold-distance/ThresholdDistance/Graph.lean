import ThresholdDistance.Prefix
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Problem 8.4 for finite simple graphs

A threshold order is an enumeration in which each new vertex is adjacent
to all or to none of its predecessors. The initial bit is zero by convention.
We use the ordinary shortest-path distance of Mathlib's `SimpleGraph`.
-/
noncomputable section
namespace ThresholdDistance

open SimpleGraph Matrix
variable {V : Type*} {n : ℕ}

def CreationOrder (G : SimpleGraph V) (e : Fin n ≃ V) (b : ℕ → Bool) : Prop :=
  b 0 = false ∧ ∀ i j : Fin n, i < j → (G.Adj (e i) (e j) ↔ b j.val = true)

def IsThreshold (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (e : Fin n ≃ V) (b : ℕ → Bool), CreationOrder G e b

/-- Distance matrix in the original vertex labels. -/
def distanceMatrix (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.of fun u v => (G.dist u v : ℝ)

theorem distance_hermitian (G : SimpleGraph V) : (distanceMatrix G).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro u v
  simp [distanceMatrix, dist_comm (u := v) (v := u)]

@[simp] theorem distance_diag (G : SimpleGraph V) (v : V) : distanceMatrix G v v = 0 := by
  simp [distanceMatrix]

theorem distance_two {G : SimpleGraph V} {u v w : V} (hne : u ≠ v)
    (hna : ¬G.Adj u v) (hu : G.Adj u w) (hv : G.Adj v w) : G.dist u v = 2 := by
  have he : G.edist u v = 2 :=
    edist_eq_two_iff.mpr ⟨hne, hna, w, (G.mem_commonNeighbors).mpr ⟨hu, hv⟩⟩
  unfold SimpleGraph.dist
  rw [he]
  rfl

/-- Connectedness forces the last creation bit to be one for n ≥ 2. -/
theorem CreationOrder.last_true {G : SimpleGraph V} {e : Fin n ≃ V} {b : ℕ → Bool}
    (ho : CreationOrder G e b) (hc : G.Connected) (hn : 2 ≤ n) : b (n-1) = true := by
  let k : Fin n := ⟨n-1, by omega⟩
  let i : Fin n := ⟨0, by omega⟩
  have hk : k.val = n-1 := rfl
  have hi : i.val = 0 := rfl
  have : Nontrivial V := ⟨e i, e k, e.injective.ne (by omega)⟩
  obtain ⟨v, hv⟩ := hc.preconnected.exists_adj_of_nontrivial (e k)
  obtain ⟨l, rfl⟩ := e.surjective v
  have hlk : l < k := by
    have h : l ≠ k := fun he => hv.ne (congrArg e he.symm)
    omega
  exact (ho.2 l k hlk).mp hv.symm

/-- Equation (2.1), derived from the adjacency rule and connectedness. -/
theorem CreationOrder.distance {G : SimpleGraph V} {e : Fin n ≃ V} {b : ℕ → Bool}
    (ho : CreationOrder G e b) (hc : G.Connected) {i j : Fin n} (hij : i < j) :
    distanceMatrix G (e i) (e j) = if b j.val then 1 else 2 := by
  change (G.dist (e i) (e j) : ℝ) = _
  split
  next hb => rw [dist_eq_one_iff_adj.mpr ((ho.2 i j hij).mpr hb)]; norm_num
  next hb =>
    have hne : e i ≠ e j := e.injective.ne hij.ne
    let k : Fin n := ⟨n-1, by omega⟩
    have hkval : k.val = n-1 := rfl
    have hk : b k.val = true := ho.last_true hc (by omega)
    have hjk : j < k := by
      have h : j ≠ k := fun he => hb (he.symm ▸ hk)
      omega
    have hna : ¬G.Adj (e i) (e j) := fun h => hb ((ho.2 i j hij).mp h)
    rw [distance_two hne hna ((ho.2 i k (hij.trans hjk)).mpr hk) ((ho.2 j k hjk).mpr hk)]
    norm_num

variable [Fintype V] [DecidableEq V]

/-- Number of strictly positive distance eigenvalues with multiplicity. -/
def distanceIndex (G : SimpleGraph V) : ℕ := iPlus (distanceMatrix G) (distance_hermitian G)

/-- **Problem 8.4 of Schmidt and Tura.** The proof includes the one-vertex graph. -/
theorem problem_8_4 (G : SimpleGraph V) (hc : G.Connected) (ht : IsThreshold G) :
    distanceIndex G ≤ (Fintype.card V + 4) / 6 := by
  obtain ⟨n, e, b, ho⟩ := ht
  have hn : Fintype.card V = n := by simpa using Fintype.card_congr e.symm
  rw [hn]
  apply iPlus_le (distance_hermitian G)
  exact Prefix.upper _ (distance_hermitian G) e (fun j => if b j then 1 else 2)
    (fun j => by split <;> norm_num) (distance_diag G) (fun _ _ hij => ho.distance hc hij)

end ThresholdDistance
