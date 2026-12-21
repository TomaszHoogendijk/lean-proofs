module

public import Score
public import ExpLaw
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Instances.Rat

@[expose] public section

namespace Litt
open Filter Topology
noncomputable section

abbrev W3 := List (Fin 3)

theorem prob_cont (A : W3) : Continuous fun x => wordProb (tri x) A := by
  induction A with
  | nil => exact continuous_const
  | cons a w ih => exact (tri_cont a).mul ih

theorem gap_cont (A B : W3) : Continuous fun x => gap (tri x) A B := by
  have inv (w : W3) : Continuous fun x => 1 / wordProb (tri x) w :=
    continuous_const.div (prob_cont w) (fun x => (prob_pos (tri_law x) w).ne')
  exact (inv A).sub (inv B)

theorem full_cont (A B : W3) (t : ℕ) : Continuous fun x => full (tri x) A B t := by
  unfold full score
  refine Continuous.add ?_ (continuous_const.mul (gap_cont A B))
  exact continuous_finsetSum _ (fun k _ => continuous_const.mul (gap_cont _ _))

def FlipsAt (A B : W3) (T : Finset ℕ) (x : ℝ) : Prop :=
  ∀ t ∈ T, full (tri x) A B t * full (tri x) A B (t+1) < 0

def Good (r : ℕ) : Set ℝ :=
  {x | ∃ (A B : W3) (T : Finset ℕ),
    PairOK A B ∧ (∀ k, borderAt A k ↔ borderAt B k) ∧ T.card = r ∧
    (∀ t ∈ T, 0 < t ∧ t < A.length) ∧ FlipsAt A B T x ∧ gap (tri x) A B ≠ 0}

theorem stable {A B : W3} {T : Finset ℕ} {x : ℝ} (h : FlipsAt A B T x) :
    ∀ᶠ y in 𝓝 x, FlipsAt A B T y := by
  unfold FlipsAt
  rw [eventually_all_finset]
  intro t ht
  exact ((full_cont A B t).mul (full_cont A B (t+1))).continuousAt.eventually_lt
    continuousAt_const (h t ht)

theorem open_good (r : ℕ) : IsOpen (Good r) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨A,B,T,h,s,c,lo,f,ne⟩
  change ∀ᶠ y in 𝓝 x, y ∈ Good r
  filter_upwards [stable f,(gap_cont A B).continuousAt.eventually_ne ne] with y fy ny
  exact ⟨A,B,T,h,s,c,lo,fy,ny⟩

theorem right_near {x : ℝ} {P : ℝ → Prop} (p : ∀ᶠ y in 𝓝 x, P y) :
    ∃ y, P y ∧ x < y := by
  have q : ∀ᶠ y in 𝓝[>] x, P y := mem_nhdsWithin_of_mem_nhds p
  exact (q.and (show ∀ᶠ y in 𝓝[>] x, x < y from self_mem_nhdsWithin)).exists

theorem left_near {x : ℝ} {P : ℝ → Prop} (p : ∀ᶠ y in 𝓝 x, P y) :
    ∃ y, P y ∧ y < x := by
  have q : ∀ᶠ y in 𝓝[<] x, P y := mem_nhdsWithin_of_mem_nhds p
  exact (q.and (show ∀ᶠ y in 𝓝[<] x, y < x from self_mem_nhdsWithin)).exists

theorem dense_zero : Dense (Good 0) := by
  rw [dense_iff_inter_open]
  rintro U ho ⟨u,hu⟩
  obtain ⟨v,hv,hv'⟩ := right_near (P := fun y => y ∈ U) (ho.mem_nhds hu)
  obtain ⟨x,hx,hx'⟩ : ∃ x ∈ U, x ≠ (1:ℝ) := by
    by_cases h : u = 1
    · exact ⟨v,hv,by rw [← h]; exact hv'.ne'⟩
    · exact ⟨u,hu,h⟩
  refine ⟨x,hx,[0,0],[1,1],∅,seed_ok,?_,rfl,by simp,by simp [FlipsAt],?_⟩
  · intro k
    by_cases h : k = 1
    · subst k; simp [borderAt]
    · simp [borderAt]; omega
  · have e := (gap_sign (A := [0,0]) (B := [1,1]) (u := 2) (v := -2)
        rfl (by decide) (by decide) x).2.2
    exact fun h => hx' (by have a := e.mp h; norm_num at a; linarith)

end
end Litt
