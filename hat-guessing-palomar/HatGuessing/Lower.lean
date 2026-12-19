module

public import HatGuessing.Matching
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fintype.Basic

/-!
# Realizing the set strategy on labelled vertices

Extend a local view by a default colour at invisible vertices. Only visible
entries affect the player's answer. This also defines the strategy on views
that cannot come from a proper colouring.
-/

@[expose] public section

namespace HatMatching

open Finset

variable {k q : ℕ} {G : SimpleGraph (Fin (k+2))}

/-- The clique consists of vertices 2 through k+1. -/
def core (i : Fin k) : Fin (k+2) := ⟨i.val + 2, by omega⟩

theorem core_injective : Function.Injective (@core k) := by
  intro i j h
  simp [core] at h
  exact Fin.ext h

def hats (c : Fin (k+2) → Fin q) : Finset (Fin q) :=
  univ.image (fun i => c (core i))

def otherHats (v : Fin (k+2)) (c : Fin (k+2) → Fin q) : Finset (Fin q) :=
  (univ.filter (fun i => core i ≠ v)).image (fun i => c (core i))

noncomputable def extendView (d : Fin q) (v : Fin (k+2))
    (view : G.neighborSet v → Fin q) (u : Fin (k+2)) : Fin q := by
  classical
  exact if h : G.Adj v u then view ⟨u, h⟩ else d

theorem extendView_eq (d : Fin q) (c : Fin (k+2) → Fin q) {u v : Fin (k+2)}
    (h : G.Adj v u) : extendView (G := G) d v (fun j => c j) u = c u := by
  simp [extendView, h]

variable (adj : ∀ u v, G.Adj u v ↔ u ≠ v ∧ u.val + v.val ≠ 1)

include adj in
theorem see_core (v : Fin (k+2)) (i : Fin k) (h : core i ≠ v) : G.Adj v (core i) := by
  rw [adj]
  exact ⟨Ne.symm h, by simp [core]; omega⟩

include adj in
theorem endpoints_see (d : Fin q) (c : Fin (k+2) → Fin q) (v : Fin (k+2)) (hv : v.val < 2) :
    hats (extendView (G := G) d v (fun j => c j)) = hats c := by
  apply Finset.image_congr
  intro i _
  exact extendView_eq d c (see_core adj v i (by simp [core, Fin.ext_iff]; omega))

include adj in
theorem clique_sees (d : Fin q) (c : Fin (k+2) → Fin q)
    (proper : ∀ u v, G.Adj u v → c u ≠ c v) (i : Fin k) :
    otherHats (core i) (extendView (G := G) d (core i) (fun j => c j)) =
      (hats c).erase (c (core i)) := by
  have he : otherHats (core i) (extendView (G := G) d (core i) (fun j => c j)) =
      otherHats (core i) c := by
    apply Finset.image_congr
    intro j hj
    exact extendView_eq d c (see_core adj (core i) j (mem_filter.mp hj).2)
  rw [he]
  ext a
  simp only [otherHats, hats, mem_image, mem_filter, mem_univ, true_and, mem_erase]
  constructor
  · rintro ⟨j, hji, rfl⟩
    exact ⟨proper _ _ (see_core adj _ _ (Ne.symm hji)), j, rfl⟩
  · rintro ⟨hne, j, rfl⟩
    exact ⟨j, fun heq => hne (congrArg c heq), rfl⟩

include adj in
theorem lower (hk : 0 < k) :
    ∃ s : (v : Fin (k+2)) → (G.neighborSet v → Fin (2*k+2)) → Fin (2*k+2),
      ∀ c : Fin (k+2) → Fin (2*k+2), (∀ u v, G.Adj u v → c u ≠ c v) →
        ∃ v, s v (fun j => c j) = c v := by
  let d : Fin (2*k+2) := 0
  obtain ⟨f, g, win⟩ := set_strategy d (List.nodup_finRange (2*k+2))
    (fun c => List.mem_finRange c) List.length_finRange hk
  let s := fun (v : Fin (k+2)) (view : G.neighborSet v → Fin (2*k+2)) =>
    let t := extendView (G := G) d v view
    if v = 0 then (f (hats t)).1
    else if v = 1 then (f (hats t)).2
    else g (t 0) (t 1) (otherHats v t)
  refine ⟨s, ?_⟩
  intro c proper
  have inj : Function.Injective (fun i => c (core i)) := by
    intro i j e
    by_contra hn
    exact proper _ _ (see_core adj (core i) j (fun h => hn (core_injective h.symm))) e
  have size : (hats c).card = k := by
    rw [hats, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  have avoid (v : Fin (k+2)) (hv : v.val < 2) : c v ∉ hats c := by
    intro hm
    obtain ⟨i, _, e⟩ := mem_image.mp hm
    exact proper _ _ (see_core adj v i (by simp [core, Fin.ext_iff]; omega)) e.symm
  rcases win (c 0) (c 1) (hats c) size (avoid 0 (by simp)) (avoid 1 (by simp)) with
    h | h | ⟨a, ha, h⟩
  · refine ⟨0, ?_⟩
    simpa [s, endpoints_see adj d c 0 (by simp)] using h
  · refine ⟨1, ?_⟩
    simpa [s, endpoints_see adj d c 1 (by simp)] using h
  · obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    have hz : core i ≠ 0 := by simp [core, Fin.ext_iff]
    have ho : core i ≠ 1 := by simp [core, Fin.ext_iff]
    have h0 := extendView_eq d c (show G.Adj (core i) 0 from
      (see_core adj 0 i hz).symm)
    have h1 := extendView_eq d c (show G.Adj (core i) 1 from
      (see_core adj 1 i ho).symm)
    exact ⟨core i, by simpa [s, hz, ho, h0, h1, clique_sees adj d c proper i] using h⟩

end HatMatching
