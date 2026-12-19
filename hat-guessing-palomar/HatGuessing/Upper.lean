module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-!
# An adversary with equal endpoint colours

Use injections from k+1 slots into the palette. If q exceeds 2k+2, there
are at least k+3 replacements for the colour at any one slot. A winning
strategy would embed k+3 copies of the assignments into k+2 copies.
-/

@[expose] public section

namespace HatMatching

open Finset

variable {k q : ℕ}

/-- Slots of the adversary. Vertices 0 and 1 share slot 0. -/
def slot (v : Fin (k+2)) : Fin (k+1) := ⟨v.val - 1, by omega⟩

theorem slot_ne {u v : Fin (k+2)} (h : u ≠ v ∧ u.val + v.val ≠ 1) :
    slot u ≠ slot v := by
  simp only [slot, ne_eq, Fin.ext_iff] at *
  omega

/-- Keeping the other k slots fixed, index k+3 distinct legal assignments. -/
theorem replacements (hq : 2*k + 2 < q) (c : Fin (k+1) ↪ Fin q) (i : Fin (k+1)) :
    ∃ f : Fin (k+3) ↪ (Fin (k+1) ↪ Fin q), ∀ t j, j ≠ i → f t j = c j := by
  let allowed := ((univ.erase i).map c)ᶜ
  have hn : Fintype.card (Fin (k+3)) ≤ allowed.card := by
    unfold allowed
    rw [Fintype.card_fin, card_compl, card_map,
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨g, hg⟩ := Function.Embedding.exists_of_card_le_finset hn
  have avoid (t : Fin (k+3)) (j : Fin (k+1)) (h : j ≠ i) : g t ≠ c j := by
    intro he
    have hm : g t ∈ allowed := hg (Set.mem_range_self t)
    exact (mem_compl.mp hm) (mem_map.mpr ⟨j, mem_erase.mpr ⟨h, mem_univ j⟩, he.symm⟩)
  let f (t : Fin (k+3)) (j : Fin (k+1)) := if j = i then g t else c j
  have inj (t : Fin (k+3)) : Function.Injective (f t) := by
    intro a b he
    by_cases ha : a = i <;> by_cases hb : b = i
    · exact ha.trans hb.symm
    · exact False.elim (avoid t b hb (by simpa [f, ha, hb] using he))
    · exact False.elim (avoid t a ha (by simpa [f, ha, hb] using he.symm))
    · exact c.injective (by simpa [f, ha, hb] using he)
  let e (t : Fin (k+3)) : Fin (k+1) ↪ Fin q := ⟨f t, inj t⟩
  have ei : Function.Injective e := by
    intro t u he
    have he' : f t i = f u i := congrArg (fun m : Fin (k+1) ↪ Fin q => m i) he
    exact g.injective (by simpa [f] using he')
  refine ⟨⟨e, ei⟩, ?_⟩
  intro t j hj
  change f t j = c j
  simp [f, hj]

/-- Recover the original assignment from the winning vertex and the other slots. -/
theorem recover {G : SimpleGraph (Fin (k+2))}
    (adj : ∀ u v, G.Adj u v ↔ u ≠ v ∧ u.val + v.val ≠ 1)
    (s : (v : Fin (k+2)) → (G.neighborSet v → Fin q) → Fin q)
    {v : Fin (k+2)} {c c' : Fin (k+1) ↪ Fin q}
    (hc : s v (fun j => c (slot j)) = c (slot v))
    (hc' : s v (fun j => c' (slot j)) = c' (slot v))
    (same : ∀ j, j ≠ slot v → c j = c' j) : c = c' := by
  apply Function.Embedding.ext
  intro j
  by_cases hj : j = slot v
  · rw [hj, ← hc, ← hc']
    congr 1
    funext u
    exact same _ (Ne.symm (slot_ne ((adj _ _).mp u.property)))
  · exact same j hj

theorem upper {G : SimpleGraph (Fin (k+2))}
    (adj : ∀ u v, G.Adj u v ↔ u ≠ v ∧ u.val + v.val ≠ 1)
    (s : (v : Fin (k+2)) → (G.neighborSet v → Fin q) → Fin q)
    (win : ∀ c : Fin (k+2) → Fin q, (∀ u v, G.Adj u v → c u ≠ c v) →
      ∃ v, s v (fun j => c j) = c v) : q ≤ 2*k + 2 := by
  classical
  by_contra! hq
  let E := Fin (k+1) ↪ Fin q
  have : Nonempty E := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin, Fintype.card_fin]; omega)
  have pick (c : E) : ∃ v, s v (fun j => c (slot j)) = c (slot v) :=
    win (fun j => c (slot j)) fun u v h => c.injective.ne (slot_ne ((adj u v).mp h))
  let winner (c : E) := (pick c).choose
  let change (c : E) := (replacements hq c (slot (winner c))).choose
  have keep (c : E) (t : Fin (k+3)) (j : Fin (k+1)) (hj : j ≠ slot (winner c)) :
      change c t j = c j := (replacements hq c (slot (winner c))).choose_spec t j hj
  let send (p : E × Fin (k+3)) : E × Fin (k+2) := (change p.1 p.2, winner p.1)
  have hinj : Function.Injective send := by
    rintro ⟨c, t⟩ ⟨c', t'⟩ e
    have hwin : winner c = winner c' := congrArg Prod.snd e
    have he : change c t = change c' t' := congrArg Prod.fst e
    have hc : c = c' := by
      refine recover adj s (v := winner c) (pick c).choose_spec
        (by rw [hwin]; exact (pick c').choose_spec) ?_
      intro j hj
      rw [← keep c t j hj, ← keep c' t' j (by rw [← hwin]; exact hj), he]
    subst c'
    exact Prod.ext rfl ((change c).injective he)
  have bound := Fintype.card_le_of_injective send hinj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at bound
  have bad := Nat.le_of_mul_le_mul_left bound (Fintype.card_pos (α := E))
  omega

end HatMatching
