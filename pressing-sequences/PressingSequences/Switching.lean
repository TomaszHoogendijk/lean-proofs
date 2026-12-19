import PressingSequences.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Ring

/-!
# Switching vertex signs

A single choice of signs relates the two matrices throughout every run.
Only the construction of these signs uses acyclicity.
-/

namespace Pressing

variable {V : Type*} {d : V → ZMod 3}

/-- Entrywise form of diagonal switching. -/
def switch (d : V → ZMod 3) (G : Coloring V) : Coloring V :=
  Matrix.of fun x y => d x * d y * G x y

theorem switch_apply (d : V → ZMod 3) (G : Coloring V) (x y : V) :
    switch d G x y = d x * d y * G x y := rfl

theorem switch_eq_diagonal [Fintype V] [DecidableEq V] (d : V → ZMod 3) (G : Coloring V) :
    switch d G = Matrix.diagonal d * G * Matrix.diagonal d := by
  ext x y
  rw [switch_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

theorem switch_diag (hd : ∀ x, d x ^ 2 = 1) (G : Coloring V) (x : V) :
    switch d G x x = G x x := by
  rw [switch_apply, ← sq, hd, one_mul]

theorem switch_switch (hd : ∀ x, d x ^ 2 = 1) (G : Coloring V) :
    switch d (switch d G) = G := by
  ext x y
  rw [switch_apply, switch_apply, ← mul_assoc, ← sq, mul_pow, hd, hd, one_mul, one_mul]

theorem switch_zero (d : V → ZMod 3) : switch d 0 = 0 := by
  ext x y
  simp [switch_apply]

theorem switch_eq_zero_iff (hd : ∀ x, d x ^ 2 = 1) (G : Coloring V) :
    switch d G = 0 ↔ G = 0 := by
  constructor
  · intro h
    simpa only [switch_switch hd, switch_zero] using congrArg (switch d) h
  · rintro rfl
    exact switch_zero d

theorem positive_switch (hd : ∀ x, d x ^ 2 = 1) (G : Coloring V) (v : V) :
    Positive (switch d G) v ↔ Positive G v := by
  rw [positive_iff, switch_diag hd, positive_iff]

/-- The two factors of the pivot sign cancel in the correction term. -/
theorem press_switch (hd : ∀ x, d x ^ 2 = 1) (G : Coloring V) (v : V) :
    press (switch d G) v = switch d (press G v) := by
  ext x y
  rw [press_apply, switch_diag hd, switch_apply, switch_apply, switch_apply, switch_apply,
    press_apply]
  have h : d x * d v * G x v * (d y * d v * G y v) =
      d x * d y * (G x v * G y v) := by
    calc
      _ = d x * d y * (G x v * G y v) * d v ^ 2 := by ring
      _ = _ := by rw [hd, mul_one]
  rw [h, mul_sub, mul_div_assoc]

theorem run_switch (hd : ∀ x, d x ^ 2 = 1) (G : Coloring V) (vs : List V) :
    run (switch d G) vs = switch d (run G vs) := by
  induction vs generalizing G with
  | nil => rfl
  | cons v vs ih =>
    change run (press (switch d G) v) vs = switch d (run (press G v) vs)
    rw [press_switch hd, ih]

theorem legal_switch (hd : ∀ x, d x ^ 2 = 1) (G : Coloring V) (vs : List V) :
    Legal (switch d G) vs ↔ Legal G vs := by
  induction vs generalizing G with
  | nil => rfl
  | cons v vs ih =>
    rw [Legal, Legal, positive_switch hd, press_switch hd, ih]

theorem successful_switch (hd : ∀ x, d x ^ 2 = 1) (G : Coloring V) (vs : List V) :
    Successful (switch d G) vs ↔ Successful G vs := by
  rw [Successful, Successful, legal_switch hd, run_switch hd, switch_eq_zero_iff hd]

open SimpleGraph

/-- On a forest, every symmetric edge labeling by signs factors into vertex signs.

Delete an edge `uv`, solve on the smaller forest, then rescale all signs in the
component of `u` by one common sign. No surviving edge crosses this cut. -/
theorem exists_vertex_signs [Finite V] (Γ : SimpleGraph V) (h : Γ.IsAcyclic)
    (r : V → V → ZMod 3) (hs : ∀ x y, r y x = r x y)
    (hr : ∀ ⦃x y⦄, Γ.Adj x y → r x y ^ 2 = 1) :
    ∃ d : V → ZMod 3, (∀ x, d x ^ 2 = 1) ∧ ∀ ⦃x y⦄, Γ.Adj x y → d x * d y = r x y := by
  classical
  induction Γ using WellFoundedLT.induction with
  | ind Γ ih =>
    by_cases hasEdge : ∃ u v, Γ.Adj u v
    · obtain ⟨u, v, huv⟩ := hasEdge
      let H := Γ.deleteEdges {s(u, v)}
      have sep : ¬ H.Reachable u v :=
        isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp h huv)
      have hlt : H < Γ :=
        lt_of_le_not_ge (deleteEdges_le _) (fun hle => sep (hle huv).reachable)
      obtain ⟨d, hd, he⟩ := ih H hlt (h.anti hlt.le) (fun _ _ hxy => hr (hlt.le hxy))
      let a := r u v * (d u * d v)
      have ha : a ^ 2 = 1 := by simp only [a, mul_pow, hr huv, hd, one_mul]
      let f := fun x => if H.Reachable u x then a else 1
      have hf (x) : f x ^ 2 = 1 := by
        dsimp [f]
        split
        · exact ha
        · exact one_pow _
      have huv' : f u * d u * (f v * d v) = r u v := by
        simp only [f, (Reachable.rfl : H.Reachable u u), sep, ↓reduceIte, one_mul]
        calc
          _ = r u v * (d u ^ 2 * d v ^ 2) := by dsimp [a]; ring
          _ = _ := by rw [hd, hd, one_mul, mul_one]
      refine ⟨fun x => f x * d x, fun x => by rw [mul_pow, hf, hd, one_mul], ?_⟩
      intro x y hxy
      change f x * d x * (f y * d y) = r x y
      by_cases eq : s(x, y) = s(u, v)
      · rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv'
        · rw [mul_comm, hs]
          exact huv'
      · have hxy' : H.Adj x y := deleteEdges_adj.mpr ⟨hxy, eq⟩
        have hiff : H.Reachable u x ↔ H.Reachable u y :=
          ⟨fun p => p.trans hxy'.reachable, fun p => p.trans hxy'.reachable.symm⟩
        have hsame : f x = f y := by simp only [f, hiff]
        rw [hsame, mul_mul_mul_comm, ← sq, hf, one_mul, he hxy']
    · exact ⟨fun _ => 1, fun _ => one_pow _, fun x y hxy => (hasEdge ⟨x, y, hxy⟩).elim⟩

/-- Two realizations of one vertex-colored forest differ only by a diagonal switch. -/
theorem exists_switch [Finite V] {Γ : SimpleGraph V} (h : Γ.IsAcyclic)
    {c : V → ZMod 3} {G G' : Coloring V} (hG : Realizes Γ c G) (hG' : Realizes Γ c G') :
    ∃ d : V → ZMod 3, (∀ x, d x ^ 2 = 1) ∧ G' = switch d G := by
  let r := fun x y => G' x y * G x y
  have hs (x y) : r y x = r x y := by
    dsimp [r]
    rw [hG.symm.apply x y, hG'.symm.apply x y]
  have hr : ∀ ⦃x y⦄, Γ.Adj x y → r x y ^ 2 = 1 := by
    intro x y hxy
    exact sq_of_ne_zero _ (mul_ne_zero ((hG'.support hxy.ne).mpr hxy)
      ((hG.support hxy.ne).mpr hxy))
  obtain ⟨d, hd, he⟩ := exists_vertex_signs Γ h r hs hr
  refine ⟨d, hd, ?_⟩
  ext x y
  by_cases hxy : x = y
  · subst y
    rw [switch_diag hd, hG.diag, hG'.diag]
  rw [switch_apply]
  by_cases hadj : Γ.Adj x y
  · have hsquare := sq_of_ne_zero _ ((hG.support hxy).mpr hadj)
    rw [he hadj]
    dsimp [r]
    rw [mul_assoc, ← sq, hsquare, mul_one]
  · have hz := not_ne_iff.mp (mt (hG.support hxy).mp hadj)
    have hz' := not_ne_iff.mp (mt (hG'.support hxy).mp hadj)
    rw [hz, hz', mul_zero]

/-- Matrix formulation of the switching theorem, with explicit signs. -/
theorem exists_diagonal_congruence [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} (h : Γ.IsAcyclic) {c : V → ZMod 3} {G G' : Coloring V}
    (hG : Realizes Γ c G) (hG' : Realizes Γ c G') :
    ∃ d : V → ZMod 3, (∀ x, d x = 1 ∨ d x = -1) ∧
      G' = Matrix.diagonal d * G * Matrix.diagonal d := by
  obtain ⟨d, hd, hswitch⟩ := exists_switch h hG hG'
  exact ⟨d, fun x => sq_eq_one_iff.mp (hd x), hswitch.trans (switch_eq_diagonal d G)⟩

/-- The forward implication for any finite vertex type. -/
theorem forest_edgeIndifferent [Finite V] (Γ : SimpleGraph V) (h : Γ.IsAcyclic) :
    EdgeIndifferent Γ := by
  intro c G G' hG hG'
  obtain ⟨d, hd, rfl⟩ := exists_switch h hG hG'
  exact Set.ext fun vs => (successful_switch hd G vs).symm

end Pressing
