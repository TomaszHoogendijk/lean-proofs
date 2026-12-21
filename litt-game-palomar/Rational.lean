module

public import Shape
public import Law

@[expose] public section

namespace Litt
open Finset
noncomputable section

def Wins {α : Type*} [DecidableEq α] [Fintype α] (p : α → ℝ)
    (A B : List α) (l r : ℕ) : Prop :=
  IsLaw p ∧ A.length = l ∧ B.length = l ∧ A ≠ B ∧
  wordProb p A = wordProb p B ∧
  (∃ j, 1 ≤ j ∧ j < A.length ∧ selfOverlap p A j ≠ selfOverlap p B j) ∧
  r ≤ (changes p A B).card

theorem symb_fresh (m : ℕ) (b : Bool) :
    ∀ i ≤ m, ∀ j < i, symb m b j ≠ symb m b i := by
  intro i hi j hj
  simp [symb,Nat.mod_eq_of_lt (by omega : j < m+1),Nat.mod_eq_of_lt (by omega : i < m+1),
        Fin.ext_iff,ne_of_lt hj]

theorem rational_padded (m : ℕ) (hm : 1 ≤ m) (pad : ℕ) :
    ∃ (q : Letters m → ℚ) (A B : List (Letters m)),
      Wins (fun a => (q a : ℝ)) A B (2^(m+1)-1+pad) (m-1) := by
  let f := symb m false
  let g := symb m true
  let t : List (Letters m) := List.replicate pad none
  let A := padded f m t
  let B := padded g m t
  have x : ∀ i, f i ∉ t := by simp [t,f,symb]
  have y : ∀ i, g i ∉ t := by simp [t,g,symb]
  have xf := symb_fresh m false
  have yg := symb_fresh m true
  have a : Short A := grow_short (by intro ha; exact (List.mem_append.mp ha).elim (x m) (zimin_fresh xf))
  have b : Short B := grow_short (by intro hb; exact (List.mem_append.mp hb).elim (y m) (zimin_fresh yg))
  have eA : A.length = 2^(m+1)-1+pad := by
    have := padded_len f m t
    have et : t.length = pad := List.length_replicate
    have h : 0 < (2:ℕ)^(m+1) := pow_pos (by decide) _
    unfold A
    omega
  have e : A.length = B.length := by
    have := padded_len f m t
    have := padded_len g m t
    unfold A B
    omega
  have sep : Separate A B := padded_sep hm (y 0) (by simp [f,g,symb])
  have sep' : Separate B A := padded_sep hm (x 0) (by simp [f,g,symb])
  have same : shifts A = shifts B := same_shifts e (fun k =>
    (padded_borders xf (x m) k).trans (padded_borders yg (y m) k).symm)
  have card : m ≤ (shifts A).card := padded_card xf (x m)
  obtain ⟨d,alt,_⟩ := prescribe (shifts A) (fun _ hj => (mem_filter.mp hj).2.1)
  let delta := fun i => if i ≤ m then d (A.length-(2^i-1)) else 0
  obtain ⟨q,hp,hq⟩ := zimin_law m delta (by simp [delta])
  let p := fun a => (q a : ℝ)
  have eq : wordProb p A = wordProb p B := by
    have hl := hq (m+1) (by omega) le_rfl
    simp only [delta, Nat.not_succ_le_self, ite_false, Int.cast_zero,sub_eq_zero,one_div,
      inv_inj] at hl
    unfold A B
    rw [padded_mass,padded_mass]
    exact congrArg (· * wordProb p t) hl
  have real : realizes p A B d := by
    intro j hj
    have hjl := mem_range.mp (mem_filter.mp hj).1
    obtain ⟨i,hi,him,hk⟩ := (padded_borders xf (x m) _).mp ((shift_border A hjl.le).mp hj)
    rw [show A.take (A.length-j) = zimin f i from padded_take f t him hk,
        show B.take (A.length-j) = zimin g i from padded_take g t him hk]
    have hj' : A.length-(2^i-1) = j := by omega
    have hh := hq i hi (by omega)
    rw [show delta i = d j by simp [delta,him,hj']] at hh
    exact hh
  have ov := distinctOverlap hp e eq same real alt (card_pos.mp (by omega))
  have ne : A ≠ B := by
    obtain ⟨j,_,_,h⟩ := ov
    exact fun h' => h (by rw [h'])
  exact ⟨q,A,B,hp,eA,e.symm.trans eA,ne,eq,ov,
    le_trans (Nat.sub_le_sub_right card 1) (strict_count hp a b e sep sep' eq same real alt)⟩

end
end Litt
