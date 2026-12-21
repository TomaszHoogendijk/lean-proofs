module

public import LittPilot
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace Litt
open Finset
variable {α : Type*} [DecidableEq α] {A B : List α}

theorem shift_border (w : List α) {j : ℕ} (hj : j ≤ w.length) :
    j ∈ shifts w ↔ borderAt w (w.length-j) := by
  simp only [shifts, mem_filter, mem_range, borderAt, Nat.sub_sub_self hj]
  constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨by omega,by omega,c⟩

theorem same_shifts (e : A.length = B.length)
    (b : ∀ k, borderAt A k ↔ borderAt B k) : shifts A = shifts B := by
  ext j
  by_cases hj : j ≤ A.length
  · rw [shift_border A hj, shift_border B (e ▸ hj), b, e]
  · simp [shifts, show ¬j < A.length by omega, show ¬j < B.length by omega]

omit [DecidableEq α] in
theorem prefix_cut {u w : List α} (hu : u <+: w) {k : ℕ} (hk : k ≤ u.length) :
    w.take k = u.take k := by
  obtain ⟨v,rfl⟩ := hu
  exact List.take_append_of_le_length hk

omit [DecidableEq α] in
theorem zimin_prefix (f : ℕ → α) {i m : ℕ} (h : i ≤ m) :
    zimin f i <+: zimin f m := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih => exact ih.trans (List.prefix_append _ _)

def padded (f : ℕ → α) (m : ℕ) (t : List α) := grow (zimin f m) (f m) t

omit [DecidableEq α] in
theorem padded_len (f : ℕ → α) (m : ℕ) (t : List α) :
    (padded f m t).length + 1 = 2^(m+1) + t.length := by
  have := zimin_len f m
  rw [pow_succ]
  simp only [padded,grow,List.length_append,List.length_cons]
  omega

omit [DecidableEq α] in
theorem padded_take (f : ℕ → α) {m i k : ℕ} (t : List α)
    (h : i ≤ m) (e : k+1 = 2^i) : (padded f m t).take k = zimin f i := by
  have pre : zimin f i <+: padded f m t := (zimin_prefix f h).trans (List.prefix_append _ _)
  have he : k = (zimin f i).length := by have := zimin_len f i; omega
  rw [he,prefix_cut pre le_rfl, List.take_length]

omit [DecidableEq α] in
theorem padded_sep {f g : ℕ → α} {m : ℕ} (hm : 1 ≤ m) {t : List α}
    (pad : g 0 ∉ t) (disj : ∀ i, g 0 ≠ f i) : Separate (padded f m t) (padded g m t) := by
  intro j hj eq
  have first : (padded g m t).take 1 = [g 0] :=
    padded_take g t hm (by decide)
  have mem : g 0 ∈ (padded f m t).drop j := by
    rw [eq]
    apply List.mem_of_mem_take (i := 1)
    rw [List.take_take, min_eq_left (by omega), first]
    simp
  have nt : g 0 ∉ zimin f m := by
    intro hh
    obtain ⟨i,_,e⟩ := zimin_mem f hh
    exact disj i e.symm
  have := List.mem_of_mem_drop mem
  simp [padded,grow,nt,pad,disj] at this

omit [DecidableEq α] in
theorem padded_mass {p : α → ℝ} (f : ℕ → α) (m : ℕ) (t : List α) :
    wordProb p (padded f m t) = wordProb p (zimin f (m+1)) * wordProb p t := by
  simp [padded,grow,zimin,wordProb]
  ring

theorem padded_card {f : ℕ → α} {m : ℕ} {t : List α}
    (inj : ∀ i ≤ m, ∀ j < i, f j ≠ f i) (pad : f m ∉ t) :
    m ≤ (shifts (padded f m t)).card := by
  let A := padded f m t
  have hs : ∀ i ∈ range m, borderAt A (2^(i+1)-1) := by
    intro i hi
    have := mem_range.mp hi
    exact (padded_borders inj pad _).mpr ⟨i+1,by omega,by omega,
      Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))⟩
  have h := fun i hi => (hs i hi).2.1
  suffices (range m).card ≤ (shifts A).card by simpa using this
  apply card_le_card_of_injOn (fun i => A.length-(2^(i+1)-1))
  · intro i hi
    have e := h i hi
    change _ ∈ shifts A
    rw [shift_border A (Nat.sub_le _ _), Nat.sub_sub_self e.le]
    exact hs i hi
  · intro i hi j hj eq
    have ei := h i hi
    have ej := h j hj
    have pi := (hs i hi).1
    have pj := (hs j hj).1
    dsimp only at eq
    have he : (2:ℕ)^(i+1) = 2^(j+1) := by omega
    apply_fun Nat.log 2 at he
    rw [Nat.log_pow (by decide : 1 < 2),Nat.log_pow (by decide : 1 < 2)] at he
    omega

end Litt
