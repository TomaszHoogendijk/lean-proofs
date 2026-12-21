module

public import Stability
public import Close

@[expose] public section

namespace Litt
open Filter Topology
noncomputable section

/-- At a rational crossing the new top gap vanishes. All older strict
inequalities therefore persist on a neighbourhood. Choose the side where
the new gap has the opposite sign from the previous top coefficient. -/
theorem add_flip {r : ℕ} {q : ℚ} (hq : (q : ℝ) ∈ Good r)
    {U : Set ℝ} (hu : U ∈ 𝓝 (q : ℝ)) : (U ∩ Good (r+1)).Nonempty := by
  obtain ⟨A,B,T,h,s,c,lo,f,ne⟩ := hq
  obtain ⟨X,Y,H,long,_,_,px,py,bx,by',u,v⟩ := extend h (q.den : ℤ) (-q.num)
  have len := h.min
  have same (k : ℕ) : borderAt X k ↔ borderAt Y k := by
    rw [bx,by',h.len,s]
  have F (x : ℝ) (t : ℕ) :
      full (tri x) X Y t =
      full (tri x) A B t + ((X.length+1-t : ℕ) : ℝ) * gap (tri x) X Y := by
    rw [full,score_extend _ h long px py bx]
  have en : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have affine (x : ℝ) :
      ((q.den : ℤ) : ℝ) * x + ((-q.num : ℤ) : ℝ) = (q.den : ℝ)*(x-(q : ℝ)) := by
    rw [Rat.cast_def,Int.cast_neg,Int.cast_natCast]
    field_simp
    ring
  have cross (x : ℝ) :
      (gap (tri x) X Y < 0 ↔ 0 < (q.den : ℝ)*(x-(q : ℝ))) ∧
      (0 < gap (tri x) X Y ↔ (q.den : ℝ)*(x-(q : ℝ)) < 0) ∧
      (gap (tri x) X Y = 0 ↔ (q.den : ℝ)*(x-(q : ℝ)) = 0) := by
    rw [← affine]
    exact gap_sign H.len u v x
  have vanish : gap (tri q) X Y = 0 := (cross q).2.2.mpr (by simp)
  have keep (t : ℕ) : full (tri q) X Y t = full (tri q) A B t := by
    rw [F,vanish,mul_zero,add_zero]
  have base : FlipsAt X Y T q := by
    intro t ht
    rw [keep,keep]
    exact f t ht
  have idx : A.length ∉ T := fun ht => (lt_irrefl _) (lo _ ht).2
  have top : full (tri q) X Y A.length ≠ 0 := by rw [keep,full_top]; exact ne
  have opposite : ∃ y ∈ U, FlipsAt X Y T y ∧
      full (tri y) X Y A.length * gap (tri y) X Y < 0 := by
    have stays : ∀ᶠ y in 𝓝 (q : ℝ), y ∈ U ∧ FlipsAt X Y T y :=
      Filter.Eventually.and hu (stable base)
    rcases lt_or_gt_of_ne top with neg|pos
    · have also : ∀ᶠ y in 𝓝 (q : ℝ), full (tri y) X Y A.length < 0 :=
        (full_cont X Y A.length).continuousAt.eventually_lt continuousAt_const neg
      obtain ⟨y,⟨⟨hy,hf⟩,hn⟩,lt⟩ := left_near (stays.and also)
      exact ⟨y,hy,hf,mul_neg_of_neg_of_pos hn
        ((cross y).2.1.mpr (mul_neg_of_pos_of_neg en (sub_neg.mpr lt)))⟩
    · have also : ∀ᶠ y in 𝓝 (q : ℝ), 0 < full (tri y) X Y A.length :=
        continuousAt_const.eventually_lt (full_cont X Y A.length).continuousAt pos
      obtain ⟨y,⟨⟨hy,hf⟩,hp⟩,lt⟩ := right_near (stays.and also)
      exact ⟨y,hy,hf,mul_neg_of_pos_of_neg hp
        ((cross y).1.mpr (mul_pos en (sub_pos.mpr lt)))⟩
  obtain ⟨y,hy,hf,opp⟩ := opposite
  have gn : gap (tri y) X Y ≠ 0 := by
    intro z
    rw [z,mul_zero] at opp
    exact (lt_irrefl _) opp
  refine ⟨y,hy,X,Y,insert A.length T,H,same,by rw [Finset.card_insert_of_notMem idx,c],?_,?_,gn⟩
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · omega
    · have := lo t ht
      omega
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · have old : full (tri y) A B (A.length+1) = 0 := by
        unfold full score
        rw [Finset.sum_eq_zero, Nat.sub_self, Nat.cast_zero,zero_mul,add_zero]
        intro k hk
        have := (mem_bs.mp hk).2.1
        rw [show k+1-(A.length+1) = 0 by omega, Nat.cast_zero,zero_mul]
      have positive : (0 : ℝ) < ((X.length + 1 - (A.length+1) : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < X.length + 1 - (A.length+1) by omega)
      rw [F y (A.length+1),old,zero_add,mul_left_comm]
      exact mul_neg_of_pos_of_neg positive opp
    · exact hf t ht

theorem dense_good (r : ℕ) : Dense (Good r) := by
  induction r with
  | zero => exact dense_zero
  | succ r ih =>
    rw [dense_iff_inter_open]
    intro U ho hn
    have non := dense_iff_inter_open.mp ih U ho hn
    have rat : Dense (Set.range (fun q : ℚ => (q : ℝ))) := Rat.denseRange_cast
    obtain ⟨_,⟨hu,hg⟩,q,rfl⟩ := dense_iff_inter_open.mp rat _ (ho.inter (open_good r)) non
    exact add_flip hg (ho.mem_nhds hu)

end
end Litt
