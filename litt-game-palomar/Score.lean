module

public import TriWords
public import Shape

@[expose] public section

/-!
Lead as a sum over proper borders, indexed by the distance to twice the
word length. Extending the words promotes the old complete words into the
new longest proper border.
-/
namespace Litt
open Finset
noncomputable section

def bs (A : List (Fin 3)) : Finset ℕ := by
  classical
  exact (range A.length).filter (borderAt A)

def gap (p : Fin 3 → ℝ) (A B : List (Fin 3)) : ℝ :=
  1 / wordProb p A - 1 / wordProb p B

def score (p : Fin 3 → ℝ) (A B : List (Fin 3)) (t : ℕ) : ℝ :=
  ∑ k ∈ bs A, ((k + 1 - t : ℕ) : ℝ) * gap p (A.take k) (B.take k)

def full (p : Fin 3 → ℝ) (A B : List (Fin 3)) (t : ℕ) : ℝ :=
  score p A B t + ((A.length + 1 - t : ℕ) : ℝ) * gap p A B

@[simp] theorem mem_bs {A : List (Fin 3)} {k : ℕ} : k ∈ bs A ↔ borderAt A k := by
  classical
  rw [bs, mem_filter, mem_range]
  exact ⟨And.right, fun h => ⟨h.2.1,h⟩⟩

theorem full_top (p : Fin 3 → ℝ) (A B : List (Fin 3)) :
    full p A B A.length = gap p A B := by
  have zero : score p A B A.length = 0 := by
    refine sum_eq_zero ?_
    intro k hk
    have := (mem_bs.mp hk).2.1
    rw [show k + 1 - A.length = 0 by omega, Nat.cast_zero, zero_mul]
  simp [full, zero]

theorem score_extend {A B X Y : List (Fin 3)} (p : Fin 3 → ℝ)
    (h : PairOK A B) (_long : 2*A.length < X.length) (ha : A <+: X) (hb : B <+: Y)
    (bx : ∀ k, borderAt X k ↔ k = A.length ∨ borderAt A k) (t : ℕ) :
    score p X Y t = full p A B t := by
  have borders : bs X = insert A.length (bs A) := by
    ext k
    rw [mem_insert, mem_bs, mem_bs, bx]
  have excl : A.length ∉ bs A := fun u => (lt_irrefl A.length) (mem_bs.mp u).2.1
  have pa : X.take A.length = A := (List.prefix_iff_eq_take.mp ha).symm
  have pb : Y.take A.length = B := by rw [h.len, ← List.prefix_iff_eq_take.mp hb]
  rw [full, score, borders, sum_insert excl, pa, pb, add_comm]
  congr 1
  refine sum_congr rfl ?_
  intro k hk
  have small := (mem_bs.mp hk).2.1
  rw [prefix_cut ha small.le, prefix_cut hb (h.len ▸ small.le)]

theorem score_identity {p : Fin 3 → ℝ} {A B : List (Fin 3)}
    (hp : IsLaw p) (h : PairOK A B) (a : Short A) (b : Short B)
    (bsame : ∀ k, borderAt A k ↔ borderAt B k)
    (eq : wordProb p A = wordProb p B) {t : ℕ} (ht : 0 < t) (ht' : t ≤ 2*A.length) :
    lead p A B (2*A.length-t) / (wordProb p A)^2 = score p A B t := by
  rw [lead, early_lead hp a b h.len h.sep h.revsep eq (same_shifts h.len bsame) (by omega), score]
  refine sum_bij' (fun j _ => A.length - j) (fun k _ => A.length - k) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have le := (mem_range.mp (mem_filter.mp hj).1).le
    exact mem_bs.mpr ((shift_border A le).mp hj)
  · intro k hk
    have v := mem_bs.mp hk
    exact (shift_border A (Nat.sub_le A.length k)).mpr (by rwa [Nat.sub_sub_self v.2.1.le])
  · intro j hj
    exact Nat.sub_sub_self (mem_range.mp (mem_filter.mp hj).1).le
  · intro k hk
    exact Nat.sub_sub_self (mem_bs.mp hk).2.1.le
  · intro j hj
    rw [show 2*A.length-t+(A.length-j)+1-2*A.length = A.length-j+1-t by omega]
    rfl

theorem score_count {p : Fin 3 → ℝ} {A B : List (Fin 3)}
    (hp : IsLaw p) (h : PairOK A B) (a : Short A) (b : Short B)
    (bsame : ∀ k, borderAt A k ↔ borderAt B k)
    (eq : wordProb p A = wordProb p B) (T : Finset ℕ)
    (cond : ∀ t ∈ T, 0<t ∧ t≤A.length ∧ score p A B t * score p A B (t+1) < 0) :
    T.card ≤ (changes p A B).card := by
  apply card_le_card_of_injOn (fun t => 2*A.length-t)
  · intro t hT
    obtain ⟨pos, le, fl⟩ := cond t hT
    rw [← score_identity hp h a b bsame eq pos (by omega),
        ← score_identity hp h a b bsame eq (Nat.succ_pos t) (by omega), mul_comm,
        div_mul_div_comm, show 2*A.length-(t+1) = 2*A.length-t-1 by omega] at fl
    have den := pow_pos (prob_pos hp A) 2
    change 2*A.length-t ∈ changes p A B
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,?_⟩
    simpa only [zero_mul] using (div_lt_iff₀ (mul_pos den den)).mp fl
  · intro i hi j hj e
    change 2*A.length-i = 2*A.length-j at e
    have := (cond i hi).2.1
    have := (cond j hj).2.1
    omega

end
end Litt
