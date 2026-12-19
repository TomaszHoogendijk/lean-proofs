import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.NormNum

/-!
# Counterexamples to Conjecture 1 of Ma, Zhang and Du

*The minimum distance of double circulant cubic residue codes*, arXiv:2612.19877v2.
We follow §2.1 with the parameters (0, 1, 0, 0), N = 3 and q = 2.
Each witness gives an upper bound on the minimum distance by exhibiting one
nonzero codeword. The proof at 37 is independent of the second example at 61.
-/

open scoped Matrix

namespace CubicResidue

/-- The nonzero cubes modulo p, computed using representatives 0 through p − 1. -/
def H (p : ℕ) : Finset (ZMod p) :=
  ((Finset.range p).image fun x : ℕ => (x : ZMod p) ^ 3).erase 0

/-- For positive p, membership in `H` means being a nonzero cube in ZMod p. -/
theorem mem_H_iff {p : ℕ} [NeZero p] {a : ZMod p} :
    a ∈ H p ↔ a ≠ 0 ∧ ∃ x : ZMod p, x ^ 3 = a := by
  rw [H, Finset.mem_erase, Finset.mem_image]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨n, _, hn⟩
    exact ⟨n, hn⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, Finset.mem_range.mpr x.val_lt, by rw [ZMod.natCast_zmod_val]⟩

/-- For a primitive element g this is exactly the subgroup ⟨g³⟩ of §2.1. -/
theorem mem_H_iff_zpowers {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ u, u ∈ Subgroup.zpowers g) (u : (ZMod p)ˣ) :
    (u : ZMod p) ∈ H p ↔ u ∈ Subgroup.zpowers (g ^ 3) := by
  rw [mem_H_iff, and_iff_right u.ne_zero, ← mem_powers_iff_mem_zpowers,
    Submonoid.mem_powers_iff]
  constructor
  · rintro ⟨x, hx⟩
    -- The root x is a unit because its cube is a unit.
    let v := u.ofPow x (by decide : 3 ≠ 0) hx
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff v g).mp (mem_powers_iff_mem_zpowers.mpr (hg v))
    refine ⟨n, ?_⟩
    rw [pow_right_comm, hn]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact hx
  · rintro ⟨n, rfl⟩
    refine ⟨↑(g ^ n), ?_⟩
    rw [pow_right_comm g 3 n]
    simp only [Units.val_pow_eq_pow_val]

/-- The circulant block of the generator matrix. Subtraction is in ZMod p. -/
def A (p : ℕ) : Matrix (Fin p) (Fin p) (ZMod 2) :=
  Matrix.of fun i j => if (j.val : ZMod p) - i.val ∈ H p then 1 else 0

abbrev Block (p : ℕ) := Fin p → ZMod 2
abbrev Word (p : ℕ) := Block p × Block p

/-- The row code of (I | A), written as a pair of blocks of length p. -/
def CP (p : ℕ) : Set (Word p) :=
  Set.range fun m : Block p => (m, m ᵥ* A p)

/-- The Hamming weight counts nonzero coordinates in both blocks. -/
def weight {p : ℕ} (w : Word p) : ℕ :=
  hammingNorm w.1 + hammingNorm w.2

/-- Minimum weight among the nonzero words of C. -/
noncomputable def minDistance {p : ℕ} (C : Set (Word p)) : ℕ :=
  sInf (weight '' (C \ {0}))

/-- A single nonzero codeword gives an upper bound on the minimum distance. -/
theorem minDistance_le {p : ℕ} {C : Set (Word p)} {w : Word p} {n : ℕ}
    (hw : w ∈ C) (h0 : w ≠ 0) (hn : weight w = n) : minDistance C ≤ n :=
  Nat.sInf_le ⟨w, ⟨hw, h0⟩, hn⟩

/-- For positive p the all-ones message gives a nonzero word, so the infimum is attained. -/
theorem minDistance_isLeast {p : ℕ} (hp : 0 < p) :
    IsLeast (weight '' (CP p \ {0})) (minDistance (CP p)) := by
  have h : (CP p \ {0}).Nonempty := by
    refine ⟨(1, (1 : Block p) ᵥ* A p), ⟨1, rfl⟩, ?_⟩
    intro heq
    exact one_ne_zero (congrArg (fun w : Word p => w.1 ⟨0, hp⟩) heq)
  exact ⟨Nat.sInf_mem (h.image weight), fun _ hw => Nat.sInf_le hw⟩

/-- A binary block specified by its support. -/
def ofSupport {p : ℕ} (S : Finset (Fin p)) : Block p :=
  fun i => if i ∈ S then 1 else 0

/-- For a message supported on S, only the rows indexed by S contribute. -/
theorem ofSupport_mem_CP {p : ℕ} (S T : Finset (Fin p))
    (h : ∀ j, (∑ i ∈ S, A p i j) = ofSupport T j) :
    (ofSupport S, ofSupport T) ∈ CP p := by
  refine ⟨ofSupport S, Prod.ext rfl ?_⟩
  change ofSupport S ᵥ* A p = ofSupport T
  funext j
  simpa [Matrix.vecMul_apply_eq_sum, ofSupport, ite_mul] using h j

end CubicResidue

open CubicResidue

/--
Ma, Zhang and Du, [Conjecture 1, §3.3](https://arxiv.org/html/2612.19877v2#Thmconjecture1).

> Let $CP,p,s,t$ be as above. If $s,t$ are odd, then $d(CP)=\frac{p+2}{3}.$

Here p is prime and 1 modulo 3 as in §2.1. The conditions on the integers s and t
come from Lemma 1. The division is exact since p + 2 is a multiple of 3.
-/
def conjecture1 : Prop :=
  ∀ (p : ℕ) (s t : ℤ), p.Prime → p % 3 = 1 →
    4 * (p : ℤ) = s ^ 2 + 27 * t ^ 2 → s ≡ 1 [ZMOD 3] →
    Odd s → Odd t → minDistance (CP p) = (p + 2) / 3

namespace CubicResidue

theorem H37 : H 37 = {1, 6, 8, 10, 11, 14, 23, 26, 27, 29, 31, 36} := by
  decide

/-- Both blocks have six nonzero coordinates. -/
def word37 : Word 37 :=
  (ofSupport {3, 12, 18, 20, 32, 34}, ofSupport {4, 6, 9, 11, 24, 28})

theorem word37_mem : word37 ∈ CP 37 := by
  apply ofSupport_mem_CP
  unfold A
  rw [H37]
  decide +kernel

theorem weight37 : weight word37 = 12 := by decide

theorem bound37 : minDistance (CP 37) ≤ 12 :=
  minDistance_le word37_mem (by decide) weight37

end CubicResidue

/-- At p = 37 the conjecture predicts 13, but a word of weight 12 exists. -/
theorem conjecture1_false : ¬ conjecture1 := by
  intro h
  have hd : minDistance (CP 37) = 13 :=
    h 37 (-11) 1 (by decide) (by decide) (by norm_num) (by decide)
      (by norm_num [Int.odd_iff]) (by norm_num [Int.odd_iff])
  exact (by decide : 12 < 13).not_ge (hd ▸ bound37)

#print axioms conjecture1_false

namespace CubicResidue

theorem H61 : H 61 =
    {1, 3, 8, 9, 11, 20, 23, 24, 27, 28, 33, 34, 37, 38, 41, 50, 52, 53, 58, 60} := by
  decide

/-- The two supports are ±{1, 4, 7, 21} and ±{1, 9, 25} modulo 61. -/
def word61 : Word 61 :=
  (ofSupport {1, 4, 7, 21, 40, 54, 57, 60}, ofSupport {1, 9, 25, 36, 52, 60})

theorem word61_mem : word61 ∈ CP 61 := by
  apply ofSupport_mem_CP
  unfold A
  rw [H61]
  decide +kernel

theorem weight61 : weight word61 = 14 := by decide

theorem bound61 : minDistance (CP 61) ≤ 14 :=
  minDistance_le word61_mem (by decide) weight61

end CubicResidue

/-- A second disproof, now with p = 61, s = 1 and t = 3. -/
theorem conjecture1_false_at_61 : ¬ conjecture1 := by
  intro h
  have hd : minDistance (CP 61) = 21 :=
    h 61 1 3 (by decide) (by decide) (by norm_num) (by decide)
      (by norm_num [Int.odd_iff]) (by norm_num [Int.odd_iff])
  exact (by decide : 14 < 21).not_ge (hd ▸ bound61)

#print axioms conjecture1_false_at_61
