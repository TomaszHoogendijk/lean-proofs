module

public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/- Ordinary, all-rebel profiles. See README.md for earlier work. -/
namespace Fashion
open Finset
variable {m s k r δ d c : ℕ}

abbrev Matrix (m k : ℕ) := Fin m → Fin k → ℕ
def mass (x : Matrix m k) (i : Fin k) := ∑ j, x j i
def rows (x : Matrix m k) (i : Fin k) := univ.filter fun j => 0 < x j i
structure Valid (x : Matrix m k) (s d : ℕ) : Prop where
  row : ∀ j, ∑ i, x j i = s
  bound : ∀ j i, 0 < x j i → mass x i ≤ d + x j i

variable {x : Matrix m k}

lemma rows_sum (x : Matrix m k) (i : Fin k) :
    ∑ j ∈ rows x i, x j i = mass x i := by
  unfold rows mass
  rw [sum_filter]
  exact sum_congr rfl fun j _ => by split <;> omega

lemma Valid.total (v : Valid x s d) : ∑ i, mass x i = m*s := by
  unfold mass
  rw [sum_comm]
  simp [v.row]

lemma Valid.cell (v : Valid x s d) (j : Fin m) (i : Fin k) : x j i ≤ s := by
  have := sum_erase_add univ (x j) (mem_univ i)
  rw [v.row] at this
  omega

lemma Valid.size (v : Valid x s d) (i : Fin k) :
    mass x i ≤ (rows x i).card * s := by
  rw [← rows_sum]
  simpa using sum_le_sum (s := rows x i) (fun j _ => v.cell j i)

lemma Valid.cap (v : Valid x s d) (i : Fin k) : mass x i ≤ d+s := by
  by_cases h : (rows x i).Nonempty
  · obtain ⟨j,hj⟩ := h
    exact (v.bound j i (mem_filter.mp hj).2).trans (Nat.add_le_add_left (v.cell j i) _)
  · rw [← rows_sum, not_nonempty_iff_eq_empty.mp h, sum_empty]
    omega

lemma Valid.many (v : Valid x s d) {i : Fin k} (h : r*s < mass x i) :
    r+1 ≤ (rows x i).card := by
  by_contra! hsmall
  have := (v.size i).trans (Nat.mul_le_mul_right s (show (rows x i).card ≤ r by omega))
  omega

lemma Valid.mixed (v : Valid x s d) (hr : k*r < m) (hs : 0 < s) (hd : d < r*s) :
    ∃ j i l, i ≠ l ∧ 0 < x j i ∧ 0 < x j l := by
  have large : ∃ i, r*s < mass x i := by
    by_contra! h
    have H := sum_le_sum (s := univ) (fun i _ => h i)
    simp only [v.total, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at H
    exact (Nat.not_le.mpr (Nat.mul_lt_mul_of_pos_right hr hs)) (by rwa [Nat.mul_assoc])
  obtain ⟨i,hi⟩ := large
  have small : ∃ j ∈ rows x i, x j i < s := by
    by_contra! h
    have H := sum_le_sum (s := rows x i) h
    rw [rows_sum, sum_const, smul_eq_mul] at H
    have := (Nat.mul_le_mul_right s (v.many hi)).trans (H.trans (v.cap i))
    rw [Nat.add_mul, one_mul] at this
    omega
  obtain ⟨j,hj,hsmall⟩ := small
  by_contra! h
  have Z : ∑ l ∈ univ.erase i, x j l = 0 := by
    apply sum_eq_zero
    intro l hl
    have := h j i l (mem_erase.mp hl).1.symm (mem_filter.mp hj).2
    omega
  have := sum_erase_add univ (x j) (mem_univ i)
  rw [v.row,Z] at this
  omega

def excluded (i l : Fin k) := (univ.erase i).erase l

lemma excluded_card {i l : Fin k} (hil : i ≠ l) : (excluded i l).card = k-2 := by
  unfold excluded
  rw [card_erase_of_mem (mem_erase.mpr ⟨hil.symm,mem_univ _⟩),
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  omega

lemma excluded_sum {i l : Fin k} (hil : i ≠ l) (f : Fin k → ℕ) :
    ∑ a ∈ excluded i l, f a + f l + f i = ∑ a, f a := by
  unfold excluded
  rw [sum_erase_add _ _ (mem_erase.mpr ⟨hil.symm,mem_univ _⟩),
    sum_erase_add _ _ (mem_univ _)]

lemma Valid.pair (v : Valid x s d) {i l : Fin k} (hil : i ≠ l)
    {j : Fin m} (hi : 0 < x j i) (hl : 0 < x j l)
    (cap : ∀ a, mass x a + c ≤ d+s) :
    m*s + (k-2)*c ≤ (k-2)*(d+s) + 2*d + s ∧
    (m*s + (k-2)*c = (k-2)*(d+s) + 2*d + s →
      mass x i = d + x j i ∧ ∀ a ∈ excluded i l, mass x a + c = d+s) := by
  have H := sum_le_sum (s := excluded i l) (fun a _ => cap a)
  have E := (sum_eq_sum_iff_of_le (s := excluded i l) (fun a _ => cap a)).mp
  rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul, excluded_card hil] at H E
  have R := excluded_sum hil (x j)
  have M := excluded_sum hil (mass x)
  rw [v.row] at R
  rw [v.total] at M
  have A := v.bound j i hi
  have B := v.bound j l hl
  refine ⟨by omega, fun h => ⟨by omega,E ?_⟩⟩
  omega

lemma Valid.sharper (v : Valid x s d) (hd : d+δ = r*s)
    (hc : r*(c-1) < δ) (hsc : δ+c ≤ s) (i : Fin k) :
    mass x i + c ≤ d+s := by
  by_contra! h
  have hmany := v.many (i:=i) (r:=r) (by omega)
  have hu : (r+1)*(mass x i-d) ≤ mass x i := by
    refine (Nat.mul_le_mul_right _ hmany).trans ?_
    have H := sum_le_sum (s := rows x i) (f := fun _ => mass x i-d) (g := fun j => x j i)
      (fun j hj => Nat.sub_le_iff_le_add'.mpr (v.bound j i (mem_filter.mp hj).2))
    rwa [rows_sum, sum_const, smul_eq_mul] at H
  have hp := Nat.mul_le_mul_left r (show s ≤ mass x i-d+(c-1) by omega)
  rw [Nat.mul_add] at hp
  rw [Nat.add_mul, one_mul] at hu
  omega

/-- With one fewer part than a multiple of k, no saving is possible. -/
theorem one_short (v : Valid x s d) (hk : 3 ≤ k) (hm : m+1 = k*(r+1))
    (hs : 0 < s) : r*s ≤ d := by
  by_contra! hd
  rw [Nat.mul_add,mul_one] at hm
  obtain ⟨_,i,l,hil,hi,hl⟩ := v.mixed (r:=r) (by omega) hs hd
  have H := (v.pair (c:=0) hil hi hl (fun a => v.cap a)).1
  have A := Nat.mul_lt_mul_of_pos_left hd (show 0<k by omega)
  have h2 : k-2+2 = k := by omega
  nlinarith only [H,A,congrArg (· * s) hm,congrArg (· * (d+s)) h2]

/-- At equality it suffices to study ONE excluded color. -/
lemma Valid.divisor (v : Valid x s d) (hd : d+δ = r*s)
    (hc : r*(c-1) < δ) (hs : 3*δ ≤ s) (hcd : c ≤ δ)
    (hsat : m*s + (k-2)*c = (k-2)*(d+s) + 2*d + s)
    (cap : ∀ a, mass x a + c ≤ d+s) {i : Fin k} (hi : mass x i + c = d+s)
    (hpos : 0 < c) : c ∣ δ := by
  by_cases h1 : c = 1
  · rw [h1]; exact one_dvd _
  have N : (rows x i).card = r+1 := by
    have low := v.many (i:=i) (r:=r) (by omega)
    have H := sum_le_sum (s := rows x i) (f := fun _ => s-c) (g := fun j => x j i)
      (fun j hj => by have := v.bound j i (mem_filter.mp hj).2; omega)
    rw [sum_const, smul_eq_mul,rows_sum] at H
    by_contra! hn
    have B := (Nat.mul_le_mul_right (s-c)
      (show r+2 ≤ (rows x i).card by omega)).trans H
    have C := Nat.mul_le_mul_left r (show c ≤ 2*(c-1) by omega)
    have D := congrArg (r*·) (show s-c+c = s by omega)
    nlinarith only [B,C,D,hc,hd,hi,hs,hcd,show s-c+c = s by omega,hpos]
  have div : c ∣ ∑ j ∈ rows x i, (s-x j i) := by
    apply dvd_sum
    intro j hj
    by_cases h : x j i = s
    · simp [h]
    have other : ∃ l, i ≠ l ∧ 0 < x j l := by
      by_contra! he
      have Z : ∑ l ∈ univ.erase i, x j l = 0 := by
        apply sum_eq_zero
        intro l hl
        have := he l (mem_erase.mp hl).1.symm
        omega
      have := sum_erase_add univ (x j) (mem_univ i)
      rw [v.row,Z] at this
      omega
    obtain ⟨l,hil,hl⟩ := other
    have := ((v.pair hil (mem_filter.mp hj).2 hl cap).2 hsat).1
    rw [show s - x j i = c by omega]
  have eq : ∑ j ∈ rows x i, (s-x j i) = δ+c := by
    have H : ∑ j ∈ rows x i, (s-x j i+x j i) = ∑ _j ∈ rows x i, s :=
      sum_congr rfl fun j _ => Nat.sub_add_cancel (v.cell j i)
    rw [sum_add_distrib,rows_sum,sum_const,smul_eq_mul,N,Nat.add_mul,one_mul] at H
    omega
  rw [eq] at div
  exact (Nat.dvd_add_iff_left (dvd_refl _)).mpr div

/-- Sharp necessary savings test, including the divisibility boundary. -/
theorem two_short (v : Valid x s d) (hk : 3 ≤ k) (hm : m+2 = k*(r+1))
    (hs : 0 < s) (hr : 0 < r) (hd : d+δ = r*s)
    (hc : r*(c-1) < δ) (hpos : 0 < c) :
    k*δ+(k-2)*c < s ∨ (k*δ+(k-2)*c = s ∧ c ∣ δ) := by
  rw [Nat.mul_add, mul_one] at hm
  obtain ⟨_,i,l,hil,hi,hl⟩ := v.mixed (r:=r) (by omega) hs (by omega)
  have h2 : k-2+2 = k := by omega
  have E : m*s = (k-2)*(d+s) + 2*d + k*δ := by
    nlinarith only [congrArg (· * s) hm,congrArg (· * (d+s)) h2,congrArg (k*·) hd]
  have H := (v.pair (c:=0) hil hi hl (fun a => v.cap a)).1
  have H3 : 3*δ ≤ s := by have := Nat.mul_le_mul_right δ hk; omega
  have hcd : c ≤ δ := by have := Nat.mul_le_mul_right (c-1) hr; omega
  have cap := v.sharper hd hc (by omega)
  have P := v.pair hil hi hl cap
  rcases Nat.lt_or_eq_of_le (show k*δ+(k-2)*c ≤ s by omega) with h | h
  · exact Or.inl h
  have ht : m*s + (k-2)*c = (k-2)*(d+s) + 2*d + s := by omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (excluded i l).card by rw [excluded_card hil]; omega)
  exact Or.inr ⟨h,v.divisor hd hc H3 hcd ht cap ((P.2 ht).2 a ha) hpos⟩

abbrev Profile (m s k : ℕ) := Fin m × Fin s → Fin k
def counts (p : Profile m s k) : Matrix m k :=
  fun j i => ∑ y : Fin s, if p (j,y) = i then 1 else 0
/-- Count neighbors with the same action, grouped by the other part. -/
def defect (p : Profile m s k) (v : Fin m × Fin s) :=
  ∑ j ∈ univ.erase v.1, counts p j (p v)
def Feasible (m s k d : ℕ) := ∃ p : Profile m s k, ∀ v, defect p v ≤ d

lemma bounded_iff (p : Profile m s k) : (∀ v, defect p v ≤ d) ↔ Valid (counts p) s d := by
  constructor
  · intro hp
    constructor
    · intro j
      unfold counts
      rw [sum_comm]
      simp
    · intro j i hi
      have hy : ∃ y, p (j,y) = i := by
        by_contra! h
        simp [counts,h] at hi
      obtain ⟨y,rfl⟩ := hy
      unfold mass
      rw [← sum_erase_add _ _ (mem_univ j)]
      exact Nat.add_le_add_right (hp (j,y)) _
  · intro H v
    have B := H.bound v.1 (p v) (by
      unfold counts
      rw [sum_boole]
      simp only [Nat.cast_id]
      exact card_pos.mpr ⟨v.2,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
    have E := sum_erase_add univ (fun j => counts p j (p v)) (mem_univ v.1)
    unfold mass at B
    unfold defect
    omega

/-- Assign the vertices of each part bijectively to the prescribed color slots. -/
noncomputable def realize (x : Matrix m k) (h : ∀ j, ∑ i, x j i = s) : Profile m s k :=
  fun v => (Fintype.equivOfCardEq (α := Fin s) (β := Σ i, Fin (x v.1 i))
    (by simp [Fintype.card_sigma,h]) v.2).1

lemma realizes (x : Matrix m k) (h : ∀ j, ∑ i, x j i = s) : counts (realize x h) = x := by
  funext j i
  let e := Fintype.equivOfCardEq (α := Fin s) (β := Σ i, Fin (x j i))
    (by simp [Fintype.card_sigma,h])
  change (∑ y : Fin s, if (e y).1 = i then 1 else 0) = x j i
  rw [e.sum_comp (fun a => if a.1 = i then (1:ℕ) else 0), Fintype.sum_sigma]
  rw [sum_eq_single i]
  · simp
  · intro l _ hl; simp [hl]
  · simp

theorem feasible_iff : Feasible m s k d ↔ ∃ x : Matrix m k, Valid x s d := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨counts p, (bounded_iff p).mp hp⟩
  · rintro ⟨x,hx⟩
    refine ⟨realize x hx.row,(bounded_iff _).mpr ?_⟩
    rw [realizes]
    exact hx

/-- Reindex a construction by the standard part and action sets. -/
lemma by_table {A B : Type} [Fintype A] [Fintype B] (t : A → B → ℕ)
    (ha : Fintype.card A = m) (hb : Fintype.card B = k)
    (hrow : ∀ a, ∑ b, t a b = s)
    (hok : ∀ a b, 0 < t a b → ∑ z, t z b ≤ d+t a b) :
    Feasible m s k d := by
  let f := Fintype.equivOfCardEq (α := Fin m) (β := A) (by simp [ha])
  let g := Fintype.equivOfCardEq (α := Fin k) (β := B) (by simp [hb])
  refine feasible_iff.mpr ⟨fun j i => t (f j) (g i), ?_, ?_⟩
  · intro j
    rw [g.sum_comp (t (f j)),hrow]
  · intro j i hi
    unfold mass
    rw [f.sum_comp (fun z => t z (g i))]
    exact hok _ _ hi

lemma block_sum {n t a b : ℕ} (ht : t ≤ n) :
    (∑ i : Fin n, if i.val < t then a else b) = t*a + (n-t)*b := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < t then a else b)]
  have he : n = t + (n-t) := by omega
  conv_lhs => arg 1; rw [he]
  rw [sum_range_add]
  have F : (∑ i ∈ range t, if i < t then a else b) = t*a := by
    rw [sum_eq_card_nsmul (b:=a) (fun i hi => ite_eq_left (mem_range.mp hi)),card_range,smul_eq_mul]
  rw [F]
  simp

/-- The same sequence is used in each peripheral group. -/
lemma allocation (hc : 0 < c) (hl : r*(c-1) < δ) (hu : δ ≤ r*c)
    (ht : k*δ+(k-2)*c < s ∨ (k*δ+(k-2)*c = s ∧ c ∣ δ)) :
    ∃ b : Fin (r+1) → ℕ, (∑ j, b j) = δ+c ∧
      (∀ j, b j ≤ c) ∧ (∀ j, 0 < b j → k*δ+(k-2)*c+c ≤ s+b j) := by
  rcases ht with h | ⟨h,q,hq⟩
  · let t := δ+c - (r+1)*(c-1)
    have A := congrArg (r*·) (show c-1+1 = c by omega)
    rw [Nat.mul_add,mul_one] at A
    have ht : t ≤ r+1 := by unfold t; rw [Nat.add_mul,one_mul]; omega
    refine ⟨fun j => if j.val < t then c else c-1, ?_, ?_, ?_⟩
    · rw [block_sum ht]
      have ht' : t+(r+1)*(c-1) = δ+c := by unfold t; rw [Nat.add_mul,one_mul]; omega
      nlinarith only [ht',congrArg (·*(c-1)) (show r+1-t+t = r+1 by omega),
        congrArg (t*·) (show c-1+1 = c by omega)]
    · intro j; dsimp only; split <;> omega
    · intro j; dsimp only; split <;> omega
  · have hq' : q ≤ r := by
      rw [hq,Nat.mul_comm] at hu
      exact Nat.le_of_mul_le_mul_right hu hc
    refine ⟨fun j => if j.val < q+1 then c else 0, ?_, ?_, ?_⟩
    · rw [block_sum (Nat.succ_le_succ hq'),hq,Nat.succ_eq_add_one]; ring
    · intro j; dsimp only; split <;> omega
    · intro j; dsimp only; split <;> omega

abbrev Parts (k r : ℕ) := (Fin (k-1) × Fin (r+1)) ⊕ Fin (r-1)
abbrev Colors (k : ℕ) := Fin (k-1) ⊕ Unit

def plan (k s : ℕ) (b : Fin (r+1) → ℕ) : Parts k r → Colors k → ℕ
  | .inl (i,j), .inl a => if i = a then s-b j else 0
  | .inl (_,j), .inr _ => b j
  | .inr _, .inl _ => 0
  | .inr _, .inr _ => s

lemma build (hk : 3 ≤ k) (hm : m+2 = k*(r+1))
    (hr : 0 < r) (hd : d+δ = r*s)
    (hc : 0 < c) (hl : r*(c-1) < δ) (hu : δ ≤ r*c)
    (ht : k*δ+(k-2)*c < s ∨ (k*δ+(k-2)*c = s ∧ c ∣ δ)) :
    Feasible m s k d := by
  obtain ⟨b,hb,hc',hmin⟩ := allocation hc hl hu ht
  have hsc : c ≤ s := by
    have := Nat.mul_le_mul_right c (show 1 ≤ k-2 by omega)
    omega
  have hs : ∀ j, b j ≤ s := fun j => (hc' j).trans hsc
  have main : ∀ i : Fin (k-1), (∑ z, plan k s b z (.inl i)) + c = d+s := by
    intro i
    have B : (∑ j, (s-b j)) + (∑ j, b j) = (r+1)*s := by
      rw [← sum_add_distrib,sum_eq_card_nsmul (b:=s) (fun j _ => Nat.sub_add_cancel (hs j))]
      simp
    rw [hb,Nat.add_mul,one_mul] at B
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type,sum_comm]
    simp [plan]
    omega
  have mid : (∑ z, plan k s b z (.inr ())) + s = d + k*δ+(k-2)*c+c := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp [plan,hb]
    nlinarith only [hd,congrArg (·*s) (show r-1+1=r by omega),
      congrArg (·*(δ+c)) (show k-1+1=k by omega),congrArg (·*c) (show k-2+2=k by omega)]
  apply by_table (plan k s b)
  · simp [Parts]
    nlinarith only [hm,congrArg (·*(r+1)) (show k-1+1=k by omega),show r-1+1=r by omega]
  · simp [Colors]; omega
  · rintro (⟨a,j⟩|j)
    · rw [Fintype.sum_sum_type]
      simp [plan,Nat.sub_add_cancel (hs j)]
    · simp [Fintype.sum_sum_type,plan]
  · rintro (⟨a,j⟩|j) (i|⟨⟩) H
    · have hm' := main i
      have := hc' j
      change (∑ z, plan k s b z (.inl i)) ≤ d+(if a=i then s-b j else 0)
      simp only [plan] at H
      by_cases hh : a = i
      · rw [ite_eq_left hh]; omega
      · simp [hh] at H
    · simp [plan] at H
      have := hmin j H
      change (∑ z, plan k s b z (.inr ())) ≤ d+b j
      omega
    · simp [plan] at H
    · change (∑ z, plan k s b z (.inr ())) ≤ d+s
      omega

def Accept (k r s δ : ℕ) : Prop :=
  let c := (δ+r-1)/r
  k*δ+(k-2)*c < s ∨ (k*δ+(k-2)*c = s ∧ c ∣ δ)

lemma ceil_spec (hr : 0 < r) (hδ : 0 < δ) :
    let c := (δ+r-1)/r
    0 < c ∧ r*(c-1) < δ ∧ δ ≤ r*c := by
  let c := (δ+r-1)/r
  have h : 0 < c := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  have A := (Nat.le_div_iff_mul_le hr (x:=c) (y:=δ+r-1)).mp (le_refl _)
  have B := (Nat.div_lt_iff_lt_mul hr (x:=δ+r-1) (y:=c+1)).mp (show c < c+1 by omega)
  change 0 < c ∧ r*(c-1) < δ ∧ δ ≤ r*c
  have H := congrArg (r*·) (show c-1+1=c by omega)
  rw [Nat.mul_add,mul_one] at H
  rw [Nat.add_mul,one_mul,Nat.mul_comm c r] at B
  rw [Nat.mul_comm c r] at A
  omega

theorem saving_iff (hk : 3 ≤ k) (hm : m+2 = k*(r+1)) (hs : 0 < s) (hr : 0 < r)
    (hδ : 0 < δ) (hd : d+δ = r*s) :
    Feasible m s k d ↔ Accept k r s δ := by
  obtain ⟨hc,hl,hu⟩ := ceil_spec hr hδ
  constructor
  · intro hf
    obtain ⟨x,hx⟩ := feasible_iff.mp hf
    exact two_short hx hk hm hs hr hd hl hc
  · exact build hk hm hr hd hc hl hu

lemma whole (hm : m ≤ k*(r+1)) : Feasible m s k (r*s) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin m) (β := Fin k × Fin (r+1)) (by simpa using hm)
  refine feasible_iff.mpr ⟨fun j i => if (f j).1 = i then s else 0, ?_, ?_⟩
  · intro j; simp
  · intro j i hi
    have A : (f j).1 = i := by
      by_contra hn
      simp [hn] at hi
    let w : Fin k × Fin (r+1) → ℕ := fun z => if z.1 = i then s else 0
    have H := sum_le_sum_of_subset_of_nonneg (f := w) (subset_univ (univ.image f))
      (fun z _ _ => Nat.zero_le _)
    rw [sum_image f.injective.injOn, Fintype.sum_prod_type, sum_comm] at H
    have R : (∑ y : Fin (r+1), ∑ z : Fin k, w (z,y)) = r*s+s := by
      simp [w,Nat.add_mul]
    rw [R] at H
    simp only [mass,A,ite_true]
    exact H

def Optimal (m s k d : ℕ) := Feasible m s k d ∧ ∀ t, Feasible m s k t → d ≤ t

theorem one_short_opt (hk : 3 ≤ k) (hm : m+1 = k*(r+1))
    (hs : 0 < s) : Optimal m s k (r*s) := by
  refine ⟨whole (by omega),?_⟩
  intro t hf
  obtain ⟨x,hx⟩ := feasible_iff.mp hf
  exact one_short hx hk hm hs

theorem multiple_opt (hk : 0 < k) (hm : m = k*(r+1)) : Optimal m s k (r*s) := by
  refine ⟨whole hm.le,?_⟩
  intro t hf
  obtain ⟨x,hx⟩ := feasible_iff.mp hf
  have H := sum_le_sum (s:=univ) (fun i _ => hx.cap i)
  rw [hx.total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,hm,Nat.mul_assoc] at H
  have := Nat.le_of_mul_le_mul_left H hk
  rw [Nat.add_mul,one_mul] at this
  omega

theorem few_opt (hm : m ≤ k) : Optimal m s k 0 :=
  ⟨by simpa using whole (m:=m) (s:=s) (k:=k) (r:=0) (by omega),fun _ _ => Nat.zero_le _⟩

instance decAccept (k r s : ℕ) : DecidablePred (Accept k r s) :=
  fun _ => by unfold Accept; dsimp only; infer_instance

/-- Zero is the unconditional baseline of findGreatest. -/
def saving (k r s : ℕ) := Nat.findGreatest (Accept k r s) (r*s)

theorem two_short_opt (hk : 3 ≤ k) (hm : m+2 = k*(r+1)) (hs : 0 < s) (hr : 0 < r) :
    Optimal m s k (r*s - saving k r s) := by
  have B : saving k r s ≤ r*s := Nat.findGreatest_le _
  constructor
  · by_cases h : saving k r s = 0
    · rw [h,Nat.sub_zero]
      exact whole (by omega)
    have A : Accept k r s (saving k r s) := Nat.findGreatest_of_ne_zero rfl h
    exact (saving_iff hk hm hs hr (Nat.pos_of_ne_zero h) (Nat.sub_add_cancel B)).mpr A
  · intro t hf
    by_cases h : r*s ≤ t
    · omega
    have A := (saving_iff hk hm hs hr (δ:=r*s-t) (d:=t) (by omega) (by omega)).mp hf
    have : r*s-t ≤ saving k r s := Nat.le_findGreatest (Nat.sub_le _ _) A
    omega

/-- Goto–Sano's liked neighbors for a rebel. -/
def likes (p : Profile m s k) (v : Fin m × Fin s) :=
  ∑ j ∈ univ.erase v.1, ∑ y : Fin s, if p (j,y) = p v then 0 else 1

def payoff (p : Profile m s k) (v : Fin m × Fin s) : ℤ :=
  (likes p v : ℤ) - (defect p v : ℤ)

def utilityValue (m s d : ℕ) : ℤ := (((m-1)*s : ℕ) : ℤ) - 2*(d : ℤ)

/-- A profile guarantees u for everyone, and every profile gives someone at most u. -/
def MaxMin (m s k : ℕ) (u : ℤ) : Prop :=
  (∃ p : Profile m s k, ∀ v, u ≤ payoff p v) ∧ (∀ p : Profile m s k, ∃ v, payoff p v ≤ u)

lemma payoff_eq (p : Profile m s k) (v : Fin m × Fin s) :
    payoff p v = utilityValue m s (defect p v) := by
  have A : likes p v + defect p v = (m-1)*s := by
    unfold likes defect counts
    rw [← sum_add_distrib]
    refine Eq.trans (sum_eq_card_nsmul (b:=s) ?_) ?_
    · intro j _
      rw [← sum_add_distrib]
      refine Eq.trans (sum_eq_card_nsmul (b:=1) ?_) ?_
      · intro y _; split <;> simp
      · simp
    · simp [card_erase_of_mem]
  unfold payoff utilityValue
  omega

theorem utility_of_optimal (hm : 0 < m) (hs : 0 < s) (h : Optimal m s k d) :
    MaxMin m s k (utilityValue m s d) := by
  constructor
  · obtain ⟨p,hp⟩ := h.1
    refine ⟨p,fun v => ?_⟩
    rw [payoff_eq]
    unfold utilityValue
    have := hp v
    omega
  · intro p
    have hh : ∃ v, d ≤ defect p v := by
      by_cases h0 : d = 0
      · exact ⟨(⟨0,hm⟩,⟨0,hs⟩),by omega⟩
      by_contra! H
      have := h.2 (d-1) ⟨p,fun v => by have := H v; omega⟩
      omega
    obtain ⟨v,hv⟩ := hh
    refine ⟨v,?_⟩
    rw [payoff_eq]
    unfold utilityValue
    omega

def threeDefect (m s : ℕ) : ℕ :=
  if m ≤ 3 then 0
  else if m % 3 = 0 then (m/3-1)*s
  else if m % 3 = 1 then m/3*s - saving 3 (m/3) s
  else m/3*s

theorem three_actions (hm : 0 < m) (hs : 0 < s) :
    Optimal m s 3 (threeDefect m s) ∧
    MaxMin m s 3 (utilityValue m s (threeDefect m s)) := by
  suffices h : Optimal m s 3 (threeDefect m s) from ⟨h,utility_of_optimal hm hs h⟩
  unfold threeDefect
  split
  · exact few_opt (by omega)
  split
  · exact multiple_opt (by omega) (by omega)
  split
  · exact two_short_opt (by omega) (by omega) hs (by omega)
  · exact one_short_opt (by omega) (by omega) hs

theorem seven_parts :
    threeDefect 7 11 = 20 ∧ threeDefect 7 12 = 21 ∧ threeDefect 7 14 = 24 := by decide

end Fashion
