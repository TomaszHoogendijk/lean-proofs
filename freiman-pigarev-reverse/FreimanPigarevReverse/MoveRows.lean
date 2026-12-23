import FreimanPigarevReverse.Moves

/-!
# Rows on the glued law `L6`, for any list of named forms

Every lemma here is stated on the final law `L6 μ0` for an arbitrary list `vec` of named
integer forms on `Fin 6 → G`. The side conditions are finite checks on integer vectors and
sets, which the generated files discharge by `decide`.

* transport: `L6_old` (sets that do not read `E, E'`), `L6_new` (sets that do not read `C, C'`);
* conditional independence: `ciX1`, `ciX2` (the move at `X`), `ciY1`, `ciY2` (the move at `Y`),
  `ciXY` (the two moves given the edge);
* symmetries: `symXa`, `symXb`, `symYa`, `symYb`;
* the law of the edge: `L6_XY`, `L6_lawX`, `L6_lawXp`, `L6_lawY`, `L6_lawYp`;
* edges and values in `A`.
-/

open Finset Function
open scoped Pointwise

noncomputable section

set_option linter.unusedSectionVars false

namespace FP

open FinDist

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {μ0 : FinDist (G × G)} {N : ℕ} {vec : Fin N → Fin 6 → ℤ}

/-! ### Transport between the stages -/

lemma L6_old (T : Finset (Fin N)) (hT : ∀ n ∈ T, vec n 4 = 0 ∧ vec n 5 = 0) :
    Hs vec (L6 μ0) T = Hs vec (mvX2 μ0) T := by
  apply Hs_extM_old
  intro n hn i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact (hT n hn).1
  · exact (hT n hn).2

lemma L6_new (T : Finset (Fin N)) (hT : ∀ n ∈ T, vec n 2 = 0 ∧ vec n 3 = 0) :
    Hs vec (L6 μ0) T = Hs vec (mvY2 μ0) T := by
  apply Hs_extM_new'
  intro x _ y _ hk
  have k0 : x 0 = y 0 := by simpa [lin, evalv6, kmXY] using congrFun hk 0
  have k1 : x 1 = y 1 := by simpa [lin, evalv6, kmXY] using congrFun hk 1
  funext n
  unfold tup val
  by_cases hn : n ∈ T
  · simp only [hn, ite_true]
    rw [evalv6, evalv6, (hT n hn).1, (hT n hn).2]
    simp [ovr, k0, k1]
  · simp [hn]

lemma X2_X1 (T : Finset (Fin N)) (hT : ∀ n ∈ T, vec n 3 = 0) :
    Hs vec (mvX2 μ0) T = Hs vec (mvX1 μ0) T := by
  apply Hs_extM_old
  intro n hn i hi
  rw [Finset.mem_singleton.1 hi]
  exact hT n hn

lemma X1_0 (T : Finset (Fin N)) (hT : ∀ n ∈ T, vec n 2 = 0) :
    Hs vec (mvX1 μ0) T = Hs vec (mv0 μ0) T := by
  apply Hs_extM_old
  intro n hn i hi
  rw [Finset.mem_singleton.1 hi]
  exact hT n hn

lemma Y2_Y1 (T : Finset (Fin N)) (hT : ∀ n ∈ T, vec n 5 = 0) :
    Hs vec (mvY2 μ0) T = Hs vec (mvY1 μ0) T := by
  apply Hs_extM_old
  intro n hn i hi
  rw [Finset.mem_singleton.1 hi]
  exact hT n hn

lemma subs3 {P Z C PC ZC PZC : Finset (Fin N)} (h1 : P ∪ C = PC) (h2 : Z ∪ C = ZC)
    (h3 : P ∪ Z ∪ C = PZC) : PC ⊆ PZC ∧ ZC ⊆ PZC ∧ C ⊆ PZC := by
  subst h1 h2 h3
  refine ⟨?_, ?_, ?_⟩ <;> intro n hn <;> simp only [Finset.mem_union] at hn ⊢ <;> tauto

/-! ### Conditional independence rows -/

theorem ciX1 (P Z C PC ZC PZC : Finset (Fin N)) (σ : Fin 1 → Fin N)
    (hC : C = Finset.univ.image σ) (hσ : ∀ r, vec (σ r) = kmY r)
    (hP : ∀ n ∈ P, ∀ i ∈ ({2} : Finset (Fin 6)), vec n i = 0)
    (hZ : ∀ n ∈ Z, ∀ i ∉ ({2} : Finset (Fin 6)), vec n i = 0)
    (h1 : P ∪ C = PC) (h2 : Z ∪ C = ZC) (h3 : P ∪ Z ∪ C = PZC)
    (t : ∀ n ∈ PZC, vec n 3 = 0 ∧ vec n 4 = 0 ∧ vec n 5 = 0) :
    Hs vec (L6 μ0) PC + Hs vec (L6 μ0) ZC - Hs vec (L6 μ0) C - Hs vec (L6 μ0) PZC = 0 := by
  obtain ⟨s1, s2, s3⟩ := subs3 h1 h2 h3
  have tr : ∀ T ⊆ PZC, Hs vec (L6 μ0) T = Hs vec (mvX1 μ0) T := fun T hT => by
    rw [L6_old T (fun n hn => ⟨(t n (hT hn)).2.1, (t n (hT hn)).2.2⟩),
      X2_X1 T (fun n hn => (t n (hT hn)).1)]
  rw [tr PC s1, tr ZC s2, tr C s3, tr PZC subset_rfl]
  exact extM_ci_lin (mv0 μ0) kmY (fun ω _ => ω 0) {2} (by decide) P Z C PC ZC PZC σ hC hσ
    hP hZ h1 h2 h3

theorem ciX2 (P Z C PC ZC PZC : Finset (Fin N)) (σ : Fin 2 → Fin N)
    (hC : C = Finset.univ.image σ) (hσ : ∀ r, vec (σ r) = kmL r)
    (hP : ∀ n ∈ P, ∀ i ∈ ({3} : Finset (Fin 6)), vec n i = 0)
    (hZ : ∀ n ∈ Z, ∀ i ∉ ({3} : Finset (Fin 6)), vec n i = 0)
    (h1 : P ∪ C = PC) (h2 : Z ∪ C = ZC) (h3 : P ∪ Z ∪ C = PZC)
    (t : ∀ n ∈ PZC, vec n 4 = 0 ∧ vec n 5 = 0) :
    Hs vec (L6 μ0) PC + Hs vec (L6 μ0) ZC - Hs vec (L6 μ0) C - Hs vec (L6 μ0) PZC = 0 := by
  obtain ⟨s1, s2, s3⟩ := subs3 h1 h2 h3
  have tr : ∀ T ⊆ PZC, Hs vec (L6 μ0) T = Hs vec (mvX2 μ0) T := fun T hT =>
    L6_old T (fun n hn => t n (hT hn))
  rw [tr PC s1, tr ZC s2, tr C s3, tr PZC subset_rfl]
  exact extM_ci_lin (mvX1 μ0) kmL (fun ω _ => ω 2) {3} (by decide) P Z C PC ZC PZC σ hC hσ
    hP hZ h1 h2 h3

theorem ciY1 (P Z C PC ZC PZC : Finset (Fin N)) (σ : Fin 1 → Fin N)
    (hC : C = Finset.univ.image σ) (hσ : ∀ r, vec (σ r) = kmX r)
    (hP : ∀ n ∈ P, ∀ i ∈ ({4} : Finset (Fin 6)), vec n i = 0)
    (hZ : ∀ n ∈ Z, ∀ i ∉ ({4} : Finset (Fin 6)), vec n i = 0)
    (h1 : P ∪ C = PC) (h2 : Z ∪ C = ZC) (h3 : P ∪ Z ∪ C = PZC)
    (t : ∀ n ∈ PZC, vec n 2 = 0 ∧ vec n 3 = 0 ∧ vec n 5 = 0) :
    Hs vec (L6 μ0) PC + Hs vec (L6 μ0) ZC - Hs vec (L6 μ0) C - Hs vec (L6 μ0) PZC = 0 := by
  obtain ⟨s1, s2, s3⟩ := subs3 h1 h2 h3
  have tr : ∀ T ⊆ PZC, Hs vec (L6 μ0) T = Hs vec (mvY1 μ0) T := fun T hT => by
    rw [L6_new T (fun n hn => ⟨(t n (hT hn)).1, (t n (hT hn)).2.1⟩),
      Y2_Y1 T (fun n hn => (t n (hT hn)).2.2)]
  rw [tr PC s1, tr ZC s2, tr C s3, tr PZC subset_rfl]
  exact extM_ci_lin (mv0 μ0) kmX (fun ω _ => ω 1) {4} (by decide) P Z C PC ZC PZC σ hC hσ
    hP hZ h1 h2 h3

theorem ciY2 (P Z C PC ZC PZC : Finset (Fin N)) (σ : Fin 2 → Fin N)
    (hC : C = Finset.univ.image σ) (hσ : ∀ r, vec (σ r) = kmLY r)
    (hP : ∀ n ∈ P, ∀ i ∈ ({5} : Finset (Fin 6)), vec n i = 0)
    (hZ : ∀ n ∈ Z, ∀ i ∉ ({5} : Finset (Fin 6)), vec n i = 0)
    (h1 : P ∪ C = PC) (h2 : Z ∪ C = ZC) (h3 : P ∪ Z ∪ C = PZC)
    (t : ∀ n ∈ PZC, vec n 2 = 0 ∧ vec n 3 = 0) :
    Hs vec (L6 μ0) PC + Hs vec (L6 μ0) ZC - Hs vec (L6 μ0) C - Hs vec (L6 μ0) PZC = 0 := by
  obtain ⟨s1, s2, s3⟩ := subs3 h1 h2 h3
  have tr : ∀ T ⊆ PZC, Hs vec (L6 μ0) T = Hs vec (mvY2 μ0) T := fun T hT =>
    L6_new T (fun n hn => t n (hT hn))
  rw [tr PC s1, tr ZC s2, tr C s3, tr PZC subset_rfl]
  exact extM_ci_lin (mvY1 μ0) kmLY (fun ω _ => ω 4) {5} (by decide) P Z C PC ZC PZC σ hC hσ
    hP hZ h1 h2 h3

theorem ciXY (P Z C PC ZC PZC : Finset (Fin N)) (σ : Fin 2 → Fin N)
    (hC : C = Finset.univ.image σ) (hσ : ∀ r, vec (σ r) = kmXY r)
    (hP : ∀ n ∈ P, ∀ i ∈ ({4, 5} : Finset (Fin 6)), vec n i = 0)
    (hZ : ∀ n ∈ Z, ∀ i ∉ ({4, 5} : Finset (Fin 6)), vec n i = 0)
    (h1 : P ∪ C = PC) (h2 : Z ∪ C = ZC) (h3 : P ∪ Z ∪ C = PZC) :
    Hs vec (L6 μ0) PC + Hs vec (L6 μ0) ZC - Hs vec (L6 μ0) C - Hs vec (L6 μ0) PZC = 0 :=
  extM_ci_lin2 (mvX2 μ0) (mvY2 μ0) kmXY kmXY (hfg6 μ0) (fun y => y) {4, 5} (by decide)
    P Z C PC ZC PZC σ hC hσ hP hZ h1 h2 h3

/-! ### Symmetry rows -/

theorem symXa {q : ℕ} (σ σ' : Fin q → Fin N) (S S' : Finset (Fin N))
    (hS : S = Finset.univ.image σ) (hS' : S' = Finset.univ.image σ')
    (hσ : ∀ r, vec (σ' r) = ∑ i, vec (σ r) i • ΘXa i)
    (t : ∀ n ∈ S, vec n 4 = 0 ∧ vec n 5 = 0) (t' : ∀ n ∈ S', vec n 4 = 0 ∧ vec n 5 = 0) :
    Hs vec (L6 μ0) S = Hs vec (L6 μ0) S' := by
  rw [L6_old S t, L6_old S' t']
  exact Hs_inv_lin ΘXa (mvX2_invA μ0) σ σ' S S' hS hS' hσ

theorem symXb {q : ℕ} (σ σ' : Fin q → Fin N) (S S' : Finset (Fin N))
    (hS : S = Finset.univ.image σ) (hS' : S' = Finset.univ.image σ')
    (hσ : ∀ r, vec (σ' r) = ∑ i, vec (σ r) i • ΘXb i)
    (t : ∀ n ∈ S, vec n 4 = 0 ∧ vec n 5 = 0) (t' : ∀ n ∈ S', vec n 4 = 0 ∧ vec n 5 = 0) :
    Hs vec (L6 μ0) S = Hs vec (L6 μ0) S' := by
  rw [L6_old S t, L6_old S' t']
  exact Hs_inv_lin ΘXb (mvX2_invB μ0) σ σ' S S' hS hS' hσ

theorem symYa {q : ℕ} (σ σ' : Fin q → Fin N) (S S' : Finset (Fin N))
    (hS : S = Finset.univ.image σ) (hS' : S' = Finset.univ.image σ')
    (hσ : ∀ r, vec (σ' r) = ∑ i, vec (σ r) i • ΘYa i)
    (t : ∀ n ∈ S, vec n 2 = 0 ∧ vec n 3 = 0) (t' : ∀ n ∈ S', vec n 2 = 0 ∧ vec n 3 = 0) :
    Hs vec (L6 μ0) S = Hs vec (L6 μ0) S' := by
  rw [L6_new S t, L6_new S' t']
  exact Hs_inv_lin ΘYa (mvY2_invA μ0) σ σ' S S' hS hS' hσ

theorem symYb {q : ℕ} (σ σ' : Fin q → Fin N) (S S' : Finset (Fin N))
    (hS : S = Finset.univ.image σ) (hS' : S' = Finset.univ.image σ')
    (hσ : ∀ r, vec (σ' r) = ∑ i, vec (σ r) i • ΘYb i)
    (t : ∀ n ∈ S, vec n 2 = 0 ∧ vec n 3 = 0) (t' : ∀ n ∈ S', vec n 2 = 0 ∧ vec n 3 = 0) :
    Hs vec (L6 μ0) S = Hs vec (L6 μ0) S' := by
  rw [L6_new S t, L6_new S' t']
  exact Hs_inv_lin ΘYb (mvY2_invB μ0) σ σ' S S' hS hS' hσ

/-! ### The law of the edge -/

variable (μ0) in
lemma L6_mv0 : SameLaw (L6 μ0) (lin kmXY) (mv0 μ0) (lin kmXY) :=
  (extM_sameLaw_old (lin kmXY) (lin_ovr_out kmXY {4, 5} (by decide))).trans (mvX2_XY μ0)

lemma mv0_XY : SameLaw (mv0 μ0) (lin kmXY) μ0 (fun e => ![e.1, e.2]) := by
  intro d
  unfold mv0
  rw [map_mass]
  apply μ0.mass_congr
  intro e _
  funext i
  fin_cases i <;> simp [lin, evalv6, kmXY, emb6]

/-- A named set equivalent to `(X, Y)` has the entropy of the edge law. -/
theorem L6_XY (T : Finset (Fin N)) (σ : Fin 2 → Fin N) (hT : T = Finset.univ.image σ)
    (hσ : ∀ r, vec (σ r) = kmXY r) : Hs vec (L6 μ0) T = μ0.H id := by
  rw [Hs_eq_H_lin σ T hT]
  have e : (lin (fun r => vec (σ r)) : (Fin 6 → G) → Fin 2 → G) = lin kmXY := by
    funext ω r
    simp only [lin, hσ]
  rw [e, ((L6_mv0 μ0).trans mv0_XY).H_eq]
  apply μ0.H_eq_of_det (fun t => (t 0, t 1)) (fun e => ![e.1, e.2])
  · intro e _
    rfl
  · intro e _
    funext i
    fin_cases i <;> rfl

/-- On `L6`, any form that agrees with the `i`-th row of `kmXY` has the law of that endpoint. -/
lemma L6_lawXY (i : Fin 2) :
    SameLaw (L6 μ0) (evalv (kmXY i)) μ0 (fun e => ![e.1, e.2] i) :=
  (((L6_mv0 μ0).trans mv0_XY).comp (fun t => t i))

lemma L6_lawX : SameLaw (L6 μ0) (evalv ![1, 0, 0, 0, 0, 0]) μ0 Prod.fst := by
  have h := L6_lawXY (μ0 := μ0) 0
  intro d
  have e1 : (evalv (kmXY 0) : (Fin 6 → G) → G) = evalv ![1, 0, 0, 0, 0, 0] := by
    funext ω
    rfl
  rw [← e1]
  exact h d

lemma L6_lawY : SameLaw (L6 μ0) (evalv ![0, 1, 0, 0, 0, 0]) μ0 Prod.snd := by
  have h := L6_lawXY (μ0 := μ0) 1
  intro d
  have e1 : (evalv (kmXY 1) : (Fin 6 → G) → G) = evalv ![0, 1, 0, 0, 0, 0] := by
    funext ω
    rfl
  rw [← e1]
  exact h d

/-- The moved endpoint `X' = X - C + C'` has the law of `X`. -/
lemma L6_lawXp : SameLaw (L6 μ0) (evalv ![1, 0, -1, 1, 0, 0]) μ0 Prod.fst := by
  have h1 : SameLaw (L6 μ0) (evalv ![1, 0, -1, 1, 0, 0]) (mvX2 μ0)
      (evalv ![1, 0, -1, 1, 0, 0]) :=
    extM_sameLaw_old _ (fun ω v => evalv_ovr_out _ _ ω v (by decide))
  have h2 : SameLaw (mvX2 μ0) (evalv ![1, 0, -1, 1, 0, 0]) (mvX2 μ0)
      (evalv ![1, 0, 0, 0, 0, 0]) := by
    have := ((mvX2_invA μ0).sameLaw (evalv ![1, 0, 0, 0, 0, 0])).symm
    refine this.congr_left ?_
    intro ω _
    simp [lin, evalv6, ΘXa]
  have h3 : SameLaw (mvX2 μ0) (evalv ![1, 0, 0, 0, 0, 0]) (L6 μ0)
      (evalv ![1, 0, 0, 0, 0, 0]) :=
    (extM_sameLaw_old _ (fun ω v => evalv_ovr_out _ _ ω v (by decide))).symm
  exact ((h1.trans h2).trans h3).trans L6_lawX

/-- The moved endpoint `Y' = Y - E + E'` has the law of `Y`. -/
lemma L6_lawYp : SameLaw (L6 μ0) (evalv ![0, 1, 0, 0, -1, 1]) μ0 Prod.snd := by
  have h1 : SameLaw (L6 μ0) (evalv ![0, 1, 0, 0, -1, 1]) (mvY2 μ0)
      (evalv ![0, 1, 0, 0, -1, 1]) :=
    extM_sameLaw_snd' _ _ (fun x _ y _ hk => by
      have k0 : x 0 = y 0 := by simpa [lin, evalv6, kmXY] using congrFun hk 0
      have k1 : x 1 = y 1 := by simpa [lin, evalv6, kmXY] using congrFun hk 1
      simp [evalv6, ovr, k1])
  have h2 : SameLaw (mvY2 μ0) (evalv ![0, 1, 0, 0, -1, 1]) (mvY2 μ0)
      (evalv ![0, 1, 0, 0, 0, 0]) := by
    have := ((mvY2_invA μ0).sameLaw (evalv ![0, 1, 0, 0, 0, 0])).symm
    refine this.congr_left ?_
    intro ω _
    simp [lin, evalv6, ΘYa]
  have h3 : SameLaw (mvY2 μ0) (evalv ![0, 1, 0, 0, 0, 0]) (L6 μ0)
      (evalv ![0, 1, 0, 0, 0, 0]) :=
    (extM_sameLaw_snd' _ _ (fun x _ y _ hk => by
      have k1 : x 1 = y 1 := by simpa [lin, evalv6, kmXY] using congrFun hk 1
      simp [evalv6, ovr, k1])).symm
  exact ((h1.trans h2).trans h3).trans L6_lawY

/-! ### Edges and values in `A` -/

variable {E : Finset (G × G)} {A : Finset G}

lemma L6_memA (hE : ∀ e ∈ μ0.s, e ∈ E) (hEA : E ⊆ A ×ˢ A) {ω : Fin 6 → G}
    (hω : ω ∈ (L6 μ0).s) :
    ω 0 ∈ A ∧ ω 1 ∈ A ∧ ω 2 ∈ A ∧ ω 3 ∈ A ∧ ω 0 - ω 2 + ω 3 ∈ A ∧ ω 4 ∈ A ∧ ω 5 ∈ A ∧
      ω 1 - ω 4 + ω 5 ∈ A := by
  have h := L6_supp hE hω
  have m : ∀ {x y : G}, (x, y) ∈ E → x ∈ A ∧ y ∈ A := fun hxy => Finset.mem_product.1 (hEA hxy)
  exact ⟨(m h.1).1, (m h.1).2, (m h.2.1).1, (m h.2.2.1).1, (m h.2.2.2.1).1, (m h.2.2.2.2.1).2,
    (m h.2.2.2.2.2.1).2, (m h.2.2.2.2.2.2).2⟩

lemma val6 (n : Fin N) (ω : Fin 6 → G) : val vec n ω =
    vec n 0 • ω 0 + vec n 1 • ω 1 + vec n 2 • ω 2 + vec n 3 • ω 3 + vec n 4 • ω 4 +
      vec n 5 • ω 5 := evalv6 _ _

theorem inA_X (hE : ∀ e ∈ μ0.s, e ∈ E) (hEA : E ⊆ A ×ˢ A) (n : Fin N)
    (h : vec n = ![1, 0, 0, 0, 0, 0]) : InA vec (L6 μ0) A n := fun ω hω => by
  rw [val6, h]; simpa using (L6_memA hE hEA hω).1
theorem inA_Y (hE : ∀ e ∈ μ0.s, e ∈ E) (hEA : E ⊆ A ×ˢ A) (n : Fin N)
    (h : vec n = ![0, 1, 0, 0, 0, 0]) : InA vec (L6 μ0) A n := fun ω hω => by
  rw [val6, h]; simpa using (L6_memA hE hEA hω).2.1
theorem inA_C (hE : ∀ e ∈ μ0.s, e ∈ E) (hEA : E ⊆ A ×ˢ A) (n : Fin N)
    (h : vec n = ![0, 0, 1, 0, 0, 0]) : InA vec (L6 μ0) A n := fun ω hω => by
  rw [val6, h]; simpa using (L6_memA hE hEA hω).2.2.1
theorem inA_Cp (hE : ∀ e ∈ μ0.s, e ∈ E) (hEA : E ⊆ A ×ˢ A) (n : Fin N)
    (h : vec n = ![0, 0, 0, 1, 0, 0]) : InA vec (L6 μ0) A n := fun ω hω => by
  rw [val6, h]; simpa using (L6_memA hE hEA hω).2.2.2.1
theorem inA_Xp (hE : ∀ e ∈ μ0.s, e ∈ E) (hEA : E ⊆ A ×ˢ A) (n : Fin N)
    (h : vec n = ![1, 0, -1, 1, 0, 0]) : InA vec (L6 μ0) A n := fun ω hω => by
  rw [val6, h]
  have := (L6_memA hE hEA hω).2.2.2.2.1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_smul, zero_smul,
    add_zero, neg_smul]
  convert this using 1
  abel
theorem inA_E (hE : ∀ e ∈ μ0.s, e ∈ E) (hEA : E ⊆ A ×ˢ A) (n : Fin N)
    (h : vec n = ![0, 0, 0, 0, 1, 0]) : InA vec (L6 μ0) A n := fun ω hω => by
  rw [val6, h]; simpa using (L6_memA hE hEA hω).2.2.2.2.2.1
theorem inA_Ep (hE : ∀ e ∈ μ0.s, e ∈ E) (hEA : E ⊆ A ×ˢ A) (n : Fin N)
    (h : vec n = ![0, 0, 0, 0, 0, 1]) : InA vec (L6 μ0) A n := fun ω hω => by
  rw [val6, h]; simpa using (L6_memA hE hEA hω).2.2.2.2.2.2.1
theorem inA_Yp (hE : ∀ e ∈ μ0.s, e ∈ E) (hEA : E ⊆ A ×ˢ A) (n : Fin N)
    (h : vec n = ![0, 1, 0, 0, -1, 1]) : InA vec (L6 μ0) A n := fun ω hω => by
  rw [val6, h]
  have := (L6_memA hE hEA hω).2.2.2.2.2.2.2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_smul, zero_smul,
    add_zero, zero_add, neg_smul]
  convert this using 1
  abel

/-- The seven edges, for named forms equal to the endpoints. -/
theorem edgeL6 (hE : ∀ e ∈ μ0.s, e ∈ E) (p q : Fin N)
    (h : (vec p = ![1, 0, 0, 0, 0, 0] ∧ vec q = ![0, 1, 0, 0, 0, 0]) ∨
      (vec p = ![0, 0, 1, 0, 0, 0] ∧ vec q = ![0, 1, 0, 0, 0, 0]) ∨
      (vec p = ![0, 0, 0, 1, 0, 0] ∧ vec q = ![0, 1, 0, 0, 0, 0]) ∨
      (vec p = ![1, 0, -1, 1, 0, 0] ∧ vec q = ![0, 1, 0, 0, 0, 0]) ∨
      (vec p = ![1, 0, 0, 0, 0, 0] ∧ vec q = ![0, 0, 0, 0, 1, 0]) ∨
      (vec p = ![1, 0, 0, 0, 0, 0] ∧ vec q = ![0, 0, 0, 0, 0, 1]) ∨
      (vec p = ![1, 0, 0, 0, 0, 0] ∧ vec q = ![0, 1, 0, 0, -1, 1])) :
    EdgeIn vec E (L6 μ0) p q := fun ω hω => by
  have s := L6_supp hE hω
  simp only [val, evalv6]
  rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
    rw [hp, hq] <;> simp
  · exact s.1
  · exact s.2.1
  · exact s.2.2.1
  · convert s.2.2.2.1 using 2
    abel
  · exact s.2.2.2.2.1
  · exact s.2.2.2.2.2.1
  · convert s.2.2.2.2.2.2 using 2
    abel

end FP
