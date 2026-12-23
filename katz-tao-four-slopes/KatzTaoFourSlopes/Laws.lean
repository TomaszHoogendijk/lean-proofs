import KatzTaoFourSlopes.Lin

/-!
# The laws used by the certificate, proved from the construction

Every probability fact that the certificate uses is derived here from the joint law
`stZ7 μ0` built in `Construction.lean`. The facts are stated for tuples of linear forms
(`lin`), at the final stage, so that `sameLaw_lin` produces each certificate law by an
integer matrix that `decide` checks.
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false

namespace KT

open FinDist

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-! ### Values of the basic forms -/

lemma ev_A (ω : Fin 10 → G) : evalv (vec nA) ω = ω 0 := evalv_unit _ 0 (by decide) ω
lemma ev_U (ω : Fin 10 → G) : evalv (vec nU) ω = ω 1 := evalv_unit _ 1 (by decide) ω
lemma ev_V (ω : Fin 10 → G) : evalv (vec nV) ω = ω 2 := evalv_unit _ 2 (by decide) ω
lemma ev_W (ω : Fin 10 → G) : evalv (vec nW) ω = ω 3 := evalv_unit _ 3 (by decide) ω
lemma ev_Z2 (ω : Fin 10 → G) : evalv (vec nZ2) ω = ω 4 := evalv_unit _ 4 (by decide) ω
lemma ev_Z3 (ω : Fin 10 → G) : evalv (vec nZ3) ω = ω 5 := evalv_unit _ 5 (by decide) ω
lemma ev_Z4 (ω : Fin 10 → G) : evalv (vec nZ4) ω = ω 6 := evalv_unit _ 6 (by decide) ω
lemma ev_Z5 (ω : Fin 10 → G) : evalv (vec nZ5) ω = ω 7 := evalv_unit _ 7 (by decide) ω
lemma ev_Z6 (ω : Fin 10 → G) : evalv (vec nZ6) ω = ω 8 := evalv_unit _ 8 (by decide) ω
lemma ev_Z7 (ω : Fin 10 → G) : evalv (vec nZ7) ω = ω 9 := evalv_unit _ 9 (by decide) ω

lemma ev_L (ω : Fin 10 → G) : evalv (vec nL) ω = Lf ω := by
  rw [show vec nL = vec nA + vec nV - vec nW by decide, evalv_sub, evalv_add, ev_A, ev_V, ev_W]
  rfl

lemma ev_B (ω : Fin 10 → G) : evalv (vec nB) ω = ω 0 + 2 • ω 2 - 2 • ω 3 := by
  rw [show vec nB = vec nA + (2 : ℤ) • vec nV - (2 : ℤ) • vec nW by decide, evalv_sub, evalv_add,
    evalv_zsmul, evalv_zsmul, ev_A, ev_V, ev_W]
  simp only [two_zsmul, two_nsmul]

lemma ev_Zs (ω : Fin 10 → G) : evalv (vec nZ) ω = ω 0 + 2 • ω 2 := by
  rw [show vec nZ = vec nA + (2 : ℤ) • vec nV by decide, evalv_add, evalv_zsmul, ev_A, ev_V]
  simp only [two_zsmul, two_nsmul]

lemma lin2 (a b : Fin NN) (fa fb : (Fin 10 → G) → G) (ha : ∀ ω, evalv (vec a) ω = fa ω)
    (hb : ∀ ω, evalv (vec b) ω = fb ω) :
    (lin ![vec a, vec b] : (Fin 10 → G) → Fin 2 → G) = fun ω => ![fa ω, fb ω] := by
  funext ω i
  fin_cases i <;> simp [lin, ha, hb]

lemma lin3 (a b c : Fin NN) (fa fb fc : (Fin 10 → G) → G) (ha : ∀ ω, evalv (vec a) ω = fa ω)
    (hb : ∀ ω, evalv (vec b) ω = fb ω) (hc : ∀ ω, evalv (vec c) ω = fc ω) :
    (lin ![vec a, vec b, vec c] : (Fin 10 → G) → Fin 3 → G) = fun ω => ![fa ω, fb ω, fc ω] := by
  funext ω i
  fin_cases i <;> simp [lin, ha, hb, hc]

lemma lin4 (a b c d : Fin NN) (fa fb fc fd : (Fin 10 → G) → G)
    (ha : ∀ ω, evalv (vec a) ω = fa ω) (hb : ∀ ω, evalv (vec b) ω = fb ω)
    (hc : ∀ ω, evalv (vec c) ω = fc ω) (hd : ∀ ω, evalv (vec d) ω = fd ω) :
    (lin ![vec a, vec b, vec c, vec d] : (Fin 10 → G) → Fin 4 → G) =
      fun ω => ![fa ω, fb ω, fc ω, fd ω] := by
  funext ω i
  fin_cases i <;> simp [lin, ha, hb, hc, hd]

/-! ### Passing to the final stage -/

/-- `X` does not read the coordinates from `m` on. -/
def Inv {δ : Type*} (m : ℕ) (X : (Fin 10 → G) → δ) : Prop :=
  ∀ (ω : Fin 10 → G) (k : Fin 10) (v : G), m ≤ k.val → X (update ω k v) = X ω

lemma Inv.mono {δ : Type*} {m m' : ℕ} {X : (Fin 10 → G) → δ} (h : Inv m X) (hm : m ≤ m') :
    Inv m' X :=
  fun ω k v hk => h ω k v (le_trans hm hk)

/-- The rows of `M` vanish from coordinate `m` on. -/
abbrev Low {p : ℕ} (m : ℕ) (M : Fin p → Fin 10 → ℤ) : Prop :=
  ∀ (i : Fin p) (k : Fin 10), m ≤ k.val → M i k = 0

/-- The forms named in `S` vanish from coordinate `m` on. -/
abbrev LowS (m : ℕ) (S : Finset (Fin NN)) : Prop :=
  ∀ n ∈ S, ∀ k : Fin 10, m ≤ k.val → vec n k = 0

lemma inv_lin {p m : ℕ} {M : Fin p → Fin 10 → ℤ} (h : Low m M) : Inv m (lin (G := G) M) :=
  fun ω k v hk => lin_update M k (fun i => h i k hk) ω v

lemma inv_tup {m : ℕ} {S : Finset (Fin NN)} (h : LowS m S) : Inv m (tup (G := G) vec S) :=
  fun ω k v hk => tup_update (fun n hn => h n hn k hk) ω v

variable (μ0 : FinDist (G × G))

section toF

variable {δ : Type*} [DecidableEq δ]

theorem toF_Z6 (X : (Fin 10 → G) → δ) (hX : Inv 9 X) : SameLaw (stZ7 μ0) X (stZ6 μ0) X :=
  ext_sameLaw_old X (fun ω v => hX ω 9 v (by decide))

theorem toF_Z5 (X : (Fin 10 → G) → δ) (hX : Inv 8 X) : SameLaw (stZ7 μ0) X (stZ5 μ0) X :=
  (toF_Z6 μ0 X (hX.mono (by decide))).trans (ext_sameLaw_old X (fun ω v => hX ω 8 v (by decide)))

theorem toF_Z4 (X : (Fin 10 → G) → δ) (hX : Inv 7 X) : SameLaw (stZ7 μ0) X (stZ4 μ0) X :=
  (toF_Z5 μ0 X (hX.mono (by decide))).trans (ext_sameLaw_old X (fun ω v => hX ω 7 v (by decide)))

theorem toF_Z3 (X : (Fin 10 → G) → δ) (hX : Inv 6 X) : SameLaw (stZ7 μ0) X (stZ3 μ0) X :=
  (toF_Z4 μ0 X (hX.mono (by decide))).trans (ext_sameLaw_old X (fun ω v => hX ω 6 v (by decide)))

theorem toF_Z2 (X : (Fin 10 → G) → δ) (hX : Inv 5 X) : SameLaw (stZ7 μ0) X (stZ2 μ0) X :=
  (toF_Z3 μ0 X (hX.mono (by decide))).trans (ext_sameLaw_old X (fun ω v => hX ω 5 v (by decide)))

theorem toF_W (X : (Fin 10 → G) → δ) (hX : Inv 4 X) : SameLaw (stZ7 μ0) X (stW μ0) X :=
  (toF_Z2 μ0 X (hX.mono (by decide))).trans (ext_sameLaw_old X (fun ω v => hX ω 4 v (by decide)))

theorem toF_V (X : (Fin 10 → G) → δ) (hX : Inv 3 X) : SameLaw (stZ7 μ0) X (stV μ0) X :=
  (toF_W μ0 X (hX.mono (by decide))).trans (ext_sameLaw_old X (fun ω v => hX ω 3 v (by decide)))

theorem toF_A (X : (Fin 10 → G) → δ) (hX : Inv 2 X) : SameLaw (stZ7 μ0) X (stA μ0) X :=
  (toF_V μ0 X (hX.mono (by decide))).trans (ext_sameLaw_old X (fun ω v => hX ω 2 v (by decide)))

end toF

/-! ### Entropies of named sets at the final stage -/

theorem Hs_Z7_eq (S : Finset (Fin NN)) {μ : FinDist (Fin 10 → G)}
    (h : SameLaw (stZ7 μ0) (tup vec S) μ (tup vec S)) : Hs vec (stZ7 μ0) S = Hs vec μ S :=
  h.H_eq

/-! ### The original pair: stages A and V -/

theorem stA_AU : SameLaw (stA μ0) (lin ![vec nA, vec nU]) μ0 (fun e => ![e.1, e.2]) := by
  rw [lin2 nA nU (fun ω => ω 0) (fun ω => ω 1) ev_A ev_U]
  refine (sameLaw_map μ0 embAU (fun ω => ![ω 0, ω 1])).congr_right ?_
  intro e _
  simp [embAU]

theorem stV_AV : SameLaw (stV μ0) (lin ![vec nA, vec nV]) μ0 (fun e => ![e.1, e.2]) := by
  rw [lin2 nA nV (fun ω => ω 0) (fun ω => ω 2) ev_A ev_V]
  exact ext_sameLaw_new (f := fun ω : Fin 10 → G => ω 0) (k := 2)
    (fun ω v => update_of_ne (show (0 : Fin 10) ≠ 2 by decide) v ω) (fun p => ![p.1, p.2])

/-- `(A, U)` has the original law. -/
theorem F_AU : SameLaw (stZ7 μ0) (lin ![vec nA, vec nU]) μ0 (fun e => ![e.1, e.2]) :=
  (toF_A μ0 _ (inv_lin (by decide))).trans (stA_AU μ0)

/-- `(A, V)` has the original law. -/
theorem F_AV : SameLaw (stZ7 μ0) (lin ![vec nA, vec nV]) μ0 (fun e => ![e.1, e.2]) :=
  (toF_V μ0 _ (inv_lin (by decide))).trans (stV_AV μ0)

theorem F_pair : SameLaw (stZ7 μ0) (lin ![vec nA, vec nU]) (stZ7 μ0) (lin ![vec nA, vec nV]) :=
  (F_AU μ0).trans (F_AV μ0).symm

/-! ### Stage W: the exchange symmetry -/

theorem stW_swapLin : SameLaw (stW μ0) (lin ![vec nB, vec nU, vec nW, vec nV])
    (stW μ0) (lin ![vec nA, vec nU, vec nV, vec nW]) := by
  rw [lin4 nB nU nW nV (fun ω => ω 0 + 2 • ω 2 - 2 • ω 3) (fun ω => ω 1) (fun ω => ω 3)
      (fun ω => ω 2) ev_B ev_U ev_W ev_V,
    lin4 nA nU nV nW (fun ω => ω 0) (fun ω => ω 1) (fun ω => ω 2) (fun ω => ω 3)
      ev_A ev_U ev_V ev_W]
  exact stW_swap μ0 (fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2])

/-- Exchanging `(A, V)` with `(B, W)` preserves the joint law. -/
theorem F_swap : SameLaw (stZ7 μ0) (lin ![vec nA, vec nU, vec nV, vec nW])
    (stZ7 μ0) (lin ![vec nB, vec nU, vec nW, vec nV]) :=
  (toF_W μ0 _ (inv_lin (by decide))).trans
    ((stW_swapLin μ0).symm.trans (toF_W μ0 _ (inv_lin (by decide))).symm)

/-- `K = B + W` has the law of `J = A + U`. -/
theorem F_KJ : SameLaw (stZ7 μ0) (lin ![vec nK]) (stZ7 μ0) (lin ![vec nJ]) :=
  (sameLaw_lin (F_swap μ0) ![![1, 0, 1, 0]] (P := ![vec nT1]) (P' := ![vec nK])
      (by decide) (by decide)).symm.trans
    (sameLaw_lin (F_pair μ0) ![![1, 1]] (P := ![vec nJ]) (P' := ![vec nT1])
      (by decide) (by decide)).symm

/-- `(V, W)` is reversible given `L`. -/
theorem F_LVW : SameLaw (stZ7 μ0) (lin ![vec nL, vec nV, vec nW])
    (stZ7 μ0) (lin ![vec nL, vec nW, vec nV]) :=
  sameLaw_lin (F_swap μ0) ![![1, 0, 1, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]] (by decide) (by decide)

/-! ### The walk steps -/

theorem step_edge (μ : FinDist (Fin 10 → G)) (k' k : Fin 10) (h : Compat μ0 μ k')
    (hk0 : k ≠ 0) (hk2 : k ≠ 2) (hk3 : k ≠ 3) (hkk : k' ≠ k) (zp zn : Fin NN)
    (hzp : ∀ ω : Fin 10 → G, evalv (vec zp) ω = ω k')
    (hzn : ∀ ω : Fin 10 → G, evalv (vec zn) ω = ω k) :
    SameLaw (step μ0 μ k' k h) (lin ![vec nL, vec zp, vec zn])
      (stW μ0) (lin ![vec nL, vec nV, vec nW]) := by
  rw [lin3 nL zp zn Lf (fun ω => ω k') (fun ω => ω k) ev_L hzp hzn,
    lin3 nL nV nW Lf (fun ω => ω 2) (fun ω => ω 3) ev_L ev_V ev_W]
  exact step_sameLaw_new μ0 μ k' k h hk0 hk2 hk3 hkk (fun t => ![t.1.1, t.1.2, t.2])

/-- Each step `(L, Zⱼ₋₁, Zⱼ)` has the law of `(L, V, W)`. -/
theorem F_edge2 : SameLaw (stZ7 μ0) (lin ![vec nL, vec nW, vec nZ2])
    (stZ7 μ0) (lin ![vec nL, vec nV, vec nW]) :=
  (toF_Z2 μ0 _ (inv_lin (by decide))).trans
    ((step_edge μ0 (stW μ0) 3 4 (compat_W μ0) (by decide) (by decide) (by decide) (by decide)
      nW nZ2 ev_W ev_Z2).trans (toF_W μ0 _ (inv_lin (by decide))).symm)

theorem F_edge3 : SameLaw (stZ7 μ0) (lin ![vec nL, vec nZ2, vec nZ3])
    (stZ7 μ0) (lin ![vec nL, vec nV, vec nW]) :=
  (toF_Z3 μ0 _ (inv_lin (by decide))).trans
    ((step_edge μ0 (stZ2 μ0) 4 5 (compat_Z2 μ0) (by decide) (by decide) (by decide) (by decide)
      nZ2 nZ3 ev_Z2 ev_Z3).trans (toF_W μ0 _ (inv_lin (by decide))).symm)

theorem F_edge4 : SameLaw (stZ7 μ0) (lin ![vec nL, vec nZ3, vec nZ4])
    (stZ7 μ0) (lin ![vec nL, vec nV, vec nW]) :=
  (toF_Z4 μ0 _ (inv_lin (by decide))).trans
    ((step_edge μ0 (stZ3 μ0) 5 6 (compat_Z3 μ0) (by decide) (by decide) (by decide) (by decide)
      nZ3 nZ4 ev_Z3 ev_Z4).trans (toF_W μ0 _ (inv_lin (by decide))).symm)

theorem F_edge5 : SameLaw (stZ7 μ0) (lin ![vec nL, vec nZ4, vec nZ5])
    (stZ7 μ0) (lin ![vec nL, vec nV, vec nW]) :=
  (toF_Z5 μ0 _ (inv_lin (by decide))).trans
    ((step_edge μ0 (stZ4 μ0) 6 7 (compat_Z4 μ0) (by decide) (by decide) (by decide) (by decide)
      nZ4 nZ5 ev_Z4 ev_Z5).trans (toF_W μ0 _ (inv_lin (by decide))).symm)

theorem F_edge6 : SameLaw (stZ7 μ0) (lin ![vec nL, vec nZ5, vec nZ6])
    (stZ7 μ0) (lin ![vec nL, vec nV, vec nW]) :=
  (toF_Z6 μ0 _ (inv_lin (by decide))).trans
    ((step_edge μ0 (stZ5 μ0) 7 8 (compat_Z5 μ0) (by decide) (by decide) (by decide) (by decide)
      nZ5 nZ6 ev_Z5 ev_Z6).trans (toF_W μ0 _ (inv_lin (by decide))).symm)

theorem F_edge7 : SameLaw (stZ7 μ0) (lin ![vec nL, vec nZ6, vec nZ7])
    (stZ7 μ0) (lin ![vec nL, vec nV, vec nW]) :=
  (step_edge μ0 (stZ6 μ0) 8 9 (compat_Z6 μ0) (by decide) (by decide) (by decide) (by decide)
      nZ6 nZ7 ev_Z6 ev_Z7).trans (toF_W μ0 _ (inv_lin (by decide))).symm

/-! ### Lags: the walk seen from `W` versus from `V` -/

lemma phi_inv (a k : Fin 10) (hk0 : k ≠ 0) (hk2 : k ≠ 2) (hk3 : k ≠ 3) (hak : a ≠ k)
    (ω : Fin 10 → G) (v : G) :
    (fun ω : Fin 10 → G => (ω a, Lf ω)) (update ω k v) = (ω a, Lf ω) := by
  simp only [update_of_ne hak, Lf_update ω k v hk0 hk2 hk3]

/-- `((W, L), Z₂)` at stage 2 has the law of `((V, L), W)` at stage W. -/
theorem lag2 : SameLaw (stZ2 μ0) (fun ω => ((ω 3, Lf ω), ω 4))
    (stW μ0) (fun ω => ((ω 2, Lf ω), ω 3)) :=
  step_sameLaw_new μ0 (stW μ0) 3 4 (compat_W μ0) (by decide) (by decide) (by decide) (by decide)
    (fun t => ((t.1.2, t.1.1), t.2))

theorem lag3 : SameLaw (stZ3 μ0) (fun ω => ((ω 3, Lf ω), ω 5))
    (stZ2 μ0) (fun ω => ((ω 2, Lf ω), ω 4)) :=
  ext_sameLaw_congr (fun ω => (ω 3, Lf ω)) (fun ω => (ω 2, Lf ω))
    (phi_inv 3 5 (by decide) (by decide) (by decide) (by decide))
    (phi_inv 2 4 (by decide) (by decide) (by decide) (by decide))
    ((lag2 μ0).comp (fun t => (t.1, (t.1.2, t.2))))

theorem lag4 : SameLaw (stZ4 μ0) (fun ω => ((ω 3, Lf ω), ω 6))
    (stZ3 μ0) (fun ω => ((ω 2, Lf ω), ω 5)) :=
  ext_sameLaw_congr (fun ω => (ω 3, Lf ω)) (fun ω => (ω 2, Lf ω))
    (phi_inv 3 6 (by decide) (by decide) (by decide) (by decide))
    (phi_inv 2 5 (by decide) (by decide) (by decide) (by decide))
    ((lag3 μ0).comp (fun t => (t.1, (t.1.2, t.2))))

theorem lag5 : SameLaw (stZ5 μ0) (fun ω => ((ω 3, Lf ω), ω 7))
    (stZ4 μ0) (fun ω => ((ω 2, Lf ω), ω 6)) :=
  ext_sameLaw_congr (fun ω => (ω 3, Lf ω)) (fun ω => (ω 2, Lf ω))
    (phi_inv 3 7 (by decide) (by decide) (by decide) (by decide))
    (phi_inv 2 6 (by decide) (by decide) (by decide) (by decide))
    ((lag4 μ0).comp (fun t => (t.1, (t.1.2, t.2))))

theorem lag6 : SameLaw (stZ6 μ0) (fun ω => ((ω 3, Lf ω), ω 8))
    (stZ5 μ0) (fun ω => ((ω 2, Lf ω), ω 7)) :=
  ext_sameLaw_congr (fun ω => (ω 3, Lf ω)) (fun ω => (ω 2, Lf ω))
    (phi_inv 3 8 (by decide) (by decide) (by decide) (by decide))
    (phi_inv 2 7 (by decide) (by decide) (by decide) (by decide))
    ((lag5 μ0).comp (fun t => (t.1, (t.1.2, t.2))))

theorem lag7 : SameLaw (stZ7 μ0) (fun ω => ((ω 3, Lf ω), ω 9))
    (stZ6 μ0) (fun ω => ((ω 2, Lf ω), ω 8)) :=
  ext_sameLaw_congr (fun ω => (ω 3, Lf ω)) (fun ω => (ω 2, Lf ω))
    (phi_inv 3 9 (by decide) (by decide) (by decide) (by decide))
    (phi_inv 2 8 (by decide) (by decide) (by decide) (by decide))
    ((lag6 μ0).comp (fun t => (t.1, (t.1.2, t.2))))

/-! ### Two steps apart: the walk seen from `Z₂` versus from `V` -/

theorem s2_3 : SameLaw (stZ3 μ0) (fun ω => ((ω 4, Lf ω), ω 5))
    (stW μ0) (fun ω => ((ω 2, Lf ω), ω 3)) :=
  step_sameLaw_new μ0 (stZ2 μ0) 4 5 (compat_Z2 μ0) (by decide) (by decide) (by decide) (by decide)
    (fun t => ((t.1.2, t.1.1), t.2))

theorem s2_4 : SameLaw (stZ4 μ0) (fun ω => ((ω 4, Lf ω), ω 6))
    (stZ2 μ0) (fun ω => ((ω 2, Lf ω), ω 4)) :=
  ext_sameLaw_congr (fun ω => (ω 4, Lf ω)) (fun ω => (ω 2, Lf ω))
    (phi_inv 4 6 (by decide) (by decide) (by decide) (by decide))
    (phi_inv 2 4 (by decide) (by decide) (by decide) (by decide))
    ((s2_3 μ0).comp (fun t => (t.1, (t.1.2, t.2))))

theorem s2_5 : SameLaw (stZ5 μ0) (fun ω => ((ω 4, Lf ω), ω 7))
    (stZ3 μ0) (fun ω => ((ω 2, Lf ω), ω 5)) :=
  ext_sameLaw_congr (fun ω => (ω 4, Lf ω)) (fun ω => (ω 2, Lf ω))
    (phi_inv 4 7 (by decide) (by decide) (by decide) (by decide))
    (phi_inv 2 5 (by decide) (by decide) (by decide) (by decide))
    ((s2_4 μ0).comp (fun t => (t.1, (t.1.2, t.2))))

theorem s2_6 : SameLaw (stZ6 μ0) (fun ω => ((ω 4, Lf ω), ω 8))
    (stZ4 μ0) (fun ω => ((ω 2, Lf ω), ω 6)) :=
  ext_sameLaw_congr (fun ω => (ω 4, Lf ω)) (fun ω => (ω 2, Lf ω))
    (phi_inv 4 8 (by decide) (by decide) (by decide) (by decide))
    (phi_inv 2 6 (by decide) (by decide) (by decide) (by decide))
    ((s2_5 μ0).comp (fun t => (t.1, (t.1.2, t.2))))

theorem s2_7 : SameLaw (stZ7 μ0) (fun ω => ((ω 4, Lf ω), ω 9))
    (stZ5 μ0) (fun ω => ((ω 2, Lf ω), ω 7)) :=
  ext_sameLaw_congr (fun ω => (ω 4, Lf ω)) (fun ω => (ω 2, Lf ω))
    (phi_inv 4 9 (by decide) (by decide) (by decide) (by decide))
    (phi_inv 2 7 (by decide) (by decide) (by decide) (by decide))
    ((s2_6 μ0).comp (fun t => (t.1, (t.1.2, t.2))))

lemma toLin3 {μ μ' : FinDist (Fin 10 → G)} (a b c a' b' c' : Fin NN)
    (fa fc fa' fc' : (Fin 10 → G) → G) (ha : ∀ ω, evalv (vec a) ω = fa ω)
    (hb : ∀ ω : Fin 10 → G, evalv (vec b) ω = Lf ω) (hc : ∀ ω, evalv (vec c) ω = fc ω)
    (ha' : ∀ ω, evalv (vec a') ω = fa' ω) (hb' : ∀ ω : Fin 10 → G, evalv (vec b') ω = Lf ω)
    (hc' : ∀ ω, evalv (vec c') ω = fc' ω)
    (h : SameLaw μ (fun ω => ((fa ω, Lf ω), fc ω)) μ' (fun ω => ((fa' ω, Lf ω), fc' ω))) :
    SameLaw μ (lin ![vec a, vec b, vec c]) μ' (lin ![vec a', vec b', vec c']) := by
  rw [lin3 a b c fa Lf fc ha hb hc, lin3 a' b' c' fa' Lf fc' ha' hb' hc']
  exact h.comp (fun t => ![t.1.1, t.1.2, t.2])

/-- `(W, L, Zⱼ)` has the law of `(V, L, Zⱼ₋₁)`. -/
theorem F_lag2 : SameLaw (stZ7 μ0) (lin ![vec nW, vec nL, vec nZ2])
    (stZ7 μ0) (lin ![vec nV, vec nL, vec nW]) :=
  (toF_Z2 μ0 _ (inv_lin (by decide))).trans
    ((toLin3 nW nL nZ2 nV nL nW _ _ _ _ ev_W ev_L ev_Z2 ev_V ev_L ev_W (lag2 μ0)).trans
      (toF_W μ0 _ (inv_lin (by decide))).symm)

theorem F_lag3 : SameLaw (stZ7 μ0) (lin ![vec nW, vec nL, vec nZ3])
    (stZ7 μ0) (lin ![vec nV, vec nL, vec nZ2]) :=
  (toF_Z3 μ0 _ (inv_lin (by decide))).trans
    ((toLin3 nW nL nZ3 nV nL nZ2 _ _ _ _ ev_W ev_L ev_Z3 ev_V ev_L ev_Z2 (lag3 μ0)).trans
      (toF_Z2 μ0 _ (inv_lin (by decide))).symm)

theorem F_lag4 : SameLaw (stZ7 μ0) (lin ![vec nW, vec nL, vec nZ4])
    (stZ7 μ0) (lin ![vec nV, vec nL, vec nZ3]) :=
  (toF_Z4 μ0 _ (inv_lin (by decide))).trans
    ((toLin3 nW nL nZ4 nV nL nZ3 _ _ _ _ ev_W ev_L ev_Z4 ev_V ev_L ev_Z3 (lag4 μ0)).trans
      (toF_Z3 μ0 _ (inv_lin (by decide))).symm)

theorem F_lag5 : SameLaw (stZ7 μ0) (lin ![vec nW, vec nL, vec nZ5])
    (stZ7 μ0) (lin ![vec nV, vec nL, vec nZ4]) :=
  (toF_Z5 μ0 _ (inv_lin (by decide))).trans
    ((toLin3 nW nL nZ5 nV nL nZ4 _ _ _ _ ev_W ev_L ev_Z5 ev_V ev_L ev_Z4 (lag5 μ0)).trans
      (toF_Z4 μ0 _ (inv_lin (by decide))).symm)

theorem F_lag6 : SameLaw (stZ7 μ0) (lin ![vec nW, vec nL, vec nZ6])
    (stZ7 μ0) (lin ![vec nV, vec nL, vec nZ5]) :=
  (toF_Z6 μ0 _ (inv_lin (by decide))).trans
    ((toLin3 nW nL nZ6 nV nL nZ5 _ _ _ _ ev_W ev_L ev_Z6 ev_V ev_L ev_Z5 (lag6 μ0)).trans
      (toF_Z5 μ0 _ (inv_lin (by decide))).symm)

theorem F_lag7 : SameLaw (stZ7 μ0) (lin ![vec nW, vec nL, vec nZ7])
    (stZ7 μ0) (lin ![vec nV, vec nL, vec nZ6]) :=
  (toLin3 nW nL nZ7 nV nL nZ6 _ _ _ _ ev_W ev_L ev_Z7 ev_V ev_L ev_Z6 (lag7 μ0)).trans
    (toF_Z6 μ0 _ (inv_lin (by decide))).symm

/-- `(Z₂, L, Zⱼ)` has the law of `(V, L, Zⱼ₋₂)`. -/
theorem F_s2_3 : SameLaw (stZ7 μ0) (lin ![vec nZ2, vec nL, vec nZ3])
    (stZ7 μ0) (lin ![vec nV, vec nL, vec nW]) :=
  (toF_Z3 μ0 _ (inv_lin (by decide))).trans
    ((toLin3 nZ2 nL nZ3 nV nL nW _ _ _ _ ev_Z2 ev_L ev_Z3 ev_V ev_L ev_W (s2_3 μ0)).trans
      (toF_W μ0 _ (inv_lin (by decide))).symm)

theorem F_s2_4 : SameLaw (stZ7 μ0) (lin ![vec nZ2, vec nL, vec nZ4])
    (stZ7 μ0) (lin ![vec nV, vec nL, vec nZ2]) :=
  (toF_Z4 μ0 _ (inv_lin (by decide))).trans
    ((toLin3 nZ2 nL nZ4 nV nL nZ2 _ _ _ _ ev_Z2 ev_L ev_Z4 ev_V ev_L ev_Z2 (s2_4 μ0)).trans
      (toF_Z2 μ0 _ (inv_lin (by decide))).symm)

theorem F_s2_5 : SameLaw (stZ7 μ0) (lin ![vec nZ2, vec nL, vec nZ5])
    (stZ7 μ0) (lin ![vec nV, vec nL, vec nZ3]) :=
  (toF_Z5 μ0 _ (inv_lin (by decide))).trans
    ((toLin3 nZ2 nL nZ5 nV nL nZ3 _ _ _ _ ev_Z2 ev_L ev_Z5 ev_V ev_L ev_Z3 (s2_5 μ0)).trans
      (toF_Z3 μ0 _ (inv_lin (by decide))).symm)

theorem F_s2_6 : SameLaw (stZ7 μ0) (lin ![vec nZ2, vec nL, vec nZ6])
    (stZ7 μ0) (lin ![vec nV, vec nL, vec nZ4]) :=
  (toF_Z6 μ0 _ (inv_lin (by decide))).trans
    ((toLin3 nZ2 nL nZ6 nV nL nZ4 _ _ _ _ ev_Z2 ev_L ev_Z6 ev_V ev_L ev_Z4 (s2_6 μ0)).trans
      (toF_Z4 μ0 _ (inv_lin (by decide))).symm)

theorem F_s2_7 : SameLaw (stZ7 μ0) (lin ![vec nZ2, vec nL, vec nZ7])
    (stZ7 μ0) (lin ![vec nV, vec nL, vec nZ5]) :=
  (toLin3 nZ2 nL nZ7 nV nL nZ5 _ _ _ _ ev_Z2 ev_L ev_Z7 ev_V ev_L ev_Z5 (s2_7 μ0)).trans
    (toF_Z5 μ0 _ (inv_lin (by decide))).symm

/-! ### Conditional independence of each new coordinate -/

theorem ci_step (μ : FinDist (Fin 10 → G)) (k' k : Fin 10) (h : Compat μ0 μ k')
    (hk0 : k ≠ 0) (hk2 : k ≠ 2) (hk3 : k ≠ 3) (hkk : k' ≠ k) (zp zn : Fin NN)
    (hzp : ∀ ω : Fin 10 → G, evalv (vec zp) ω = ω k')
    (hzn : ∀ ω : Fin 10 → G, evalv (vec zn) ω = ω k)
    (hzC : zn ∉ ({nL, zp} : Finset (Fin NN))) (P : Finset (Fin NN))
    (hP : ∀ n ∈ P, vec n k = 0) :
    Hs vec (step μ0 μ k' k h) (P ∪ {nL, zp}) + Hs vec (step μ0 μ k' k h) ({zn} ∪ {nL, zp})
      - Hs vec (step μ0 μ k' k h) {nL, zp}
      - Hs vec (step μ0 μ k' k h) (P ∪ {zn} ∪ {nL, zp}) = 0 := by
  refine ext_ci_Hs P {nL, zp} zn hP hzn hzC (fun t => (t nL, t zp))
    (fun c n => if n = nL then c.1 else if n = zp then c.2 else 0) ?_ ?_ ?_
  · intro ω
    simp [tup, val, ev_L, hzp]
  · intro ω
    funext n
    by_cases h1 : n = nL
    · subst h1
      simp [tup, val, ev_L]
    · by_cases h2 : n = zp
      · subst h2
        simp [tup, val, hzp, h1]
      · simp [tup, h1, h2]
  · intro ω v
    simp only [Lf_update ω k v hk0 hk2 hk3, update_of_ne hkk]

theorem ci_V (P PC zC PzC : Finset (Fin NN)) (hP : ∀ n ∈ P, vec n 2 = 0)
    (h1 : P ∪ {nA} = PC) (h2 : {nV} ∪ {nA} = zC) (h3 : P ∪ {nV} ∪ {nA} = PzC)
    (l1 : LowS 3 PC) (l2 : LowS 3 zC) (l3 : LowS 3 {nA}) (l4 : LowS 3 PzC) :
    Hs vec (stZ7 μ0) PC + Hs vec (stZ7 μ0) zC - Hs vec (stZ7 μ0) {nA}
      - Hs vec (stZ7 μ0) PzC = 0 := by
  have e := ext_ci_Hs (μ := stA μ0) (ν := μ0) (f := fun ω : Fin 10 → G => ω 0) (g := Prod.fst)
    (hfg := stA_compat μ0) (out := Prod.snd) (k := 2) (vec := vec) P {nA} nV hP ev_V
    (by decide) (fun t => t nA) (fun a n => if n = nA then a else 0)
    (fun ω => by simp [tup, val, ev_A])
    (fun ω => by
      funext n
      by_cases hn : n = nA
      · subst hn
        simp [tup, val, ev_A]
      · simp [tup, hn])
    (fun ω v => update_of_ne (show (0 : Fin 10) ≠ 2 by decide) v ω)
  rw [h1, h2, h3] at e
  rw [Hs_Z7_eq μ0 PC (toF_V μ0 _ (inv_tup l1)), Hs_Z7_eq μ0 zC (toF_V μ0 _ (inv_tup l2)),
    Hs_Z7_eq μ0 {nA} (toF_V μ0 _ (inv_tup l3)), Hs_Z7_eq μ0 PzC (toF_V μ0 _ (inv_tup l4))]
  exact e

theorem ci_W (P PC zC PzC : Finset (Fin NN)) (hP : ∀ n ∈ P, vec n 3 = 0)
    (h1 : P ∪ {nU, nZ} = PC) (h2 : {nW} ∪ {nU, nZ} = zC) (h3 : P ∪ {nW} ∪ {nU, nZ} = PzC)
    (l1 : LowS 4 PC) (l2 : LowS 4 zC) (l3 : LowS 4 {nU, nZ}) (l4 : LowS 4 PzC) :
    Hs vec (stZ7 μ0) PC + Hs vec (stZ7 μ0) zC - Hs vec (stZ7 μ0) {nU, nZ}
      - Hs vec (stZ7 μ0) PzC = 0 := by
  have e := ext_ci_Hs (μ := stV μ0) (ν := stV μ0) (f := keyW) (g := keyW)
    (hfg := fun _ => rfl) (out := fun ω => ω 2) (k := 3) (vec := vec) P {nU, nZ} nW hP ev_W
    (by decide) (fun t => (t nU, t nZ))
    (fun c n => if n = nU then c.1 else if n = nZ then c.2 else 0)
    (fun ω => by simp [tup, val, ev_U, ev_Zs, keyW])
    (fun ω => by
      funext n
      by_cases hn : n = nU
      · subst hn
        simp [tup, val, ev_U, keyW]
      · by_cases hz : n = nZ
        · subst hz
          simp [tup, val, ev_Zs, keyW, hn]
        · simp [tup, hn, hz])
    (fun ω v => by
      simp only [keyW, update_of_ne (show (0 : Fin 10) ≠ 3 by decide),
        update_of_ne (show (1 : Fin 10) ≠ 3 by decide),
        update_of_ne (show (2 : Fin 10) ≠ 3 by decide)])
  rw [h1, h2, h3] at e
  rw [Hs_Z7_eq μ0 PC (toF_W μ0 _ (inv_tup l1)), Hs_Z7_eq μ0 zC (toF_W μ0 _ (inv_tup l2)),
    Hs_Z7_eq μ0 {nU, nZ} (toF_W μ0 _ (inv_tup l3)), Hs_Z7_eq μ0 PzC (toF_W μ0 _ (inv_tup l4))]
  exact e

theorem ci_Z2 (P PC zC PzC : Finset (Fin NN)) (hP : ∀ n ∈ P, vec n 4 = 0)
    (h1 : P ∪ {nL, nW} = PC) (h2 : {nZ2} ∪ {nL, nW} = zC) (h3 : P ∪ {nZ2} ∪ {nL, nW} = PzC)
    (l1 : LowS 5 PC) (l2 : LowS 5 zC) (l3 : LowS 5 {nL, nW}) (l4 : LowS 5 PzC) :
    Hs vec (stZ7 μ0) PC + Hs vec (stZ7 μ0) zC - Hs vec (stZ7 μ0) {nL, nW}
      - Hs vec (stZ7 μ0) PzC = 0 := by
  have e := ci_step μ0 (stW μ0) 3 4 (compat_W μ0) (by decide) (by decide) (by decide)
    (by decide) nW nZ2 ev_W ev_Z2 (by decide) P hP
  rw [h1, h2, h3] at e
  rw [Hs_Z7_eq μ0 PC (toF_Z2 μ0 _ (inv_tup l1)), Hs_Z7_eq μ0 zC (toF_Z2 μ0 _ (inv_tup l2)),
    Hs_Z7_eq μ0 {nL, nW} (toF_Z2 μ0 _ (inv_tup l3)), Hs_Z7_eq μ0 PzC (toF_Z2 μ0 _ (inv_tup l4))]
  exact e

theorem ci_Z3 (P PC zC PzC : Finset (Fin NN)) (hP : ∀ n ∈ P, vec n 5 = 0)
    (h1 : P ∪ {nL, nZ2} = PC) (h2 : {nZ3} ∪ {nL, nZ2} = zC) (h3 : P ∪ {nZ3} ∪ {nL, nZ2} = PzC)
    (l1 : LowS 6 PC) (l2 : LowS 6 zC) (l3 : LowS 6 {nL, nZ2}) (l4 : LowS 6 PzC) :
    Hs vec (stZ7 μ0) PC + Hs vec (stZ7 μ0) zC - Hs vec (stZ7 μ0) {nL, nZ2}
      - Hs vec (stZ7 μ0) PzC = 0 := by
  have e := ci_step μ0 (stZ2 μ0) 4 5 (compat_Z2 μ0) (by decide) (by decide) (by decide)
    (by decide) nZ2 nZ3 ev_Z2 ev_Z3 (by decide) P hP
  rw [h1, h2, h3] at e
  rw [Hs_Z7_eq μ0 PC (toF_Z3 μ0 _ (inv_tup l1)), Hs_Z7_eq μ0 zC (toF_Z3 μ0 _ (inv_tup l2)),
    Hs_Z7_eq μ0 {nL, nZ2} (toF_Z3 μ0 _ (inv_tup l3)), Hs_Z7_eq μ0 PzC (toF_Z3 μ0 _ (inv_tup l4))]
  exact e

theorem ci_Z4 (P PC zC PzC : Finset (Fin NN)) (hP : ∀ n ∈ P, vec n 6 = 0)
    (h1 : P ∪ {nL, nZ3} = PC) (h2 : {nZ4} ∪ {nL, nZ3} = zC) (h3 : P ∪ {nZ4} ∪ {nL, nZ3} = PzC)
    (l1 : LowS 7 PC) (l2 : LowS 7 zC) (l3 : LowS 7 {nL, nZ3}) (l4 : LowS 7 PzC) :
    Hs vec (stZ7 μ0) PC + Hs vec (stZ7 μ0) zC - Hs vec (stZ7 μ0) {nL, nZ3}
      - Hs vec (stZ7 μ0) PzC = 0 := by
  have e := ci_step μ0 (stZ3 μ0) 5 6 (compat_Z3 μ0) (by decide) (by decide) (by decide)
    (by decide) nZ3 nZ4 ev_Z3 ev_Z4 (by decide) P hP
  rw [h1, h2, h3] at e
  rw [Hs_Z7_eq μ0 PC (toF_Z4 μ0 _ (inv_tup l1)), Hs_Z7_eq μ0 zC (toF_Z4 μ0 _ (inv_tup l2)),
    Hs_Z7_eq μ0 {nL, nZ3} (toF_Z4 μ0 _ (inv_tup l3)), Hs_Z7_eq μ0 PzC (toF_Z4 μ0 _ (inv_tup l4))]
  exact e

theorem ci_Z5 (P PC zC PzC : Finset (Fin NN)) (hP : ∀ n ∈ P, vec n 7 = 0)
    (h1 : P ∪ {nL, nZ4} = PC) (h2 : {nZ5} ∪ {nL, nZ4} = zC) (h3 : P ∪ {nZ5} ∪ {nL, nZ4} = PzC)
    (l1 : LowS 8 PC) (l2 : LowS 8 zC) (l3 : LowS 8 {nL, nZ4}) (l4 : LowS 8 PzC) :
    Hs vec (stZ7 μ0) PC + Hs vec (stZ7 μ0) zC - Hs vec (stZ7 μ0) {nL, nZ4}
      - Hs vec (stZ7 μ0) PzC = 0 := by
  have e := ci_step μ0 (stZ4 μ0) 6 7 (compat_Z4 μ0) (by decide) (by decide) (by decide)
    (by decide) nZ4 nZ5 ev_Z4 ev_Z5 (by decide) P hP
  rw [h1, h2, h3] at e
  rw [Hs_Z7_eq μ0 PC (toF_Z5 μ0 _ (inv_tup l1)), Hs_Z7_eq μ0 zC (toF_Z5 μ0 _ (inv_tup l2)),
    Hs_Z7_eq μ0 {nL, nZ4} (toF_Z5 μ0 _ (inv_tup l3)), Hs_Z7_eq μ0 PzC (toF_Z5 μ0 _ (inv_tup l4))]
  exact e

theorem ci_Z6 (P PC zC PzC : Finset (Fin NN)) (hP : ∀ n ∈ P, vec n 8 = 0)
    (h1 : P ∪ {nL, nZ5} = PC) (h2 : {nZ6} ∪ {nL, nZ5} = zC) (h3 : P ∪ {nZ6} ∪ {nL, nZ5} = PzC)
    (l1 : LowS 9 PC) (l2 : LowS 9 zC) (l3 : LowS 9 {nL, nZ5}) (l4 : LowS 9 PzC) :
    Hs vec (stZ7 μ0) PC + Hs vec (stZ7 μ0) zC - Hs vec (stZ7 μ0) {nL, nZ5}
      - Hs vec (stZ7 μ0) PzC = 0 := by
  have e := ci_step μ0 (stZ5 μ0) 7 8 (compat_Z5 μ0) (by decide) (by decide) (by decide)
    (by decide) nZ5 nZ6 ev_Z5 ev_Z6 (by decide) P hP
  rw [h1, h2, h3] at e
  rw [Hs_Z7_eq μ0 PC (toF_Z6 μ0 _ (inv_tup l1)), Hs_Z7_eq μ0 zC (toF_Z6 μ0 _ (inv_tup l2)),
    Hs_Z7_eq μ0 {nL, nZ5} (toF_Z6 μ0 _ (inv_tup l3)), Hs_Z7_eq μ0 PzC (toF_Z6 μ0 _ (inv_tup l4))]
  exact e

theorem ci_Z7 (P PC zC PzC : Finset (Fin NN)) (hP : ∀ n ∈ P, vec n 9 = 0)
    (h1 : P ∪ {nL, nZ6} = PC) (h2 : {nZ7} ∪ {nL, nZ6} = zC) (h3 : P ∪ {nZ7} ∪ {nL, nZ6} = PzC) :
    Hs vec (stZ7 μ0) PC + Hs vec (stZ7 μ0) zC - Hs vec (stZ7 μ0) {nL, nZ6}
      - Hs vec (stZ7 μ0) PzC = 0 := by
  have e := ci_step μ0 (stZ6 μ0) 8 9 (compat_Z6 μ0) (by decide) (by decide) (by decide)
    (by decide) nZ6 nZ7 ev_Z6 ev_Z7 (by decide) P hP
  rw [h1, h2, h3] at e
  exact e

/-! ### The original pairs among the variables -/

theorem edgeOK_of {μ : FinDist (Fin 10 → G)} (p q : Fin NN)
    (h : SameLaw μ (lin ![vec p, vec q]) μ0 (fun e => ![e.1, e.2])) :
    EdgeOK vec μ0 μ p q := by
  intro ω hω
  have h2 : SameLaw μ (fun ω => (val vec p ω, val vec q ω)) μ0 id :=
    ((h.comp (fun x => (x 0, x 1))).congr_right (fun e _ => rfl)).congr_left (fun ω _ => rfl)
  exact h2.mem_id hω

theorem edge_AU : EdgeOK vec μ0 (stZ7 μ0) nA nU := edgeOK_of μ0 nA nU (F_AU μ0)

theorem edge_AV : EdgeOK vec μ0 (stZ7 μ0) nA nV := edgeOK_of μ0 nA nV (F_AV μ0)

theorem edge_BU : EdgeOK vec μ0 (stZ7 μ0) nB nU :=
  edgeOK_of μ0 nB nU ((sameLaw_lin (F_swap μ0) ![![1, 0, 0, 0], ![0, 1, 0, 0]]
    (P := ![vec nA, vec nU]) (P' := ![vec nB, vec nU]) (by decide) (by decide)).symm.trans
    (F_AU μ0))

theorem edge_BW : EdgeOK vec μ0 (stZ7 μ0) nB nW :=
  edgeOK_of μ0 nB nW ((sameLaw_lin (F_swap μ0) ![![1, 0, 0, 0], ![0, 0, 1, 0]]
    (P := ![vec nA, vec nV]) (P' := ![vec nB, vec nW]) (by decide) (by decide)).symm.trans
    (F_AV μ0))

theorem edge_OW : EdgeOK vec μ0 (stZ7 μ0) nO nW :=
  edgeOK_of μ0 nO nW ((sameLaw_lin (F_edge2 μ0) ![![1, -1, 1], ![0, 1, 0]]
    (P := ![vec nO, vec nW]) (P' := ![vec nA, vec nV]) (by decide) (by decide)).trans
    (F_AV μ0))

/-! ### Tools for the generated certificate file -/

/-- Every entry of a list satisfies `P`, as a nested conjunction. -/
def AllP {α : Type*} (P : α → Prop) : List α → Prop
  | [] => True
  | x :: l => P x ∧ AllP P l

lemma AllP.mem {α : Type*} {P : α → Prop} : ∀ {l : List α}, AllP P l → ∀ x ∈ l, P x
  | [], _, _, hx => absurd hx List.not_mem_nil
  | _ :: _, h, x, hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h.1
      · exact AllP.mem h.2 x hx

lemma forall_mem_of_list {P : Fin NN → Prop} (S : Finset (Fin NN)) (l : List (Fin NN))
    (hS : ∀ n ∈ S, n ∈ l) (h : AllP P l) : ∀ n ∈ S, P n :=
  fun n hn => h.mem n (hS n hn)

/-- An integer combination of named forms. -/
def combo : List (ℤ × Fin NN) → Fin 10 → ℤ
  | [] => 0
  | p :: l => p.1 • vec p.2 + combo l

lemma detV_combo {μ : FinDist (Fin 10 → G)} {a : Finset (Fin NN)} :
    ∀ l : List (ℤ × Fin NN), AllP (fun p => DetV vec μ a (vec p.2)) l → DetV vec μ a (combo l)
  | [], _ => ⟨fun _ => 0, fun ω _ => by simp [combo, evalv]⟩
  | p :: l, h => detV_add (detV_zsmul p.1 h.1) (detV_combo l h.2)

lemma detV_of_combo {μ : FinDist (Fin 10 → G)} {a : Finset (Fin NN)} (l : List (ℤ × Fin NN))
    (h : AllP (fun p => DetV vec μ a (vec p.2)) l) (c : Fin 10 → ℤ) (hc : combo l = c) :
    DetV vec μ a c :=
  hc ▸ detV_combo l h

end KT
