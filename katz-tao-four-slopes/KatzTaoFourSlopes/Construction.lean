import KatzTaoFourSlopes.FinDist

/-!
# The joint law of the proof

Ten group coordinates `A, U, V, W, Z₂, …, Z₇` (indices `0, …, 9`).

* stage `A`: `(A, U)` has the original pair law `μ0`;
* stage `V`: `V` is drawn from the law of `Y` given `X = A`, conditionally independent of `U`;
* stage `W`: `W` is a conditionally independent copy of `V` given `(U, A + 2V)`;
* stages `Z₂, …, Z₇`: a walk; `Zⱼ` is drawn from the law of `W` given `(L, V)` at the point
  `(L, Zⱼ₋₁)`, conditionally independent of everything before, where `L = A + V - W`.
-/

open Finset Real Function

noncomputable section

set_option linter.unusedSectionVars false

namespace KT

open FinDist

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-! ### Linear forms -/

/-- Evaluate an integer linear form on a point of `G¹⁰`. -/
def evalv (c : Fin 10 → ℤ) (ω : Fin 10 → G) : G := ∑ i, c i • ω i

lemma evalv_add (c d : Fin 10 → ℤ) (ω : Fin 10 → G) :
    evalv (c + d) ω = evalv c ω + evalv d ω := by
  simp only [evalv, Pi.add_apply, add_smul, Finset.sum_add_distrib]

lemma evalv_zsmul (k : ℤ) (c : Fin 10 → ℤ) (ω : Fin 10 → G) :
    evalv (k • c) ω = k • evalv c ω := by
  simp only [evalv, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

lemma evalv_sub (c d : Fin 10 → ℤ) (ω : Fin 10 → G) :
    evalv (c - d) ω = evalv c ω - evalv d ω := by
  simp only [evalv, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

lemma evalv_update (c : Fin 10 → ℤ) (ω : Fin 10 → G) (k : Fin 10) (v : G) (hc : c k = 0) :
    evalv c (update ω k v) = evalv c ω := by
  unfold evalv
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = k
  · subst h
    simp [hc]
  · rw [update_of_ne h]

/-! ### Adding one coordinate by conditional gluing -/

section ext

variable {β γ δ : Type*} [DecidableEq γ] [DecidableEq δ]

/-- Add coordinate `k` by gluing `ν` along `f = g`; the new coordinate is `out`. -/
def ext (μ : FinDist (Fin 10 → G)) (ν : FinDist β) (f : (Fin 10 → G) → γ) (g : β → γ)
    (hfg : ∀ c, μ.mass f c = ν.mass g c) (out : β → G) (k : Fin 10) :
    FinDist (Fin 10 → G) :=
  (glue μ ν f g hfg).map (fun z => update z.1 k (out z.2))

variable {μ : FinDist (Fin 10 → G)} {ν : FinDist β} {f : (Fin 10 → G) → γ} {g : β → γ}
  {hfg : ∀ c, μ.mass f c = ν.mass g c} {out : β → G} {k : Fin 10}

lemma ext_mass (X : (Fin 10 → G) → δ) (d : δ) :
    (ext μ ν f g hfg out k).mass X d =
      (glue μ ν f g hfg).mass (fun z => X (update z.1 k (out z.2))) d :=
  map_mass _ _ _ _

lemma ext_H (X : (Fin 10 → G) → δ) :
    (ext μ ν f g hfg out k).H X = (glue μ ν f g hfg).H (fun z => X (update z.1 k (out z.2))) :=
  map_H _ _ _

/-- A random variable that does not read coordinate `k` keeps its law. -/
lemma ext_sameLaw_old (X : (Fin 10 → G) → δ) (hX : ∀ ω v, X (update ω k v) = X ω) :
    SameLaw (ext μ ν f g hfg out k) X μ X := by
  intro d
  rw [ext_mass, (glue μ ν f g hfg).mass_congr (X' := fun z => X z.1)
    (fun z _ => hX z.1 (out z.2))]
  exact glue_mass_fst X d

lemma ext_H_old (X : (Fin 10 → G) → δ) (hX : ∀ ω v, X (update ω k v) = X ω) :
    (ext μ ν f g hfg out k).H X = μ.H X :=
  (ext_sameLaw_old X hX).H_eq

/-- The key together with the new coordinate has the law of `(g, out)` under `ν`. -/
lemma ext_sameLaw_new (hf : ∀ ω v, f (update ω k v) = f ω) (Ψ : γ × G → δ) :
    SameLaw (ext μ ν f g hfg out k) (fun ω => Ψ (f ω, ω k)) ν (fun y => Ψ (g y, out y)) := by
  intro d
  rw [ext_mass, (glue μ ν f g hfg).mass_congr (X' := fun z => Ψ (g z.2, out z.2)) ?_]
  · exact glue_mass_snd (fun y => Ψ (g y, out y)) d
  · intro z hz
    simp only [hf, update_self]
    rw [glue_key hz]

/-- The new coordinate is conditionally independent of the old ones given the key. -/
lemma ext_ci (φ : (Fin 10 → G) → δ) (hφ : ∀ ω v, φ (update ω k v) = φ ω)
    (hf : ∀ ω v, f (update ω k v) = f ω) :
    (ext μ ν f g hfg out k).H (fun ω => (φ ω, ω k, f ω)) + (ext μ ν f g hfg out k).H f =
      (ext μ ν f g hfg out k).H (fun ω => (φ ω, f ω)) +
        (ext μ ν f g hfg out k).H (fun ω => (ω k, f ω)) := by
  rw [ext_H, ext_H, ext_H, ext_H]
  simp only [hφ, hf, update_self]
  exact glue_ci φ out

/-- Two extensions by the same kernel preserve equality of laws. -/
lemma ext_sameLaw_congr {μ' : FinDist (Fin 10 → G)} {f' : (Fin 10 → G) → γ}
    {hfg' : ∀ c, μ'.mass f' c = ν.mass g c} {k' : Fin 10}
    (φ φ' : (Fin 10 → G) → δ) (hφ : ∀ ω v, φ (update ω k v) = φ ω)
    (hφ' : ∀ ω v, φ' (update ω k' v) = φ' ω)
    (h : SameLaw μ (fun ω => (φ ω, f ω)) μ' (fun ω => (φ' ω, f' ω))) :
    SameLaw (ext μ ν f g hfg out k) (fun ω => (φ ω, ω k))
      (ext μ' ν f' g hfg' out k') (fun ω => (φ' ω, ω k')) := by
  rintro ⟨a, b⟩
  rw [ext_mass, ext_mass,
    (glue μ ν f g hfg).mass_congr (X' := fun z => (φ z.1, out z.2))
      (fun z _ => by simp only [hφ, update_self]),
    (glue μ' ν f' g hfg').mass_congr (X' := fun z => (φ' z.1, out z.2))
      (fun z _ => by simp only [hφ', update_self]),
    glue_mass_pair, glue_mass_pair]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [h (a, g y), (hfg (g y)).trans (hfg' (g y)).symm]

end ext

section swap

variable {γ δ : Type*} [DecidableEq γ] [DecidableEq δ]

lemma glue_self_swap {α : Type*} (μ : FinDist α) (f : α → γ) (Ψ : α × α → δ) (t : δ) :
    (glue μ μ f f (fun _ => rfl)).mass (fun z => Ψ (z.2, z.1)) t =
      (glue μ μ f f (fun _ => rfl)).mass Ψ t := by
  rw [glue_mass, glue_mass, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : f x = f y
  · by_cases hΨ : Ψ (x, y) = t
    · rw [if_pos ⟨h.symm, hΨ⟩, if_pos ⟨h, hΨ⟩, h, mul_comm (μ.p y)]
    · rw [if_neg (fun c => hΨ c.2), if_neg (fun c => hΨ c.2)]
  · rw [if_neg (fun c => h c.1.symm), if_neg (fun c => h c.1)]

/-- Exchanging the two glued copies preserves the law of the extension. -/
lemma ext_self_swap {μ : FinDist (Fin 10 → G)} {f : (Fin 10 → G) → γ}
    {out : (Fin 10 → G) → G} {k : Fin 10} (Θ Θ' : (Fin 10 → G) → δ)
    (hσ : ∀ x ∈ μ.s, ∀ x' ∈ μ.s, f x = f x' →
      Θ' (update x k (out x')) = Θ (update x' k (out x))) :
    SameLaw (ext μ μ f f (fun _ => rfl) out k) Θ' (ext μ μ f f (fun _ => rfl) out k) Θ := by
  intro t
  rw [ext_mass, ext_mass,
    (glue μ μ f f _).mass_congr (X' := fun z => (fun z' => Θ (update z'.1 k (out z'.2))) (z.2, z.1))
      (fun z hz => hσ z.1 (glue_mem hz).1 z.2 (glue_mem hz).2 (glue_key hz))]
  exact glue_self_swap μ f (fun z' => Θ (update z'.1 k (out z'.2))) t

end swap

/-! ### The stages -/

variable (μ0 : FinDist (G × G))

/-- Place a pair in the coordinates `A, U`. -/
def embAU (e : G × G) : Fin 10 → G := fun i => if i = 0 then e.1 else if i = 1 then e.2 else 0

/-- Stage A: `(A, U)` has the original law. -/
def stA : FinDist (Fin 10 → G) := μ0.map embAU

lemma stA_compat : ∀ c, (stA μ0).mass (fun ω => ω 0) c = μ0.mass Prod.fst c := by
  intro c
  rw [stA, map_mass]
  exact μ0.mass_congr (fun e _ => by simp [embAU]) c

/-- Stage V: `V` drawn from the law of `Y` given `X = A`, independently of `U` given `A`. -/
def stV : FinDist (Fin 10 → G) :=
  ext (stA μ0) μ0 (fun ω => ω 0) Prod.fst (stA_compat μ0) Prod.snd 2

/-- The key of the second copy: `(U, Z)` with `Z = A + 2V`. -/
def keyW (ω : Fin 10 → G) : G × G := (ω 1, ω 0 + 2 • ω 2)

/-- Stage W: `W` is a conditionally independent copy of `V` given `(U, A + 2V)`;
then `B = A + 2V - 2W` is the matching copy of `A`. -/
def stW : FinDist (Fin 10 → G) :=
  ext (stV μ0) (stV μ0) keyW keyW (fun _ => rfl) (fun ω => ω 2) 3

/-- `L = A + V - W`. -/
def Lf (ω : Fin 10 → G) : G := ω 0 + ω 2 - ω 3

/-- The joint law of `((L, V), W)` at stage W: the kernel of the walk. -/
def nu : FinDist ((G × G) × G) := (stW μ0).map (fun ω => ((Lf ω, ω 2), ω 3))

/-- Exchanging `(A, V)` with `(B, W)` preserves the law at stage W. -/
lemma stW_swap {δ : Type*} [DecidableEq δ] (F : G × G × G × G → δ) :
    SameLaw (stW μ0) (fun ω => F (ω 0 + 2 • ω 2 - 2 • ω 3, ω 1, ω 3, ω 2))
      (stW μ0) (fun ω => F (ω 0, ω 1, ω 2, ω 3)) := by
  unfold stW
  apply ext_self_swap
  intro x _ x' _ hkey
  have h1 : x 1 = x' 1 := (Prod.mk.inj hkey).1
  have h2 : x 0 + 2 • x 2 = x' 0 + 2 • x' 2 := (Prod.mk.inj hkey).2
  have e0 : x 0 + 2 • x 2 - 2 • x' 2 = x' 0 := by rw [h2]; abel
  simp only [update_self, update_of_ne (show (0 : Fin 10) ≠ 3 by decide),
    update_of_ne (show (1 : Fin 10) ≠ 3 by decide), update_of_ne (show (2 : Fin 10) ≠ 3 by decide)]
  rw [e0, h1]

/-- The compatibility condition for adding the next walk state after coordinate `k'`. -/
def Compat (μ : FinDist (Fin 10 → G)) (k' : Fin 10) : Prop :=
  ∀ c, μ.mass (fun ω => (Lf ω, ω k')) c = (nu μ0).mass Prod.fst c

/-- One walk step: the new coordinate `k` follows the kernel `W | (L, V)` from `(L, ω k')`. -/
def step (μ : FinDist (Fin 10 → G)) (k' k : Fin 10) (h : Compat μ0 μ k') :
    FinDist (Fin 10 → G) :=
  ext μ (nu μ0) (fun ω => (Lf ω, ω k')) Prod.fst h Prod.snd k

lemma nu_fst_mass (c : G × G) :
    (nu μ0).mass Prod.fst c = (stW μ0).mass (fun ω => (Lf ω, ω 2)) c := by
  rw [nu, map_mass]

/-- `(L, W)` and `(L, V)` have the same law at stage W. -/
lemma stW_LW_LV : SameLaw (stW μ0) (fun ω => (Lf ω, ω 3)) (stW μ0) (fun ω => (Lf ω, ω 2)) := by
  refine (stW_swap μ0 (fun t => (t.1 + t.2.2.1 - t.2.2.2, t.2.2.1))).congr_left ?_
  intro ω _
  refine Prod.ext ?_ rfl
  simp only [Lf]
  abel

lemma compat_W : Compat μ0 (stW μ0) 3 := by
  intro c
  rw [nu_fst_mass]
  exact stW_LW_LV μ0 c

lemma Lf_update (ω : Fin 10 → G) (k : Fin 10) (v : G) (hk0 : k ≠ 0) (hk2 : k ≠ 2) (hk3 : k ≠ 3) :
    Lf (update ω k v) = Lf ω := by
  simp only [Lf, update_of_ne (Ne.symm hk0), update_of_ne (Ne.symm hk2),
    update_of_ne (Ne.symm hk3)]

lemma step_sameLaw_new (μ : FinDist (Fin 10 → G)) (k' k : Fin 10) (h : Compat μ0 μ k')
    (hk0 : k ≠ 0) (hk2 : k ≠ 2) (hk3 : k ≠ 3) (hkk : k' ≠ k) {δ : Type*} [DecidableEq δ]
    (Ψ : (G × G) × G → δ) :
    SameLaw (step μ0 μ k' k h) (fun ω => Ψ ((Lf ω, ω k'), ω k))
      (stW μ0) (fun ω => Ψ ((Lf ω, ω 2), ω 3)) := by
  have hf : ∀ (ω : Fin 10 → G) v, (fun ω : Fin 10 → G => (Lf ω, ω k')) (update ω k v) =
      (Lf ω, ω k') := by
    intro ω v
    simp only [Lf_update ω k v hk0 hk2 hk3, update_of_ne hkk]
  refine (ext_sameLaw_new (hfg := h) (out := Prod.snd) hf Ψ).trans ?_
  exact sameLaw_map _ _ _

lemma step_compat (μ : FinDist (Fin 10 → G)) (k' k : Fin 10) (h : Compat μ0 μ k')
    (hk0 : k ≠ 0) (hk2 : k ≠ 2) (hk3 : k ≠ 3) (hkk : k' ≠ k) :
    Compat μ0 (step μ0 μ k' k h) k := by
  intro c
  rw [nu_fst_mass]
  exact ((step_sameLaw_new μ0 μ k' k h hk0 hk2 hk3 hkk (fun t => (t.1.1, t.2))).trans
    (stW_LW_LV μ0)) c

/-- The walk states `Z₂, …, Z₇`. -/
def stZ2 : FinDist (Fin 10 → G) := step μ0 (stW μ0) 3 4 (compat_W μ0)
lemma compat_Z2 : Compat μ0 (stZ2 μ0) 4 :=
  step_compat μ0 _ 3 4 _ (by decide) (by decide) (by decide) (by decide)
def stZ3 : FinDist (Fin 10 → G) := step μ0 (stZ2 μ0) 4 5 (compat_Z2 μ0)
lemma compat_Z3 : Compat μ0 (stZ3 μ0) 5 :=
  step_compat μ0 _ 4 5 _ (by decide) (by decide) (by decide) (by decide)
def stZ4 : FinDist (Fin 10 → G) := step μ0 (stZ3 μ0) 5 6 (compat_Z3 μ0)
lemma compat_Z4 : Compat μ0 (stZ4 μ0) 6 :=
  step_compat μ0 _ 5 6 _ (by decide) (by decide) (by decide) (by decide)
def stZ5 : FinDist (Fin 10 → G) := step μ0 (stZ4 μ0) 6 7 (compat_Z4 μ0)
lemma compat_Z5 : Compat μ0 (stZ5 μ0) 7 :=
  step_compat μ0 _ 6 7 _ (by decide) (by decide) (by decide) (by decide)
def stZ6 : FinDist (Fin 10 → G) := step μ0 (stZ5 μ0) 7 8 (compat_Z5 μ0)
lemma compat_Z6 : Compat μ0 (stZ6 μ0) 8 :=
  step_compat μ0 _ 7 8 _ (by decide) (by decide) (by decide) (by decide)
/-- The final joint law of `A, U, V, W, Z₂, …, Z₇`. -/
def stZ7 : FinDist (Fin 10 → G) := step μ0 (stZ6 μ0) 8 9 (compat_Z6 μ0)

end KT
