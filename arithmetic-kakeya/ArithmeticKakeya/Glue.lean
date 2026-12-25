import ArithmeticKakeya.Defs

/-!
# Transport along equal laws, and the regluing step (4)
-/

open Finset Function

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AK
open KT KT.FinDist

section transport
variable {α α' β γ ω ω' : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq ω]

lemma Hc_of_sameLaw {μ : FinDist α} {ν : FinDist α'} {X : α → β} {W : α → ω} {X' : α' → β}
    {W' : α' → ω} (h : SameLaw μ (fun x => (X x, W x)) ν (fun y => (X' y, W' y))) :
    μ.Hc X W = ν.Hc X' W' := by
  unfold FinDist.Hc
  rw [h.H_eq, (h.comp Prod.snd).H_eq]

lemma Ic_of_sameLaw {μ : FinDist α} {ν : FinDist α'} {X : α → β} {Y : α → γ} {W : α → ω}
    {X' : α' → β} {Y' : α' → γ} {W' : α' → ω}
    (h : SameLaw μ (fun x => (X x, Y x, W x)) ν (fun y => (X' y, Y' y, W' y))) :
    μ.Ic X Y W = ν.Ic X' Y' W' := by
  unfold FinDist.Ic
  rw [Hc_of_sameLaw (h.comp (fun p => (p.1, p.2.2))), Hc_of_sameLaw (h.comp (fun p => (p.2.1, p.2.2))),
    Hc_of_sameLaw (X := fun x => (X x, Y x)) (X' := fun y => (X' y, Y' y))
      (h.comp (fun p => ((p.1, p.2.1), p.2.2)))]

lemma Cap.of_sameLaw {μ : FinDist α} {ν : FinDist α'} {W : α → ω} {A D : α → ℝ}
    {W' : α' → ω} {A' D' : α' → ℝ}
    (h : SameLaw μ (fun x => (W x, A x, D x)) ν (fun y => (W' y, A' y, D' y)))
    {P j : ℕ} {m : ℝ} (hc : Cap μ W A D P j m) : Cap ν W' A' D' P j m := by
  obtain ⟨J, hJ, hc⟩ := hc
  refine ⟨J, hJ, fun t ht htJ => ?_⟩
  have e : μ.Hc (Pt A D t) W = ν.Hc (Pt A' D' t) W' :=
    Hc_of_sameLaw (X := Pt A D t) (W := W) (X' := Pt A' D' t) (W' := W')
      (h.comp (fun p => (p.2.1 + (t : ℝ) * p.2.2, p.1)))
  rw [← e]; exact hc t ht htJ

lemma IsGraph.of_sameLaw {μ : FinDist α} {ν : FinDist α'} {W : α → ω} {A D : α → ℝ}
    {W' : α' → ω} {A' D' : α' → ℝ}
    (h : SameLaw μ (fun x => (W x, A x, D x)) ν (fun y => (W' y, A' y, D' y)))
    (hg : IsGraph μ W A D) : IsGraph ν W' A' D' := by
  obtain ⟨φ, hφ⟩ := hg
  refine ⟨φ, fun y hy => ?_⟩
  obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 (h.symm.mem hy)
  simp only [Prod.mk.injEq] at hxy
  rw [← hxy.1, ← hxy.2.1, ← hxy.2.2]
  exact hφ x hx

end transport

section reglue
variable {αo αi ω ζ : Type*} [DecidableEq ω] [DecidableEq ζ]

/-- The regluing step (4): an outer graph `(X, Y)` is redrawn given its readout, which is
shared with an inner configuration carrying an extra condition `Z`.  Caps are kept and
`H(Y | W, Z) = H(Y | W) - I(X ; Z | W)`. -/
theorem reglue (μo : FinDist αo) (Wo : αo → ω) (X Y : αo → ℝ) (μi : FinDist αi)
    (Wi : αi → ω) (Xi : αi → ℝ) (Z : αi → ζ)
    (hlaw : SameLaw μo (fun x => (Wo x, X x)) μi (fun x => (Wi x, Xi x)))
    (hg : IsGraph μo Wo X Y) {P j : ℕ} {m : ℝ} (hcap : Cap μo Wo X Y P j m) :
    ∃ (μ' : FinDist (αo × αi)) (W' : αo × αi → ω × ζ) (X' Y' : αo × αi → ℝ),
      IsGraph μ' W' X' Y' ∧ Cap μ' W' X' Y' P j m ∧
      SameLaw μ' (fun z => (W' z, X' z)) μi (fun x => ((Wi x, Z x), Xi x)) ∧
      μ'.Hc Y' W' = μo.Hc Y Wo - μi.Ic Xi Z Wi := by
  set μ' := glue μo μi (fun x => (Wo x, X x)) (fun x => (Wi x, Xi x)) hlaw
  have key : ∀ z ∈ μ'.s, Wo z.1 = Wi z.2 ∧ X z.1 = Xi z.2 := fun z hz => by
    have := glue_key hz; simp only [Prod.mk.injEq] at this; exact this
  obtain ⟨φ, hφ⟩ := hg
  have hφ' : ∀ z ∈ μ'.s, X z.1 = φ (Y z.1, Wo z.1) := fun z hz => hφ z.1 (glue_mem hz).1
  refine ⟨μ', fun z => (Wi z.2, Z z.2), fun z => X z.1, fun z => Y z.1, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun p => φ (p.1, p.2.1), fun z hz => ?_⟩
    simp only
    rw [hφ' z hz, (key z hz).1]
  · obtain ⟨J, hJ, hc⟩ := hcap
    refine ⟨J, hJ, fun t ht htJ => ?_⟩
    have h1 : μ'.Hc (Pt (fun z => X z.1) (fun z => Y z.1) t) (fun z => (Wi z.2, Z z.2)) ≤
        μ'.Hc (Pt (fun z => X z.1) (fun z => Y z.1) t) (fun z => Wo z.1) :=
      μ'.Hc_anti (W := fun z => Wo z.1) (W' := fun z => (Wi z.2, Z z.2)) Prod.fst
        (fun z hz => (key z hz).1)
    have h2 : μ'.Hc (Pt (fun z => X z.1) (fun z => Y z.1) t) (fun z => Wo z.1) =
        μo.Hc (Pt X Y t) Wo :=
      Hc_of_sameLaw (sameLaw_glue_fst (fun x => (Pt X Y t x, Wo x)))
    linarith [hc t ht htJ]
  · refine SameLaw.congr_left (X := fun z => ((Wi z.2, Z z.2), Xi z.2)) ?_ ?_
    · exact sameLaw_glue_snd (fun x => ((Wi x, Z x), Xi x))
    · intro z hz; simp only [(key z hz).2]
  · -- the entropy identity
    have ci := glue_ci (hfg := hlaw) (fun x => Y x) (fun x => Z x)
    have e1 : μ'.H (fun z => (Y z.1, Z z.2, (Wo z.1, X z.1))) =
        μ'.H (fun z => (Y z.1, Wi z.2, Z z.2)) :=
      μ'.H_eq_of_det (X := fun z => (Y z.1, Z z.2, (Wo z.1, X z.1)))
        (Y := fun z => (Y z.1, Wi z.2, Z z.2)) (fun p => (p.1, p.2.2.1, p.2.1))
        (fun p => (p.1, p.2.2, (p.2.1, φ (p.1, p.2.1))))
        (fun z hz => by simp only [(key z hz).1])
        (fun z hz => by simp only [Prod.mk.injEq]; refine ⟨trivial, trivial, (key z hz).1, ?_⟩
                        rw [hφ' z hz, (key z hz).1])
    have e2 : μ'.H (fun z => (Y z.1, (Wo z.1, X z.1))) = μo.H (fun x => (Y x, Wo x)) := by
      rw [(sameLaw_glue_fst (hfg := hlaw) (fun x => (Y x, (Wo x, X x)))).H_eq]
      exact μo.H_eq_of_det (X := fun x => (Y x, (Wo x, X x))) (Y := fun x => (Y x, Wo x))
        (fun p => (p.1, p.2.1)) (fun p => (p.1, (p.2, φ (p.1, p.2)))) (fun _ _ => rfl)
        (fun x hx => by rw [hφ x hx])
    have e3 : μ'.H (fun z => (Z z.2, (Wo z.1, X z.1))) = μi.H (fun x => (Z x, (Wi x, Xi x))) := by
      rw [← (sameLaw_glue_snd (hfg := hlaw) (fun x => (Z x, (Wi x, Xi x)))).H_eq]
      exact μ'.H_congr (fun z hz => by simp only [(key z hz).1, (key z hz).2])
    have e4 : μ'.H (fun z => (Wo z.1, X z.1)) = μi.H (fun x => (Wi x, Xi x)) := by
      rw [(sameLaw_glue_fst (hfg := hlaw) (fun x => (Wo x, X x))).H_eq, hlaw.H_eq]
    have e5 : μ'.H (fun z => (Wi z.2, Z z.2)) = μi.H (fun x => (Wi x, Z x)) :=
      (sameLaw_glue_snd (hfg := hlaw) (fun x => (Wi x, Z x))).H_eq
    have e6 : μ'.H (fun z => (Y z.1, Wi z.2, Z z.2)) =
        μ'.H (fun z => (Y z.1, (Wi z.2, Z z.2))) := rfl
    have e7 : μo.H Wo = μi.H Wi := (hlaw.comp Prod.fst).H_eq
    have e8 : μi.H (fun x => (Z x, (Wi x, Xi x))) = μi.H (fun x => ((Xi x, Z x), Wi x)) :=
      μi.H_eq_of_det (X := fun x => (Z x, (Wi x, Xi x))) (Y := fun x => ((Xi x, Z x), Wi x))
        (fun p => ((p.2.2, p.1), p.2.1)) (fun p => (p.1.2, (p.2, p.1.1))) (fun _ _ => rfl)
        (fun _ _ => rfl)
    have e9 : μi.H (fun x => (Wi x, Xi x)) = μi.H (fun x => (Xi x, Wi x)) := μi.H_swap _ _
    have e10 : μi.H (fun x => (Wi x, Z x)) = μi.H (fun x => (Z x, Wi x)) := μi.H_swap _ _
    unfold FinDist.Hc FinDist.Ic FinDist.Hc
    rw [e6] at e1
    linarith
end reglue

end AK
