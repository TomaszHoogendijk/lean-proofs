import BatchCodesEvenQ.Geometry

/-!
# Functional batch codes

Requests are vectors, indexed by positions so that repetitions matter.
Servers are column indices. An arbitrary matrix may have repeated or zero
columns. The minimum uses ordinary recovery, without any locality restriction.
-/

namespace BatchCodesEvenQ
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] {s : ℕ} {I B : Type*}

/-- The requested vector is in the span of the indexed columns. -/
def Recovers (C : B → Vec K s) (r : Vec K s) (A : Finset B) : Prop :=
  r ∈ Submodule.span K (C '' (A : Set B))

/-- Serving with arbitrary recovery sets, as in §2.5. -/
def Serves (C : B → Vec K s) (r : I → Vec K s) : Prop :=
  ∃ A : I → Finset B, Pairwise (fun i j => Disjoint (A i) (A j)) ∧
    ∀ i, Recovers C (r i) (A i)

/-- Locality two, with redundant servers removed. A pair uses two distinct
projective points, both different from the requested one. -/
def LocalRecovery (C : B → Vec K s) (r : Vec K s) (A : Finset B) : Prop :=
  (∃ i : B, A = {i} ∧ ∃ a : K, a ≠ 0 ∧ r = a • C i) ∨
  (∃ i j : B, A = {i,j} ∧ i ≠ j ∧ orbit (C i) ≠ orbit (C j) ∧
    orbit r ≠ orbit (C i) ∧ orbit r ≠ orbit (C j) ∧
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ r = a • C i + b • C j)

/-- Disjoint recovery sets of the preceding, stronger form. -/
def ServesLocally (C : B → Vec K s) (r : I → Vec K s) : Prop :=
  ∃ A : I → Finset B, Pairwise (fun i j => Disjoint (A i) (A j)) ∧
    ∀ i, LocalRecovery C (r i) (A i)

theorem LocalRecovery.recovers {C : B → Vec K s} {r : Vec K s} {A : Finset B}
    (h : LocalRecovery C r A) : Recovers C r A := by
  unfold Recovers
  rcases h with ⟨i, rfl, a, _, he⟩ | ⟨i, j, rfl, _, _, _, _, a, b, _, _, he⟩
  · rw [Finset.coe_singleton, Set.image_singleton]
    exact Submodule.mem_span_singleton.mpr ⟨a, he.symm⟩
  · rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    exact Submodule.mem_span_pair.mpr ⟨a, b, he.symm⟩

theorem ServesLocally.serves {C : B → Vec K s} {r : I → Vec K s}
    (h : ServesLocally C r) : Serves C r := by
  obtain ⟨A, hd, ha⟩ := h
  exact ⟨A, hd, fun i => (ha i).recovers⟩

/-- Injectively relabel the indices of an individual recovery set. -/
theorem LocalRecovery.map {C : B → Vec K s} {r : Vec K s} {A : Finset B}
    (h : LocalRecovery C r A) {B' : Type*} (e : B ↪ B') {C' : B' → Vec K s}
    (he : ∀ i, C' (e i) = C i) : LocalRecovery C' r (A.map e) := by
  rcases h with ⟨x, hA, a, ha, hr⟩ | ⟨x, y, hA, hn, hd, hx, hy, a, b, ha, hb, hr⟩
  · left
    exact ⟨e x, by simp [hA], a, ha, by rwa [he]⟩
  · right
    refine ⟨e x, e y, by simp [hA], e.injective.ne hn, ?_, ?_, ?_, a, b, ha, hb, ?_⟩
    · rwa [he, he]
    · rwa [he]
    · rwa [he]
    · rwa [he, he]

/-- Transport the serving property to another indexing of the columns. -/
theorem ServesLocally.reindex {C : B → Vec K s} {r : I → Vec K s}
    (h : ServesLocally C r) {B' : Type*} (e : B ≃ B') : ServesLocally (C ∘ e.symm) r := by
  obtain ⟨A, hd, ha⟩ := h
  exact ⟨fun i => (A i).map e.toEmbedding,
    fun i j hij => (Finset.disjoint_map _).mpr (hd hij),
    fun i => (ha i).map _ (fun x => by simp)⟩

/-- The matrix serves all ordered lists of t nonzero requests. -/
def IsBatch {n : ℕ} (M : Matrix (Fin s) (Fin n) K) (t : ℕ) : Prop :=
  ∀ r : Fin t → Vec K s, (∀ i, r i ≠ 0) → Serves M.col r

/-- Minimum length over the specified field K. -/
def FBOver (K : Type*) [Field K] (s t : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ M : Matrix (Fin s) (Fin n) K, IsBatch M t}

end
end BatchCodesEvenQ
