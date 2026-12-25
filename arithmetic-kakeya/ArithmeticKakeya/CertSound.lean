import ArithmeticKakeya.CertDefs

/-! # Soundness of the certificate interpreter -/

namespace AK
open AK.Num

attribute [local irreducible] Q

lemma semT_mono {t : Ty} {n n' : ℕ} {a b c : ℚ} (h : semT t n a b c) (hn : n ≤ n') :
    semT t n' a b c := by
  cases t <;> simp only [semT] at h ⊢
  · exact ⟨@ZC.mono n n' _ _ _ h.1 hn, h.2⟩
  · exact @Row1.mono n n' _ _ h hn
  · exact @Row0.mono n n' _ _ h hn
  · exact @Row2.mono n n' _ _ _ h hn
  · exact @DC.mono n n' _ _ h hn
  · exact ⟨@Obs.mono n n' _ _ h.1 hn, @ClaimC.mono n n' _ _ h.2 hn⟩
  · exact @Out.mono n n' _ _ h hn

lemma sem_of {c : List Stp} {j : ℕ} {t : Ty} (h : (G c j).sem) (ht : (G c j).kd.ty = t) {n : ℕ}
    (hn : (G c j).lev ≤ n) : semT t n (G c j).o1 (G c j).o2 (G c j).o3 := by
  unfold Stp.sem at h; rw [ht] at h; exact semT_mono h hn

lemma J_raw {n : ℕ} {j i : ℚ} (h : Row1 n (1 / (i : ℝ)) ((j : ℝ) / i - 1)) :
    Row1 n ((1 / i : ℚ) : ℝ) ((j / i - 1 : ℚ) : ℝ) := by
  have e1 : ((1 / i : ℚ) : ℝ) = 1 / (i : ℝ) := by push_cast; ring
  have e2 : ((j / i - 1 : ℚ) : ℝ) = (j : ℝ) / i - 1 := by push_cast; ring
  rw [e1, e2]; assumption

lemma V_raw {n : ℕ} {t f r : ℚ} (h : Row2 n (1 / (f : ℝ)) ((t : ℝ) / f - 1) ((r : ℝ) / f)) :
    Row2 n ((1 / f : ℚ) : ℝ) ((t / f - 1 : ℚ) : ℝ) ((r / f : ℚ) : ℝ) := by
  have e1 : ((1 / f : ℚ) : ℝ) = 1 / (f : ℝ) := by push_cast; ring
  have e2 : ((t / f - 1 : ℚ) : ℝ) = (t : ℝ) / f - 1 := by push_cast; ring
  have e3 : ((r / f : ℚ) : ℝ) = (r : ℝ) / f := by push_cast; ring
  rw [e1, e2, e3]; assumption

theorem step_sound (c : List Stp) (i : ℕ) (hB : stepB c i = true)
    (ih : ∀ j < i, (G c j).sem) : (G c i).sem := by
  unfold Stp.sem
  cases hk : (G c i).kd <;> simp only [stepB, hk, decide_eq_true_eq] at hB <;>
    simp only [Kd.ty, semT]
  case oZ =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hB
    refine ⟨?_, by exact_mod_cast h5⟩
    rw [h1, h2, h3]; exact @ZC.mono 96 _ _ _ _ oldZ_sem h4
  case oJ =>
    obtain ⟨h1, h2, h4⟩ := hB
    rw [h1, h2]; exact @Row1.mono 96 _ _ _ oldJ_sem h4
  case oD =>
    obtain ⟨h1, h2, h4⟩ := hB
    rw [h1, h2]; exact @DC.mono 96 _ _ _ oldD_sem h4
  case oA =>
    obtain ⟨h1, h2, h4⟩ := hB
    rw [h1, h2]; exact ⟨@Obs.mono 96 _ _ _ oldA_sem.1 h4, @ClaimC.mono 96 _ _ _ oldA_sem.2 h4⟩
  case oV =>
    obtain ⟨h1, h2, h3, h4⟩ := hB
    rw [h1, h2, h3]; exact @Row2.mono 96 _ _ _ _ oldV_sem h4
  case oL =>
    obtain ⟨h1, h2, h4⟩ := hB
    rw [h1, h2]; exact @Row0.mono 96 _ _ _ oldL_sem h4
  case obs =>
    obtain ⟨hi1, hi2, ht1, ht2, hl0, hl1, hl2, hok⟩ := hB
    obtain ⟨n, hn⟩ : ∃ n, (G c i).lev = n + 4 := ⟨(G c i).lev - 4, by omega⟩
    have s1 := @sem_of c _ _ (ih _ hi1) ht1 n (by omega)
    have s2 := @sem_of c _ _ (ih _ hi2) ht2 n (by omega)
    simp only [semT] at s1 s2
    rw [hn]
    obtain ⟨⟨h1, h2⟩, -⟩ := @sound_obs n _ _ _ _ _ _ _ s1.1 s1.2 s2 hok
    exact ⟨by assumption, by assumption⟩
  case beta =>
    obtain ⟨hi1, hi2, ht1, ht2, hl0, hl1, hl2, hok⟩ := hB
    obtain ⟨n, hn⟩ : ∃ n, (G c i).lev = n + 4 := ⟨(G c i).lev - 4, by omega⟩
    have s1 := @sem_of c _ _ (ih _ hi1) ht1 n (by omega)
    have s2 := @sem_of c _ _ (ih _ hi2) ht2 n (by omega)
    simp only [semT] at s1 s2
    rw [hn]
    exact @sound_beta n _ _ _ _ _ _ s1.1 s1.2 s2 hok
  case r0 =>
    obtain ⟨hi1, hi2, hi3, ht1, ht2, ht3, hl0, hl1, hl2, hl3, hok⟩ := hB
    obtain ⟨n, hn⟩ : ∃ n, (G c i).lev = n + 1 := ⟨(G c i).lev - 1, by omega⟩
    have s1 := @sem_of c _ _ (ih _ hi1) ht1 n (by omega)
    have s2 := @sem_of c _ _ (ih _ hi2) ht2 n (by omega)
    have s3 := @sem_of c _ _ (ih _ hi3) ht3 n (by omega)
    simp only [semT] at s1 s2 s3
    rw [hn]
    exact @sound_renew0 n _ _ _ _ _ _ _ _ s1.1 s2 s3 hok
  case r1 =>
    obtain ⟨hi1, hi2, hi3, ht1, ht2, ht3, hl0, hl1, hl2, hl3, hok⟩ := hB
    obtain ⟨n, hn⟩ : ∃ n, (G c i).lev = n + 1 := ⟨(G c i).lev - 1, by omega⟩
    have s1 := @sem_of c _ _ (ih _ hi1) ht1 n (by omega)
    have s2 := @sem_of c _ _ (ih _ hi2) ht2 n (by omega)
    have s3 := @sem_of c _ _ (ih _ hi3) ht3 n (by omega)
    simp only [semT] at s1 s2 s3
    rw [hn]
    exact @sound_renew1 n _ _ _ _ _ _ _ _ _ s1.1 (J_raw s2) (V_raw s3) hok
  case r2 =>
    obtain ⟨hi1, hi2, hi3, hi4, ht1, ht2, ht3, ht4, hl0, hl1, hl2, hl3, hl4, hok⟩ := hB
    obtain ⟨n, hn⟩ : ∃ n, (G c i).lev = n + 1 := ⟨(G c i).lev - 1, by omega⟩
    have s1 := @sem_of c _ _ (ih _ hi1) ht1 n (by omega)
    have s2 := @sem_of c _ _ (ih _ hi2) ht2 n (by omega)
    have s3 := @sem_of c _ _ (ih _ hi3) ht3 n (by omega)
    have s4 := @sem_of c _ _ (ih _ hi4) ht4 n (by omega)
    simp only [semT] at s1 s2 s3 s4
    rw [hn]
    exact @sound_renew2 n _ _ _ _ _ _ _ _ _ _ _ _ _ s1.1 (J_raw s3) (V_raw s2) (V_raw s4) hok
  case cross =>
    obtain ⟨hi1, hi2, ht1, ht2, hl0, hl1, hl2, hk1, hok⟩ := hB
    obtain ⟨n, hn⟩ : ∃ n, (G c i).lev = n + 4 := ⟨(G c i).lev - 4, by omega⟩
    have s1 := @sem_of c _ _ (ih _ hi1) ht1 n (by omega)
    have s2 := @sem_of c _ _ (ih _ hi2) ht2 n (by omega)
    simp only [semT] at s1 s2
    simp only [KCq_eq, LCq_eq] at hok
    rw [hn]
    exact @sound_cross n (G c i).k1 (by omega) _ _ _ _ _ _ _ s1 s2.1 s2.2 (okCq_iff hk1) hok
  case shift =>
    obtain ⟨hi1, hi2, hi3, ht1, ht2, ht3, hl0, hl1, hl2, hl3, hk1, hok⟩ := hB
    obtain ⟨n, hn⟩ : ∃ n, (G c i).lev = n + 4 := ⟨(G c i).lev - 4, by omega⟩
    have s1 := @sem_of c _ _ (ih _ hi1) ht1 n (by omega)
    have s2 := @sem_of c _ _ (ih _ hi2) ht2 n (by omega)
    have s3 := @sem_of c _ _ (ih _ hi3) ht3 n (by omega)
    simp only [semT] at s1 s2 s3
    simp only [KCq_eq, LCq_eq] at hok
    rw [hn]
    exact @sound_shift n (G c i).k1 (by omega) _ _ _ _ _ _ _ _ s1.2 s2 s3 (okCq_iff hk1) hok
  case retain =>
    obtain ⟨hi1, hi2, hi3, hi4, ht1, ht2, ht3, ht4, hl0, hl1, hl2, hl3, hl4, hk1, hok⟩ := hB
    obtain ⟨n, hn⟩ : ∃ n, (G c i).lev = n + 4 + 4 := ⟨(G c i).lev - 8, by omega⟩
    have s1 := @sem_of c _ _ (ih _ hi1) ht1 n (by omega)
    have s2 := @sem_of c _ _ (ih _ hi2) ht2 n (by omega)
    have s3 := @sem_of c _ _ (ih _ hi3) ht3 n (by omega)
    have s4 := @sem_of c _ _ (ih _ hi4) ht4 n (by omega)
    simp only [semT] at s1 s2 s3 s4
    simp only [KCq_eq, LCq_eq] at hok
    rw [hn]
    exact @sound_retain n (G c i).k1 (by omega) _ _ _ _ _ _ _ _ _ _ _ s1.1 s1.2 s2 s3 s4
      (okCq_iff hk1) hok
  case double =>
    obtain ⟨hi1, hi2, hi3, ht1, ht2, ht3, hl0, hl1, hl2, hl3, hk1, hk2, hok⟩ := hB
    obtain ⟨n, hn⟩ : ∃ n, (G c i).lev = n + (2 * NCh + 9) :=
      ⟨(G c i).lev - DLT, by rw [show 2 * NCh + 9 = DLT from rfl]; omega⟩
    have hD : DLT = 2 * NCh + 9 := rfl
    rw [hD] at hl0 hl1 hl2 hl3
    have s1 := @sem_of c _ _ (ih _ hi1) ht1 n (by omega)
    have s2 := @sem_of c _ _ (ih _ hi2) ht2 n (by omega)
    have s3 := @sem_of c _ _ (ih _ hi3) ht3 n (by omega)
    simp only [semT] at s1 s2 s3
    simp only [KCq_eq, LCq_eq] at hok
    rw [hn]
    have h48 : 48 ≤ n := by
      have : 2 * NCh + 9 = 2809 := rfl
      omega
    exact @sound_double n (G c i).k1 (G c i).k2 h48 _ _ _ _ _ _ _ _ _ s1 s2.1 s2.2 s3
      (okCq_iff hk1) (okCq_iff hk2) hok

theorem cert_sound (c : List Stp) (h : rangeB c 0 c.length = true) :
    ∀ i < c.length, (G c i).sem := by
  have hB : ∀ i < c.length, stepB c i = true := by
    intro i hi
    simp only [rangeB, List.all_eq_true, List.mem_range'_1] at h
    exact h i ⟨by omega, by omega⟩
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih => intro hi; exact step_sound c i (hB i hi) (fun j hj => ih j hj (by omega))

end AK
