import OMAStatements.S_mo_255634

/-!
Private partial result for MathOverflow 255634 (question by Ben W).
The definitions are those of the repository statement, credited there to jwr404.
Only real inner-product spaces and 1 < p < 2 are treated below.
No assertion about the general Banach-space problem is made.
-/

open scoped BigOperators
open Filter

namespace MO255634Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma exists_signed_sum (x : ℕ → H) (s : Finset ℕ) :
    ∃ a : ℕ →₀ ℝ, a.support = s ∧
      (∀ i ∈ s, |a i| = 1) ∧
      ‖a.sum (fun i c => c • x i)‖ ^ 2 ≤ ∑ i ∈ s, ‖x i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | @insert n s hn ih =>
    obtain ⟨a, ha, habs, hnorm⟩ := ih
    let z := a.sum (fun i c => c • x i)
    have hc : ∃ c : ℝ, |c| = 1 ∧
        ‖z + c • x n‖ ^ 2 ≤ ‖z‖ ^ 2 + ‖x n‖ ^ 2 := by
      by_cases h : ‖z + x n‖ ^ 2 ≤ ‖z‖ ^ 2 + ‖x n‖ ^ 2
      · exact ⟨1, by norm_num, by simpa using h⟩
      · refine ⟨-1, by norm_num, ?_⟩
        have hp := parallelogram_law_with_norm ℝ z (x n)
        simp only [neg_smul, one_smul, ← sub_eq_add_neg]
        nlinarith
    obtain ⟨c, hcabs, hcnorm⟩ := hc
    have hc0 : c ≠ 0 := by intro h; simp [h] at hcabs
    have han : a n = 0 := by simpa [← ha] using hn
    have hs : (Finsupp.single n c : ℕ →₀ ℝ).support = {n} :=
      Finsupp.support_single n hc0
    have hd : Disjoint a.support (Finsupp.single n c).support := by
      simp [ha, hs, hn]
    refine ⟨a + Finsupp.single n c, ?_, ?_, ?_⟩
    · rw [Finsupp.support_add_eq hd, ha, hs]
      simp
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa [han] using hcabs
      · have hin : i ≠ n := by intro h; subst i; exact hn hi
        simpa [Finsupp.single_apply, hin] using habs i hi
    · rw [Finsupp.sum_add_index' (fun i => zero_smul ℝ (x i))
          (fun i b₁ b₂ => add_smul b₁ b₂ (x i)),
          Finsupp.sum_single_index (zero_smul ℝ (x n))]
      rw [Finset.sum_insert hn]
      dsimp [z] at hcnorm
      linarith

lemma ellPNorm_signed (p : ℝ) (a : ℕ →₀ ℝ) (s : Finset ℕ)
    (ha : a.support = s) (habs : ∀ i ∈ s, |a i| = 1) :
    OMA.S_mo_255634.ellPNorm p a = (s.card : ℝ) ^ (1 / p) := by
  classical
  unfold OMA.S_mo_255634.ellPNorm Finsupp.sum
  rw [ha]
  congr 1
  calc
    ∑ i ∈ s, |a i| ^ p = ∑ _i ∈ s, (1 : ℝ) :=
      Finset.sum_congr rfl (fun i hi => by rw [habs i hi, Real.one_rpow])
    _ = s.card := by simp

lemma exists_sqrt_lt_rpow (p δ : ℝ) (hp : 0 < p) (hp2 : p < 2) (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ Real.sqrt (N : ℝ) < δ * (N : ℝ) ^ (1 / p) := by
  have he : 0 < 1 / p - 1 / (2 : ℝ) :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hp hp2)
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / p - 1 / (2 : ℝ))))
      atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop he).comp tendsto_natCast_atTop_atTop
  have hev := hlim.eventually (gt_mem_nhds hδ)
  obtain ⟨N, hN, hsmall⟩ := (eventually_gt_atTop 0 |>.and hev).exists
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨N, hN, ?_⟩
  have heq : Real.sqrt (N : ℝ) =
      (N : ℝ) ^ (-(1 / p - 1 / (2 : ℝ))) * (N : ℝ) ^ (1 / p) := by
    rw [← Real.rpow_add hNr, Real.sqrt_eq_rpow]
    congr 1
    ring
  rw [heq]
  exact mul_lt_mul_of_pos_right hsmall (Real.rpow_pos_of_pos hNr _)

theorem memAC_of_lt_two (p C : ℝ) (hp : 1 < p) (hp2 : p < 2)
    (hC : 0 < C) (T : H →L[ℝ] H) : OMA.S_mo_255634.memAC p C T := by
  classical
  intro x hx ε hε
  have hT : 0 < ‖T‖ + 1 := by positivity
  let δ := min C (ε / (‖T‖ + 1))
  have hδ : 0 < δ := lt_min hC (div_pos hε hT)
  obtain ⟨N, hN, hsmall⟩ := exists_sqrt_lt_rpow p δ (by linarith) hp2 hδ
  obtain ⟨a, ha, habs, hanorm⟩ := exists_signed_sum x (Finset.range N)
  have hpow : OMA.S_mo_255634.ellPNorm p a = (N : ℝ) ^ (1 / p) := by
    simpa using ellPNorm_signed p a (Finset.range N) ha habs
  have hsum : (∑ i ∈ Finset.range N, ‖x i‖ ^ 2) ≤ (N : ℝ) := by
    calc
      (∑ i ∈ Finset.range N, ‖x i‖ ^ 2) ≤ ∑ _i ∈ Finset.range N, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        nlinarith [hx i, norm_nonneg (x i)]
      _ = N := by simp
  have haz : ‖a.sum (fun i c => c • x i)‖ ≤ Real.sqrt (N : ℝ) :=
    Real.le_sqrt_of_sq_le (hanorm.trans hsum)
  have hapos : 0 < (N : ℝ) ^ (1 / p) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have hazC : ‖a.sum (fun i c => c • x i)‖ < C * (N : ℝ) ^ (1 / p) :=
    (haz.trans_lt hsmall).trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hapos.le)
  have hazε : ‖a.sum (fun i c => c • x i)‖ <
      (ε / (‖T‖ + 1)) * (N : ℝ) ^ (1 / p) :=
    (haz.trans_lt hsmall).trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hapos.le)
  refine ⟨a, ?_, by rw [hpow]; exact hazC.le⟩
  have hmap : a.sum (fun i c => c • T (x i)) = T (a.sum (fun i c => c • x i)) := by
    simp [Finsupp.sum]
  rw [hmap, hpow]
  calc
    ‖T (a.sum (fun i c => c • x i))‖ ≤ ‖T‖ * ‖a.sum (fun i c => c • x i)‖ :=
      T.le_opNorm _
    _ ≤ (‖T‖ + 1) * ‖a.sum (fun i c => c • x i)‖ := by
      gcongr
      linarith
    _ < (‖T‖ + 1) * ((ε / (‖T‖ + 1)) * (N : ℝ) ^ (1 / p)) :=
      mul_lt_mul_of_pos_left hazε hT
    _ = ε * (N : ℝ) ^ (1 / p) := by field_simp

theorem AInfty_eq_univ (p : ℝ) (hp : 1 < p) (hp2 : p < 2) :
    OMA.S_mo_255634.AInfty p H = Set.univ := by
  ext T
  simp only [Set.mem_univ, iff_true]
  exact ⟨1, zero_lt_one, memAC_of_lt_two p 1 hp hp2 zero_lt_one T⟩

theorem isClosed_AInfty_of_lt_two (p : ℝ) (hp : 1 < p) (hp2 : p < 2) :
    IsClosed (OMA.S_mo_255634.AInfty p H) := by
  rw [AInfty_eq_univ p hp hp2]
  exact isClosed_univ

end MO255634Hilbert

#print axioms MO255634Hilbert.exists_signed_sum
#print axioms MO255634Hilbert.ellPNorm_signed
#print axioms MO255634Hilbert.memAC_of_lt_two
#print axioms MO255634Hilbert.AInfty_eq_univ
#print axioms MO255634Hilbert.isClosed_AInfty_of_lt_two
