import OMAStatements.S_mo_255634

/-!
Private general compact-operator inclusion for the exact definitions of MO255634.
The witness has coefficients 1 and -1 at two distinct indices.
No assertion of the general closedness conjecture is used.
-/

open scoped BigOperators
open Filter

namespace MO255634Compact

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma exists_close_images (T : X →L[ℝ] X) (hT : IsCompactOperator T)
    (x : ℕ → X) (hx : ∀ n, ‖x n‖ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ i j : ℕ, i ≠ j ∧ ‖T (x i) - T (x j)‖ < ε := by
  obtain ⟨K, hK, hTK⟩ := hT.image_closedBall_subset_compact (f := T.toLinearMap) 1
  have hxK (n : ℕ) : T (x n) ∈ K := by
    apply hTK
    exact ⟨x n, by simpa [Metric.mem_closedBall, dist_zero_right] using hx n, rfl⟩
  obtain ⟨y, _, φ, hφ, hlim⟩ := hK.tendsto_subseq hxK
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (by positivity)
  refine ⟨φ N, φ (N + 1), ne_of_lt (hφ (by omega)), ?_⟩
  have h₁ := hN N le_rfl
  have h₂ := hN (N + 1) (by omega)
  have htri := dist_triangle (T (x (φ N))) y (T (x (φ (N + 1))))
  simp only [Function.comp_apply] at h₁ h₂
  rw [dist_comm y] at htri
  rw [← dist_eq_norm]
  linarith

lemma two_coefficients_norm (p : ℝ) (hp : 0 < p) (i j : ℕ) (hij : i ≠ j) :
    OMA.S_mo_255634.ellPNorm p (Finsupp.single i 1 + Finsupp.single j (-1)) =
      (2 : ℝ) ^ (1 / p) := by
  unfold OMA.S_mo_255634.ellPNorm
  rw [Finsupp.sum_single_add_single i j 1 (-1) _ hij]
  · norm_num
  · intro k
    simp [Real.zero_rpow (ne_of_gt hp)]

theorem memAC_of_compact (p : ℝ) (hp : 0 < p) (T : X →L[ℝ] X)
    (hT : IsCompactOperator T) :
    OMA.S_mo_255634.memAC p ((2 : ℝ) ^ (1 - 1 / p)) T := by
  classical
  intro x hx ε hε
  obtain ⟨i, j, hij, hclose⟩ := exists_close_images T hT x hx
    (ε * (2 : ℝ) ^ (1 / p)) (by positivity)
  let a : ℕ →₀ ℝ := Finsupp.single i 1 + Finsupp.single j (-1)
  have hn : OMA.S_mo_255634.ellPNorm p a = (2 : ℝ) ^ (1 / p) :=
    two_coefficients_norm p hp i j hij
  have hs (f : ℕ → X) : a.sum (fun k c => c • f k) = f i - f j := by
    dsimp [a]
    rw [Finsupp.sum_single_add_single i j 1 (-1) _ hij (fun k => zero_smul ℝ (f k))]
    simp [sub_eq_add_neg]
  refine ⟨a, ?_, ?_⟩
  · rw [hs, hn]
    exact hclose
  · rw [hs, hn]
    have he : (2 : ℝ) ^ (1 - 1 / p) * (2 : ℝ) ^ (1 / p) = 2 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      ring_nf
      exact Real.rpow_one 2
    rw [he]
    exact (norm_sub_le _ _).trans (by linarith [hx i, hx j])

theorem memAC_two_of_compact (p : ℝ) (hp : 0 < p) (T : X →L[ℝ] X)
    (hT : IsCompactOperator T) : OMA.S_mo_255634.memAC p 2 T := by
  intro x hx ε hε
  obtain ⟨a, haT, ha⟩ := memAC_of_compact p hp T hT x hx ε hε
  refine ⟨a, haT, ha.trans ?_⟩
  apply mul_le_mul_of_nonneg_right
  · calc
      (2 : ℝ) ^ (1 - 1 / p) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [one_div_pos.mpr hp])
      _ = 2 := Real.rpow_one 2
  · unfold OMA.S_mo_255634.ellPNorm Finsupp.sum
    positivity

theorem mem_AInfty_of_compact (p : ℝ) (hp : 0 < p) (T : X →L[ℝ] X)
    (hT : IsCompactOperator T) : T ∈ OMA.S_mo_255634.AInfty p X :=
  ⟨2, by norm_num, memAC_two_of_compact p hp T hT⟩

end MO255634Compact

#print axioms MO255634Compact.exists_close_images
#print axioms MO255634Compact.memAC_of_compact
#print axioms MO255634Compact.memAC_two_of_compact
#print axioms MO255634Compact.mem_AInfty_of_compact



/-! A private noncompactness witness, without an approximation-property assumption. -/

namespace MO255634Separated

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem exists_separated_images (T : X →L[ℝ] X) (hT : ¬ IsCompactOperator T) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ x : ℕ → X,
      (∀ n, ‖x n‖ ≤ 1) ∧ Pairwise (fun i j => δ ≤ ‖T (x i) - T (x j)‖) := by
  classical
  have hnot : ¬ TotallyBounded (T '' Metric.closedBall (0 : X) 1) := by
    intro hb
    apply hT
    apply (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap
      (by norm_num : (0 : ℝ) < 1)).mpr
    exact hb.closure.isCompact_of_isClosed isClosed_closure
  rw [Metric.totallyBounded_iff] at hnot
  push Not at hnot
  obtain ⟨δ, hδ, hcover⟩ := hnot
  have hnext (s : Finset X) (_hs : ∀ x ∈ s, ‖x‖ ≤ 1) :
      ∃ y : X, ‖y‖ ≤ 1 ∧ ∀ x ∈ s, δ ≤ ‖T x - T y‖ := by
    have hn := hcover (T '' (s : Set X)) (s.finite_toSet.image T)
    rw [Set.not_subset] at hn
    obtain ⟨z, ⟨y, hy, rfl⟩, hz⟩ := hn
    refine ⟨y, by simpa [Metric.mem_closedBall, dist_zero_right] using hy, ?_⟩
    intro x hx
    by_contra hdist
    apply hz
    refine Set.mem_iUnion.mpr ⟨T x, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · exact ⟨x, hx, rfl⟩
    · apply Metric.mem_ball.mpr
      simpa [dist_eq_norm, norm_sub_rev] using lt_of_not_ge hdist
  obtain ⟨x, hx, hsep⟩ := exists_seq_of_forall_finset_exists
    (fun x : X => ‖x‖ ≤ 1) (fun x y : X => δ ≤ ‖T x - T y‖) hnext
  refine ⟨δ, hδ, x, hx, ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hsep i j h
  · simpa only [norm_sub_rev] using hsep j i h

end MO255634Separated

#print axioms MO255634Separated.exists_separated_images
