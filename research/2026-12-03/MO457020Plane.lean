import OMAStatements.S_mo_457020

/-
Radial boundary obstruction from the limited statement formalized by @Genbox.
Source: https://mathoverflow.net/questions/457020 .
The first lemma reuses the verified radial proof using Mathlib's simple-pole criterion.
The following private extension proves the two-dimensional infinite integral
and smoothness on the open disk. Sobolev membership of the profile is not claimed here.
-/

open Filter Asymptotics MeasureTheory Set
open scoped Topology ENNReal

namespace MO457020Plane

theorem radial_not_intervalIntegrable : type_of% @OMA.S_mo_457020.main := by
  intro k
  let f : ℝ → ℝ := fun r => r ^ (2 * k + 1) / (1 - r ^ 2)
  let h : ℝ → ℝ := fun r => -(r + 1) / r ^ (2 * k + 1)
  have hc : ContinuousAt h 1 := by
    dsimp [h]
    fun_prop (disch := norm_num)
  have hb : h =O[𝓝[≠] (1 : ℝ)] (fun _ => (1 : ℝ)) :=
    (hc.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have he : (fun r : ℝ => h r * f r) =ᶠ[𝓝[≠] (1 : ℝ)]
      (fun r => (r - 1)⁻¹) := by
    have hp : ∀ᶠ r : ℝ in 𝓝[≠] (1 : ℝ), 0 < r :=
      (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [hp, self_mem_nhdsWithin] with r hr hne
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hne
    have hrp : r + 1 ≠ 0 := by positivity
    have hr2 : 1 - r ^ 2 ≠ 0 := by
      intro hz
      have : (r - 1) * (r + 1) = 0 := by nlinarith
      exact (mul_ne_zero hr1 hrp) this
    dsimp [f, h]
    field_simp [hr0, hr1, hr2]
    ring
  apply not_intervalIntegrable_of_sub_inv_isBigO_punctured
    (f := f) (c := 1) ?_ (by norm_num) (by norm_num [uIcc_of_le])
  simpa only [one_mul] using
    ((hb.mul (isBigO_refl f (𝓝[≠] (1 : ℝ)))).congr' he EventuallyEq.rfl)

lemma radial_lintegral_eq_top (k : ℕ) :
    (∫⁻ r : ℝ in Ioo (1 / 2) 1,
      ENNReal.ofReal (r ^ (2 * k + 1) / (1 - r ^ 2))) = ∞ := by
  have hm : Measurable (fun r : ℝ => r ^ (2 * k + 1) / (1 - r ^ 2)) := by
    fun_prop
  have hpos : 0 ≤ᵐ[volume.restrict (Ioo (1 / 2 : ℝ) 1)]
      (fun r : ℝ => r ^ (2 * k + 1) / (1 - r ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr0 : 0 ≤ r := by linarith [hr.1]
    exact div_nonneg (pow_nonneg hr0 _) (by nlinarith [hr.2])
  by_contra htop
  have hf : IntegrableOn (fun r : ℝ => r ^ (2 * k + 1) / (1 - r ^ 2))
      (Ioo (1 / 2) 1) :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hpos).mpr
      (lt_top_iff_ne_top.mpr htop)⟩
  exact radial_not_intervalIntegrable k
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hf)

noncomputable def boundaryProfile (z : ℂ) : ℝ :=
  (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹

lemma weighted_profile_eq (k : ℕ) {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    ‖z‖ ^ (2 * k) * boundaryProfile z ^ 2 = ‖z‖ ^ (2 * k) / (1 - ‖z‖ ^ 2) := by
  have hr : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hp : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [boundaryProfile, inv_pow, Real.sq_sqrt hp, div_eq_mul_inv]

/-- The two-dimensional weighted square of the boundary profile has infinite integral.
The complex plane carries its usual two-dimensional Lebesgue measure. -/
theorem weighted_profile_lintegral_eq_top (k : ℕ) :
    (∫⁻ z : ℂ in Metric.ball 0 1,
      ENNReal.ofReal (‖z‖ ^ (2 * k) * boundaryProfile z ^ 2)) = ∞ := by
  let F : ℂ → ℝ≥0∞ := (Metric.ball 0 1).indicator
    (fun z => ENNReal.ofReal (‖z‖ ^ (2 * k) * boundaryProfile z ^ 2))
  let P : Set (ℝ × ℝ) := Ioo (1 / 2) 1 ×ˢ Ioo (-Real.pi) Real.pi
  have hP : MeasurableSet P := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : P ⊆ polarCoord.target := by
    intro p hp
    refine ⟨?_, hp.2⟩
    change 0 < p.1
    linarith [hp.1.1]
  have heq : ∀ p ∈ P,
      ENNReal.ofReal p.1 • F (Complex.polarCoord.symm p) =
        ENNReal.ofReal (p.1 ^ (2 * k + 1) / (1 - p.1 ^ 2)) := by
    intro p hp
    have hr : 0 < p.1 := by linarith [hp.1.1]
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
    have hin : Complex.polarCoord.symm p ∈ Metric.ball 0 1 := by
      rw [mem_ball_zero_iff, hnorm]
      exact hp.1.2
    dsimp only [F]
    rw [Set.indicator_of_mem hin, weighted_profile_eq k hin, hnorm]
    change ENNReal.ofReal p.1 * ENNReal.ofReal (p.1 ^ (2 * k) / (1 - p.1 ^ 2)) = _
    rw [← ENNReal.ofReal_mul hr.le]
    congr 1
    rw [pow_succ]
    ring
  have hm : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (p.1 ^ (2 * k + 1) / (1 - p.1 ^ 2))) := by fun_prop
  have hprod : (∫⁻ p in P,
      ENNReal.ofReal (p.1 ^ (2 * k + 1) / (1 - p.1 ^ 2))) = ∞ := by
    change (∫⁻ p in Ioo (1 / 2 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal (p.1 ^ (2 * k + 1) / (1 - p.1 ^ 2))
        ∂(volume.prod volume)) = ∞
    rw [setLIntegral_prod_symm _ hm.aemeasurable]
    simp only [radial_lintegral_eq_top k]
    have hangle : volume (Ioo (-Real.pi) Real.pi) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos]))
    rw [lintegral_const]
    simpa only [Measure.restrict_apply_univ] using ENNReal.top_mul hangle
  have htop : (∫⁻ p in P, ENNReal.ofReal p.1 • F (Complex.polarCoord.symm p)) = ∞ := by
    rw [setLIntegral_congr_fun hP heq]
    exact hprod
  have hmono : (∫⁻ p in P, ENNReal.ofReal p.1 • F (Complex.polarCoord.symm p)) ≤
      ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • F (Complex.polarCoord.symm p) :=
    lintegral_mono_set hsub
  rw [htop, Complex.lintegral_comp_polarCoord_symm F] at hmono
  have hf : (∫⁻ z, F z) = ∞ := top_unique hmono
  simpa only [F, lintegral_indicator measurableSet_ball] using hf

theorem weighted_profile_not_integrable (k : ℕ) :
    ¬ IntegrableOn (fun z : ℂ => ‖z‖ ^ (2 * k) * boundaryProfile z ^ 2)
      (Metric.ball 0 1) := by
  intro h
  have hn : 0 ≤ᵐ[volume.restrict (Metric.ball (0 : ℂ) 1)]
      (fun z : ℂ => ‖z‖ ^ (2 * k) * boundaryProfile z ^ 2) :=
    Filter.Eventually.of_forall (fun z => by positivity)
  have hf := (hasFiniteIntegral_iff_ofReal hn).mp h.2
  rw [weighted_profile_lintegral_eq_top k] at hf
  exact (lt_irrefl ∞) hf

theorem weighted_profile_punctured_lintegral_eq_top (k : ℕ) :
    (∫⁻ z : ℂ in Metric.ball 0 1 \ {0},
      ENNReal.ofReal (‖z‖ ^ (2 * k) * boundaryProfile z ^ 2)) = ∞ := by
  rw [setLIntegral_congr (sdiff_null_ae_eq_self (measure_singleton (0 : ℂ)))]
  exact weighted_profile_lintegral_eq_top k

theorem boundaryProfile_smooth :
    ContDiffOn ℝ ⊤ boundaryProfile (Metric.ball 0 1) := by
  have hbase : ContDiff ℝ ⊤ (fun z : ℂ => 1 - ‖z‖ ^ 2) := by
    simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : ContDiff ℝ ⊤ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
    have him : ContDiff ℝ ⊤ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
    exact contDiff_const.sub ((hre.mul hre).add (him.mul him))
  have hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < 1 - ‖z‖ ^ 2 := by
    intro z hz
    have hnorm := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  exact (hbase.contDiffOn.sqrt (fun z hz => ne_of_gt (hpos z hz))).inv
    (fun z hz => ne_of_gt (Real.sqrt_pos.mpr (hpos z hz)))

end MO457020Plane

#print axioms MO457020Plane.weighted_profile_lintegral_eq_top
#print axioms MO457020Plane.weighted_profile_not_integrable
#print axioms MO457020Plane.weighted_profile_punctured_lintegral_eq_top
#print axioms MO457020Plane.boundaryProfile_smooth

