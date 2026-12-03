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




/-!
Private Sobolev component for MathOverflow 457020, 3 December 2026.
The compactly supported coefficients of the proposed extension are in L²,
and the resulting distribution is in H⁻¹ of the plane. Identifying its
restriction to the open disk with the boundary profile still requires an
integration-by-parts argument against test functions; this file does not
claim that last identification.
-/

open MeasureTheory TemperedDistribution Set
open scoped SchwartzMap LineDeriv ENNReal

namespace MO457020SobolevCandidate

noncomputable def cap (z : ℂ) : ℂ := (Real.sqrt (1 - ‖z‖ ^ 2) : ℂ)
noncomputable def fieldX (z : ℂ) : ℂ := -(z.re : ℂ) * cap z
noncomputable def fieldY (z : ℂ) : ℂ := -(z.im : ℂ) * cap z

lemma cap_continuous : Continuous cap := by
  change Continuous (fun z : ℂ => (Real.sqrt (1 - ‖z‖ ^ 2) : ℂ))
  fun_prop

lemma cap_compact : HasCompactSupport cap := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1)
  intro z hz
  have hr : 1 < ‖z‖ := by simpa only [mem_closedBall_zero_iff, not_le] using hz
  have hs : 1 - ‖z‖ ^ 2 ≤ 0 := by nlinarith
  simp only [cap, Real.sqrt_eq_zero_of_nonpos hs, Complex.ofReal_zero]

lemma fieldX_continuous : Continuous fieldX := by
  exact ((Complex.continuous_ofReal.comp Complex.continuous_re).neg).mul cap_continuous

lemma fieldY_continuous : Continuous fieldY := by
  exact ((Complex.continuous_ofReal.comp Complex.continuous_im).neg).mul cap_continuous

lemma fieldX_compact : HasCompactSupport fieldX := cap_compact.mul_left
lemma fieldY_compact : HasCompactSupport fieldY := cap_compact.mul_left

lemma cap_memLp : MemLp cap 2 volume :=
  cap_continuous.memLp_of_hasCompactSupport cap_compact

lemma fieldX_memLp : MemLp fieldX 2 volume :=
  fieldX_continuous.memLp_of_hasCompactSupport fieldX_compact

lemma fieldY_memLp : MemLp fieldY 2 volume :=
  fieldY_continuous.memLp_of_hasCompactSupport fieldY_compact

noncomputable def capDistribution : 𝓢'(ℂ, ℂ) :=
  Lp.toTemperedDistribution (cap_memLp.toLp cap)

noncomputable def fieldXDistribution : 𝓢'(ℂ, ℂ) :=
  Lp.toTemperedDistribution (fieldX_memLp.toLp fieldX)

noncomputable def fieldYDistribution : 𝓢'(ℂ, ℂ) :=
  Lp.toTemperedDistribution (fieldY_memLp.toLp fieldY)

noncomputable def candidateDistribution : 𝓢'(ℂ, ℂ) :=
  ∂_{(1 : ℂ)} fieldXDistribution + ∂_{Complex.I} fieldYDistribution +
    (3 : ℂ) • capDistribution

theorem candidate_memSobolev_neg_one : MemSobolev (-1) 2 candidateDistribution := by
  have hx : MemSobolev 0 2 fieldXDistribution :=
    memSobolev_zero_iff.mpr ⟨fieldX_memLp.toLp fieldX, rfl⟩
  have hy : MemSobolev 0 2 fieldYDistribution :=
    memSobolev_zero_iff.mpr ⟨fieldY_memLp.toLp fieldY, rfl⟩
  have hv : MemSobolev 0 2 capDistribution :=
    memSobolev_zero_iff.mpr ⟨cap_memLp.toLp cap, rfl⟩
  have hx' : MemSobolev (-1) 2 (∂_{(1 : ℂ)} fieldXDistribution) := by
    simpa only [zero_sub] using hx.lineDerivOp (m := (1 : ℂ))
  have hy' : MemSobolev (-1) 2 (∂_{Complex.I} fieldYDistribution) := by
    simpa only [zero_sub] using hy.lineDerivOp (m := Complex.I)
  exact (hx'.add hy').add ((hv.mono (by norm_num : (-1 : ℝ) ≤ 0)).smul (3 : ℂ))

/-- The classical divergence calculation inside the disk. This alone does not
identify the restriction of the distribution against compactly supported tests. -/
theorem classical_divergence_identity (x y : ℝ) (hxy : x ^ 2 + y ^ 2 < 1) :
    deriv (fun t : ℝ => -t * Real.sqrt (1 - t ^ 2 - y ^ 2)) x +
      deriv (fun t : ℝ => -t * Real.sqrt (1 - x ^ 2 - t ^ 2)) y +
      3 * Real.sqrt (1 - x ^ 2 - y ^ 2) =
        (Real.sqrt (1 - x ^ 2 - y ^ 2))⁻¹ := by
  have hp : 0 < 1 - x ^ 2 - y ^ 2 := by linarith
  have hx : HasDerivAt (fun t : ℝ => 1 - t ^ 2 - y ^ 2) (-2 * x) x := by
    simpa [neg_mul] using
      ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)).sub_const (y ^ 2)
  have hy : HasDerivAt (fun t : ℝ => 1 - x ^ 2 - t ^ 2) (-2 * y) y := by
    simpa [neg_mul] using
      ((hasDerivAt_id y).pow 2).const_sub (1 - x ^ 2)
  have hdx := ((hasDerivAt_id x).neg.mul (hx.sqrt (ne_of_gt hp))).deriv
  have hdy := ((hasDerivAt_id y).neg.mul (hy.sqrt (ne_of_gt hp))).deriv
  change deriv (fun t : ℝ => -t * Real.sqrt (1 - t ^ 2 - y ^ 2)) x =
    -1 * Real.sqrt (1 - x ^ 2 - y ^ 2) +
      (-x) * (-2 * x / (2 * Real.sqrt (1 - x ^ 2 - y ^ 2))) at hdx
  change deriv (fun t : ℝ => -t * Real.sqrt (1 - x ^ 2 - t ^ 2)) y =
    -1 * Real.sqrt (1 - x ^ 2 - y ^ 2) +
      (-y) * (-2 * y / (2 * Real.sqrt (1 - x ^ 2 - y ^ 2))) at hdy
  rw [hdx, hdy]
  have hs : Real.sqrt (1 - x ^ 2 - y ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsquare := Real.sq_sqrt hp.le
  field_simp [hs]
  nlinarith

end MO457020SobolevCandidate


namespace MO457020Tests

open MeasureTheory Set

noncomputable def v (z : ℂ) : ℝ := Real.sqrt (1 - z.re ^ 2 - z.im ^ 2)
noncomputable def fx (z : ℂ) : ℝ := -z.re * v z
noncomputable def fy (z : ℂ) : ℝ := -z.im * v z
noncomputable def dfx (z : ℂ) : ℝ := -v z + z.re ^ 2 / v z
noncomputable def dfy (z : ℂ) : ℝ := -v z + z.im ^ 2 / v z
noncomputable def u (z : ℂ) : ℝ := (v z)⁻¹

lemma norm_square (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

lemma v_eq (z : ℂ) : v z = Real.sqrt (1 - ‖z‖ ^ 2) := by
  rw [v, norm_square]
  congr 1
  ring

lemma v_pos {z : ℂ} (hz : z ∈ Metric.ball 0 1) : 0 < v z := by
  rw [v_eq]
  apply Real.sqrt_pos.mpr
  have hr := mem_ball_zero_iff.mp hz
  nlinarith [norm_nonneg z]

lemma v_continuous : Continuous v := by
  change Continuous (fun z : ℂ => Real.sqrt (1 - z.re ^ 2 - z.im ^ 2))
  fun_prop

lemma fx_continuous : Continuous fx := Complex.continuous_re.neg.mul v_continuous
lemma fy_continuous : Continuous fy := Complex.continuous_im.neg.mul v_continuous

lemma dfx_continuousOn : ContinuousOn dfx (Metric.ball 0 1) := by
  exact v_continuous.continuousOn.neg.add
    ((Complex.continuous_re.pow 2).continuousOn.div v_continuous.continuousOn
      (fun z hz => ne_of_gt (v_pos hz)))

lemma dfy_continuousOn : ContinuousOn dfy (Metric.ball 0 1) := by
  exact v_continuous.continuousOn.neg.add
    ((Complex.continuous_im.pow 2).continuousOn.div v_continuous.continuousOn
      (fun z hz => ne_of_gt (v_pos hz)))

lemma u_continuousOn : ContinuousOn u (Metric.ball 0 1) :=
  v_continuous.continuousOn.inv₀ (fun _ hz => ne_of_gt (v_pos hz))

lemma hasFDerivAt_base (z : ℂ) :
    HasFDerivAt (fun w : ℂ => 1 - w.re ^ 2 - w.im ^ 2)
      ((-2 * z.re) • Complex.reCLM + (-2 * z.im) • Complex.imCLM) z := by
  have hr : HasFDerivAt (fun w : ℂ => w.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have hi : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  convert! ((hasFDerivAt_const (1 : ℝ) z).sub (hr.mul hr)).sub (hi.mul hi) using 1
  · ext w
    simp only [pow_two]
    rfl
  · ext w
    simp
    ring

lemma fx_hasLineDeriv {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    HasLineDerivAt ℝ fx (dfx z) z (1 : ℂ) := by
  have hp := v_pos hz
  have hb : 1 - z.re ^ 2 - z.im ^ 2 ≠ 0 := by
    have := Real.sqrt_pos.mp hp
    exact ne_of_gt this
  have hv := (hasFDerivAt_base z).sqrt hb
  have hr : HasFDerivAt (fun w : ℂ => w.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have h := hr.neg.mul hv
  convert! h.hasLineDerivAt (1 : ℂ) using 1
  simp [dfx, v]
  have hs : Real.sqrt (1 - z.re ^ 2 - z.im ^ 2) ≠ 0 := ne_of_gt hp
  field_simp [hs]
  ring

lemma fy_hasLineDeriv {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    HasLineDerivAt ℝ fy (dfy z) z Complex.I := by
  have hp := v_pos hz
  have hb : 1 - z.re ^ 2 - z.im ^ 2 ≠ 0 := by
    have := Real.sqrt_pos.mp hp
    exact ne_of_gt this
  have hv := (hasFDerivAt_base z).sqrt hb
  have hi : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have h := hi.neg.mul hv
  convert! h.hasLineDerivAt Complex.I using 1
  simp [dfy, v]
  have hs : Real.sqrt (1 - z.re ^ 2 - z.im ^ 2) ≠ 0 := ne_of_gt hp
  field_simp [hs]
  ring

lemma divergence_identity {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    dfx z + dfy z + 3 * v z = u z := by
  have hp := v_pos hz
  have hbase : 0 ≤ 1 - z.re ^ 2 - z.im ^ 2 := by
    exact le_of_lt (Real.sqrt_pos.mp hp)
  have hs : v z ^ 2 = 1 - z.re ^ 2 - z.im ^ 2 := Real.sq_sqrt hbase
  dsimp only [dfx, dfy, u]
  field_simp [ne_of_gt hp]
  nlinarith

/-- Compactly supported test products need continuity only on the support. -/
lemma integrable_mul_test {h φ : ℂ → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ)
    (hh : ContinuousOn h (tsupport φ)) : Integrable (fun z => h z * φ z) := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_right h φ).trans (subset_tsupport φ))).mp
  exact (hh.mul hφ.continuousOn).integrableOn_compact hc

theorem profile_mul_test_integrable (φ : ℂ → ℝ) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hD : tsupport φ ⊆ Metric.ball 0 1) :
    Integrable (fun z => u z * φ z) :=
  integrable_mul_test hφ hc (u_continuousOn.mono hD)

theorem test_function_identity (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hD : tsupport φ ⊆ Metric.ball 0 1) :
    (∫ z, u z * φ z) =
      -(∫ z, fx z * fderiv ℝ φ z (1 : ℂ)) -
        (∫ z, fy z * fderiv ℝ φ z Complex.I) + 3 * ∫ z, v z * φ z := by
  have hiX : Integrable (fun z => dfx z * φ z) :=
    integrable_mul_test hφ.continuous hc (dfx_continuousOn.mono hD)
  have hiY : Integrable (fun z => dfy z * φ z) :=
    integrable_mul_test hφ.continuous hc (dfy_continuousOn.mono hD)
  have hiV : Integrable (fun z => v z * φ z) :=
    integrable_mul_test hφ.continuous hc v_continuous.continuousOn
  have hiFx : Integrable (fun z => fx z * φ z) :=
    integrable_mul_test hφ.continuous hc fx_continuous.continuousOn
  have hiFy : Integrable (fun z => fy z * φ z) :=
    integrable_mul_test hφ.continuous hc fy_continuous.continuousOn
  have hφdx : Continuous (fun z => fderiv ℝ φ z (1 : ℂ)) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hφdy : Continuous (fun z => fderiv ℝ φ z Complex.I) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hiFxD : Integrable (fun z => fx z * fderiv ℝ φ z (1 : ℂ)) :=
    integrable_mul_test hφdx (hc.fderiv_apply ℝ (1 : ℂ)) fx_continuous.continuousOn
  have hiFyD : Integrable (fun z => fy z * fderiv ℝ φ z Complex.I) :=
    integrable_mul_test hφdy (hc.fderiv_apply ℝ Complex.I) fy_continuous.continuousOn
  have hX : (∫ z, fx z * fderiv ℝ φ z (1 : ℂ)) = -(∫ z, dfx z * φ z) :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℝ) hiX hiFxD hiFx
      (fun z hz => fx_hasLineDeriv (hD hz))
      (fun z _ => (hφ.differentiable (by norm_num) z).hasFDerivAt.hasLineDerivAt _)
  have hY : (∫ z, fy z * fderiv ℝ φ z Complex.I) = -(∫ z, dfy z * φ z) :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℝ) hiY hiFyD hiFy
      (fun z hz => fy_hasLineDeriv (hD hz))
      (fun z _ => (hφ.differentiable (by norm_num) z).hasFDerivAt.hasLineDerivAt _)
  have heq : (fun z => u z * φ z) =
      (fun z => dfx z * φ z + dfy z * φ z + 3 * (v z * φ z)) := by
    funext z
    by_cases hz : z ∈ tsupport φ
    · rw [← divergence_identity (hD hz)]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hz]
      ring
  rw [heq]
  erw [integral_add (hiX.add hiY) (hiV.const_mul 3), integral_add hiX hiY,
    integral_const_mul]
  rw [hX, hY]
  ring

lemma v_compact : HasCompactSupport v := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1)
  intro z hz
  have hr : 1 < ‖z‖ := by simpa only [mem_closedBall_zero_iff, not_le] using hz
  rw [v_eq, Real.sqrt_eq_zero_of_nonpos (by nlinarith : 1 - ‖z‖ ^ 2 ≤ 0)]

lemma fx_compact : HasCompactSupport fx := v_compact.mul_left
lemma fy_compact : HasCompactSupport fy := v_compact.mul_left

noncomputable def l2 (f : ℂ → ℝ) : ℝ := Real.sqrt (∫ z, f z ^ 2)

lemma l2_nonneg (f : ℂ → ℝ) : 0 ≤ l2 f := Real.sqrt_nonneg _

lemma cauchy_schwarz (f g : ℂ → ℝ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    |∫ z, f z * g z| ≤ l2 f * l2 g := by
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using hf) (by simpa using hg)
  have hn := norm_integral_le_integral_norm (μ := volume) (fun z => f z * g z)
  simp only [Real.norm_eq_abs, abs_mul] at hn
  have hh' : (∫ z, |f z| * |g z|) ≤ l2 f * l2 g := by
    simpa only [l2, Real.norm_eq_abs, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow] using hh
  exact hn.trans hh'

theorem test_function_bound (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hD : tsupport φ ⊆ Metric.ball 0 1) :
    |∫ z, u z * φ z| ≤
      l2 fx * l2 (fun z => fderiv ℝ φ z (1 : ℂ)) +
      l2 fy * l2 (fun z => fderiv ℝ φ z Complex.I) + 3 * l2 v * l2 φ := by
  have hv : MemLp v 2 volume := v_continuous.memLp_of_hasCompactSupport v_compact
  have hx : MemLp fx 2 volume := fx_continuous.memLp_of_hasCompactSupport fx_compact
  have hy : MemLp fy 2 volume := fy_continuous.memLp_of_hasCompactSupport fy_compact
  have hφLp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have hxD : MemLp (fun z => fderiv ℝ φ z (1 : ℂ)) 2 volume :=
    ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ (1 : ℂ))
  have hyD : MemLp (fun z => fderiv ℝ φ z Complex.I) 2 volume :=
    ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ Complex.I)
  have hbX := cauchy_schwarz fx _ hx hxD
  have hbY := cauchy_schwarz fy _ hy hyD
  have hbV := cauchy_schwarz v φ hv hφLp
  rw [test_function_identity φ hφ hc hD]
  have h₁ := abs_add_le (-(∫ z, fx z * fderiv ℝ φ z (1 : ℂ)) -
      ∫ z, fy z * fderiv ℝ φ z Complex.I) (3 * ∫ z, v z * φ z)
  have h₂ := abs_add_le (-(∫ z, fx z * fderiv ℝ φ z (1 : ℂ)))
    (-(∫ z, fy z * fderiv ℝ φ z Complex.I))
  simp only [sub_eq_add_neg, abs_neg, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at h₁ h₂ ⊢
  nlinarith

/-- A fixed bound in the three-component H¹ norm of the test function. -/
theorem exists_uniform_test_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball 0 1 →
        |∫ z, u z * φ z| ≤ C *
          (l2 φ + l2 (fun z => fderiv ℝ φ z (1 : ℂ)) +
            l2 (fun z => fderiv ℝ φ z Complex.I)) := by
  refine ⟨l2 fx + l2 fy + 3 * l2 v, by dsimp [l2]; positivity, ?_⟩
  intro φ hφ hc hD
  have hb := test_function_bound φ hφ hc hD
  have hp := l2_nonneg φ
  have hx := l2_nonneg (fun z => fderiv ℝ φ z (1 : ℂ))
  have hy := l2_nonneg (fun z => fderiv ℝ φ z Complex.I)
  have hfX := l2_nonneg fx
  have hfY := l2_nonneg fy
  have hv := l2_nonneg v
  have hX := mul_le_mul_of_nonneg_left (show l2 (fun z => fderiv ℝ φ z (1 : ℂ)) ≤
      l2 φ + l2 (fun z => fderiv ℝ φ z (1 : ℂ)) + l2 (fun z => fderiv ℝ φ z Complex.I) by linarith) hfX
  have hY := mul_le_mul_of_nonneg_left (show l2 (fun z => fderiv ℝ φ z Complex.I) ≤
      l2 φ + l2 (fun z => fderiv ℝ φ z (1 : ℂ)) + l2 (fun z => fderiv ℝ φ z Complex.I) by linarith) hfY
  have hV := mul_le_mul_of_nonneg_left (show l2 φ ≤
      l2 φ + l2 (fun z => fderiv ℝ φ z (1 : ℂ)) + l2 (fun z => fderiv ℝ φ z Complex.I) by linarith) hv
  nlinarith

end MO457020Tests

namespace MO457020GlobalBridge

open MeasureTheory Set MO457020Tests
open scoped SchwartzMap LineDeriv

lemma integrable_smul_test {h : ℂ → ℝ} {φ : ℂ → ℂ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ)
    (hh : ContinuousOn h (tsupport φ)) : Integrable (fun z => h z • φ z) := by
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
  · exact (hh.smul hφ.continuousOn).integrableOn_compact hc
  · intro z hz
    by_contra hn
    have he := image_eq_zero_of_notMem_tsupport hn
    exact hz (by simp [he])

theorem complex_test_identity (φ : ℂ → ℂ) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hD : tsupport φ ⊆ Metric.ball 0 1) :
    (∫ z, u z • φ z) =
      -(∫ z, fx z • fderiv ℝ φ z (1 : ℂ)) -
        (∫ z, fy z • fderiv ℝ φ z Complex.I) + (3 : ℝ) • ∫ z, v z • φ z := by
  have hiX : Integrable (fun z => dfx z • φ z) :=
    integrable_smul_test hφ.continuous hc (dfx_continuousOn.mono hD)
  have hiY : Integrable (fun z => dfy z • φ z) :=
    integrable_smul_test hφ.continuous hc (dfy_continuousOn.mono hD)
  have hiV : Integrable (fun z => v z • φ z) :=
    integrable_smul_test hφ.continuous hc v_continuous.continuousOn
  have hiFx : Integrable (fun z => fx z • φ z) :=
    integrable_smul_test hφ.continuous hc fx_continuous.continuousOn
  have hiFy : Integrable (fun z => fy z • φ z) :=
    integrable_smul_test hφ.continuous hc fy_continuous.continuousOn
  have hφdx : Continuous (fun z => fderiv ℝ φ z (1 : ℂ)) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hφdy : Continuous (fun z => fderiv ℝ φ z Complex.I) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hiFxD : Integrable (fun z => fx z • fderiv ℝ φ z (1 : ℂ)) :=
    integrable_smul_test hφdx (hc.fderiv_apply ℝ (1 : ℂ)) fx_continuous.continuousOn
  have hiFyD : Integrable (fun z => fy z • fderiv ℝ φ z Complex.I) :=
    integrable_smul_test hφdy (hc.fderiv_apply ℝ Complex.I) fy_continuous.continuousOn
  have hX : (∫ z, fx z • fderiv ℝ φ z (1 : ℂ)) = -(∫ z, dfx z • φ z) :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.lsmul ℝ ℝ) hiX hiFxD hiFx
      (fun z hz => fx_hasLineDeriv (hD hz))
      (fun z _ => (hφ.differentiable (by norm_num) z).hasFDerivAt.hasLineDerivAt _)
  have hY : (∫ z, fy z • fderiv ℝ φ z Complex.I) = -(∫ z, dfy z • φ z) :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.lsmul ℝ ℝ) hiY hiFyD hiFy
      (fun z hz => fy_hasLineDeriv (hD hz))
      (fun z _ => (hφ.differentiable (by norm_num) z).hasFDerivAt.hasLineDerivAt _)
  have heq : (fun z => u z • φ z) =
      (fun z => dfx z • φ z + dfy z • φ z + (3 : ℝ) • (v z • φ z)) := by
    funext z
    by_cases hz : z ∈ tsupport φ
    · rw [← divergence_identity (hD hz)]
      simp only [add_smul, mul_smul]
    · rw [image_eq_zero_of_notMem_tsupport hz]
      simp
  rw [heq]
  erw [integral_add (hiX.add hiY) (hiV.smul (3 : ℝ)), integral_add hiX hiY]
  simp only [Pi.smul_apply]
  rw [integral_smul]
  rw [hX, hY]
  abel

lemma toTemperedDistribution_toLp_apply {f : ℂ → ℂ} (hf : MemLp f 2 volume)
    (φ : 𝓢(ℂ, ℂ)) : Lp.toTemperedDistribution (hf.toLp f) φ = ∫ z, φ z * f z := by
  rw [Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with z hz
  rw [hz, smul_eq_mul]

lemma cap_eq (z : ℂ) : MO457020SobolevCandidate.cap z = (v z : ℂ) := by
  rw [MO457020SobolevCandidate.cap, v_eq]

lemma fx_eq (z : ℂ) : MO457020SobolevCandidate.fieldX z = (fx z : ℂ) := by
  simp only [MO457020SobolevCandidate.fieldX, cap_eq, fx, Complex.ofReal_mul,
    Complex.ofReal_neg]

lemma fy_eq (z : ℂ) : MO457020SobolevCandidate.fieldY z = (fy z : ℂ) := by
  simp only [MO457020SobolevCandidate.fieldY, cap_eq, fy, Complex.ofReal_mul,
    Complex.ofReal_neg]

/-- Exact evaluation of the H⁻¹ candidate on every compactly supported
Schwartz test inside the open disk. -/
theorem candidate_restrict_eq_profile (φ : 𝓢(ℂ, ℂ))
    (hc : HasCompactSupport (φ : ℂ → ℂ))
    (hD : tsupport (φ : ℂ → ℂ) ⊆ Metric.ball 0 1) :
    MO457020SobolevCandidate.candidateDistribution φ = ∫ z, u z • φ z := by
  have hφ : ContDiff ℝ 1 (φ : ℂ → ℂ) := φ.smooth 1
  have he := complex_test_identity (φ : ℂ → ℂ) hφ hc hD
  have hX := toTemperedDistribution_toLp_apply MO457020SobolevCandidate.fieldX_memLp
    (- ∂_{(1 : ℂ)} φ)
  have hY := toTemperedDistribution_toLp_apply MO457020SobolevCandidate.fieldY_memLp
    (- ∂_{Complex.I} φ)
  have hV := toTemperedDistribution_toLp_apply MO457020SobolevCandidate.cap_memLp φ
  change MO457020SobolevCandidate.fieldXDistribution (- ∂_{(1 : ℂ)} φ) +
    MO457020SobolevCandidate.fieldYDistribution (- ∂_{Complex.I} φ) +
    (3 : ℂ) • MO457020SobolevCandidate.capDistribution φ = _
  change MO457020SobolevCandidate.fieldXDistribution (- ∂_{(1 : ℂ)} φ) = _ at hX
  change MO457020SobolevCandidate.fieldYDistribution (- ∂_{Complex.I} φ) = _ at hY
  change MO457020SobolevCandidate.capDistribution φ = _ at hV
  rw [hX, hY, hV]
  simp only [neg_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    fx_eq, fy_eq, cap_eq, neg_mul, integral_neg]
  simp only [Complex.real_smul, smul_eq_mul, mul_comm] at he ⊢
  exact he.symm

lemma u_eq_boundaryProfile : u = MO457020Plane.boundaryProfile := by
  funext z
  rw [u, v_eq]
  rfl

/-- One explicit global H⁻¹ distribution realizes the boundary profile on D. -/
theorem exists_sobolev_extension :
    ∃ T : 𝓢'(ℂ, ℂ), TemperedDistribution.MemSobolev (-1) 2 T ∧
      ∀ φ : 𝓢(ℂ, ℂ), HasCompactSupport (φ : ℂ → ℂ) →
        tsupport (φ : ℂ → ℂ) ⊆ Metric.ball 0 1 →
          T φ = ∫ z, MO457020Plane.boundaryProfile z • φ z := by
  refine ⟨MO457020SobolevCandidate.candidateDistribution,
    MO457020SobolevCandidate.candidate_memSobolev_neg_one, ?_⟩
  intro φ hc hD
  simpa only [u_eq_boundaryProfile] using candidate_restrict_eq_profile φ hc hD

theorem exists_sobolev_extension_order (N : ℕ) (hN : 1 ≤ N) :
    ∃ T : 𝓢'(ℂ, ℂ), TemperedDistribution.MemSobolev (-(N : ℝ)) 2 T ∧
      ∀ φ : 𝓢(ℂ, ℂ), HasCompactSupport (φ : ℂ → ℂ) →
        tsupport (φ : ℂ → ℂ) ⊆ Metric.ball 0 1 →
          T φ = ∫ z, MO457020Plane.boundaryProfile z • φ z := by
  obtain ⟨T, hT, hlocal⟩ := exists_sobolev_extension
  refine ⟨T, hT.mono ?_, hlocal⟩
  have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

/-- A smooth profile whose every polynomially weighted square is nonintegrable,
with a global H⁻ᴺ extension for every positive integer N. The local restriction
is stated explicitly on all compactly supported Schwartz tests in the disk. -/
theorem full_counterexample (N : ℕ) (hN : 1 ≤ N) :
    ContDiffOn ℝ ⊤ MO457020Plane.boundaryProfile (Metric.ball 0 1) ∧
      (∀ k : ℕ, (∫⁻ z : ℂ in Metric.ball 0 1 \ {0},
        ENNReal.ofReal (‖z‖ ^ (2 * k) * MO457020Plane.boundaryProfile z ^ 2)) = ∞) ∧
      ∃ T : 𝓢'(ℂ, ℂ), TemperedDistribution.MemSobolev (-(N : ℝ)) 2 T ∧
        ∀ φ : 𝓢(ℂ, ℂ), HasCompactSupport (φ : ℂ → ℂ) →
          tsupport (φ : ℂ → ℂ) ⊆ Metric.ball 0 1 →
            T φ = ∫ z, MO457020Plane.boundaryProfile z • φ z :=
  ⟨MO457020Plane.boundaryProfile_smooth,
    MO457020Plane.weighted_profile_punctured_lintegral_eq_top,
    exists_sobolev_extension_order N hN⟩

end MO457020GlobalBridge


#print axioms MO457020Tests.profile_mul_test_integrable
#print axioms MO457020Tests.exists_uniform_test_bound
#print axioms MO457020GlobalBridge.full_counterexample
