import Mathlib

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

#print axioms MO457020Tests.test_function_identity
#print axioms MO457020Tests.exists_uniform_test_bound
