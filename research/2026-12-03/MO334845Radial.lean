import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace MO334845Radial

open Filter Set MeasureTheory
open scoped Topology

noncomputable def primitive (v : ℝ) : ℝ :=
  (v^2 * Real.arcsin v⁻¹ + v * Real.sqrt (1-v⁻¹^2)) / 2

lemma hasDerivAt_primitive {v : ℝ} (hv : 1 < v) :
    HasDerivAt primitive (v * Real.arcsin v⁻¹) v := by
  have hv0 : v ≠ 0 := by linarith
  have hi0 : 0 < v⁻¹ := inv_pos.mpr (by linarith)
  have hi1 : v⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr hv
  have hz : 0 < 1-v⁻¹^2 := by nlinarith
  have hs : Real.sqrt (1-v⁻¹^2) ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  have hsq := Real.sq_sqrt hz.le
  have hi := (hasDerivAt_id v).inv hv0
  have harc := (Real.hasDerivAt_arcsin
    (show v⁻¹ ≠ -1 by linarith) (ne_of_lt hi1)).comp v hi
  have hroot := ((hi.pow 2).const_sub 1).sqrt (ne_of_gt hz)
  have h := ((((hasDerivAt_id v).pow 2).mul harc).add
    ((hasDerivAt_id v).mul hroot)).div_const 2
  apply h.congr_deriv
  simp only [id_eq, Function.comp_apply, Pi.pow_apply, Pi.inv_apply,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, one_mul]
  generalize hw : Real.sqrt (1-v⁻¹^2) = w at hsq hs ⊢
  field_simp [hv0, hs]
  field_simp [hv0] at hsq
  nlinarith [hsq]

lemma integral_eq_primitive {a b : ℝ} (ha : 1 < a) (hb : a ≤ b) :
    (∫ v in a..b, v * Real.arcsin v⁻¹) = primitive b - primitive a := by
  have hc : ContinuousOn (fun v : ℝ => v * Real.arcsin v⁻¹) (Set.uIcc a b) := by
    apply continuousOn_id.mul
    apply Real.continuous_arcsin.comp_continuousOn
    apply continuousOn_id.inv₀
    intro x hx
    rw [Set.uIcc_of_le hb] at hx
    have := (Set.mem_Icc.mp hx).1
    change x ≠ 0
    linarith
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hc.intervalIntegrable
  intro x hx
  rw [Set.uIcc_of_le hb] at hx
  exact hasDerivAt_primitive (ha.trans_le (Set.mem_Icc.mp hx).1)

lemma tendsto_arcsin_div :
    Tendsto (fun x : ℝ => Real.arcsin x / x) (𝓝[>] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)).tendsto_slope_zero_right
  simpa [Real.arcsin_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using h


lemma tendsto_mul_arcsin_inv :
    Tendsto (fun v : ℝ => v * Real.arcsin v⁻¹) atTop (𝓝 1) := by
  simpa only [Function.comp_def, div_inv_eq_mul, mul_comm] using
    tendsto_arcsin_div.comp tendsto_inv_atTop_nhdsGT_zero

lemma tendsto_primitive_div :
    Tendsto (fun v : ℝ => primitive v / v) atTop (𝓝 1) := by
  have hr : Tendsto (fun v : ℝ => Real.sqrt (1-v⁻¹^2)) atTop (𝓝 1) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.pow 2)).sqrt)
  have h := (tendsto_mul_arcsin_inv.add hr).div_const 2
  norm_num only at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
  dsimp only [primitive]
  field_simp

lemma tendsto_distance (t : ℝ) (ht : 0 < t) :
    Tendsto (fun ε : ℝ => t/ε) (𝓝[>] 0) atTop := by
  simpa only [div_eq_mul_inv] using
    tendsto_inv_nhdsGT_zero.const_mul_atTop ht

lemma tendsto_scaled_cutoff (t : ℝ) :
    Tendsto (fun ε : ℝ => ε*(t/ε-2)) (𝓝[>] 0) (𝓝 t) := by
  have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (tendsto_const_nhds (x := t)).sub (hε.const_mul 2)
  simp only [mul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hεpos
  have hn : ε ≠ 0 := ne_of_gt hεpos
  field_simp

lemma tendsto_cutoff (t : ℝ) (ht : 0 < t) :
    Tendsto (fun ε : ℝ => t/ε-2) (𝓝[>] 0) atTop := by
  simpa only [sub_eq_add_neg] using
    tendsto_atTop_add_const_right (𝓝[>] 0) (-2) (tendsto_distance t ht)

lemma tendsto_scaled_integral (t a : ℝ) (ht : 0 < t) (ha : 1 < a) :
    Tendsto (fun ε : ℝ => ε * ∫ v in a..(t/ε-2), v * Real.arcsin v⁻¹)
      (𝓝[>] 0) (𝓝 t) := by
  have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hb := tendsto_cutoff t ht
  have h := (tendsto_scaled_cutoff t).mul (tendsto_primitive_div.comp hb)
  simp only [mul_one] at h
  have hsub := h.sub (hε.mul_const (primitive a))
  simp only [zero_mul, sub_zero] at hsub
  apply hsub.congr'
  filter_upwards [hb.eventually_ge_atTop a] with ε hba
  rw [integral_eq_primitive ha hba]
  have hb0 : t/ε-2 ≠ 0 := by linarith
  dsimp only [Function.comp_apply]
  field_simp [hb0]

lemma tendsto_prefactor (t a : ℝ) (ht : 0 < t) :
    Tendsto (fun ε : ℝ =>
      2 * Real.arcsin (t/ε)⁻¹ * ε * ∫ v in a..(t/ε-2), v)
      (𝓝[>] 0) (𝓝 t) := by
  have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hA := tendsto_mul_arcsin_inv.comp (tendsto_distance t ht)
  have hB := ((tendsto_scaled_cutoff t).pow 2).sub ((hε.mul_const a).pow 2)
  have h := hA.mul (hB.div_const t)
  have ht0 : t ≠ 0 := ne_of_gt ht
  simp only [zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, one_mul] at h
  have he : t^2/t=t := by field_simp
  rw [he] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hεpos
  have hε0 : ε ≠ 0 := ne_of_gt hεpos
  rw [integral_id]
  dsimp only [Function.comp_apply]
  field_simp

/-- The angular model with fixed inner cutoff converges to the Kaseorg kernel. -/
theorem truncated_kernel_limit (t a : ℝ) (ht : 0 < t) (ha : 2 ≤ a) :
    Tendsto (fun ε : ℝ =>
      (1 + 2 * Real.arcsin (t/ε)⁻¹ * ε * (∫ v in a..(t/ε-2), v)) *
      Real.exp (-2 * ε * (∫ v in a..(t/ε-2), v * Real.arcsin v⁻¹)))
      (𝓝[>] 0) (𝓝 ((1+t)*Real.exp (-2*t))) := by
  have h1 := (tendsto_prefactor t a ht).const_add 1
  have h2 := Real.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_scaled_integral t a ht (by linarith)).const_mul (-2))
  simpa only [Function.comp_apply, mul_assoc] using h1.mul h2

/-- Any geometrically justified additive error tending to zero preserves the kernel. -/
theorem kernel_limit_of_error (t a : ℝ) (ht : 0 < t) (ha : 2 ≤ a)
    (p : ℝ → ℝ)
    (herr : Tendsto (fun ε : ℝ => p ε -
      (1 + 2 * Real.arcsin (t/ε)⁻¹ * ε * (∫ v in a..(t/ε-2), v)) *
      Real.exp (-2 * ε * (∫ v in a..(t/ε-2), v * Real.arcsin v⁻¹)))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto p (𝓝[>] 0) (𝓝 ((1+t)*Real.exp (-2*t))) := by
  simpa only [sub_add_cancel, zero_add] using herr.add (truncated_kernel_limit t a ht ha)

end MO334845Radial

#print axioms MO334845Radial.hasDerivAt_primitive
#print axioms MO334845Radial.integral_eq_primitive
#print axioms MO334845Radial.tendsto_arcsin_div

#print axioms MO334845Radial.truncated_kernel_limit
#print axioms MO334845Radial.kernel_limit_of_error
