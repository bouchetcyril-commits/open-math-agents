import Mathlib

open Filter Set MeasureTheory
open scoped Topology

namespace VergerLongueur
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

def gain (v x : ℝ) : ℝ := max (v-x) 0

private theorem pente_bornee {x y : ℝ} (h : x < y) (v : ℝ) :
    ‖slope (gain v) x y‖ ≤ 1 := by
  rw [slope_def_field, Real.norm_eq_abs, abs_le]
  obtain hpos := sub_pos.mpr h
  constructor
  · apply (le_div_iff₀ hpos).2
    unfold gain
    rcases le_total v x with hv | hv
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      linarith
    · rw [max_eq_left (by linarith : 0 ≤ v-x)]
      linarith [le_max_left (v-y) 0]
  · apply (div_le_iff₀ hpos).2
    have hm : gain v y ≤ gain v x := max_le_max_right _ (by linarith)
    linarith

private theorem pente_limite (v x : ℝ) :
    Tendsto (slope (gain v) x) (𝓝[>] x) (𝓝 (if x < v then -1 else 0)) := by
  by_cases hv : x < v
  · rw [if_pos hv]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hv)] with y hxy hyv
    have hy : x < y := hxy
    have hy' : y < v := hyv
    rw [slope_def_field, gain, gain, max_eq_left (by linarith), max_eq_left (by linarith)]
    field_simp [ne_of_gt (sub_pos.mpr hy)]
    ring
  · rw [if_neg hv]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with y hxy
    have hy : x < y := hxy
    simp [slope_def_field, gain, max_eq_right (by linarith : v-y ≤ 0),
      max_eq_right (by linarith : v-x ≤ 0)]

theorem derivee_droite {Y : Ω → ℝ} (hY : Integrable Y μ) (x : ℝ) :
    HasDerivWithinAt (fun y => ∫ ω, gain (Y ω) y ∂μ)
      (-μ.real {ω | x < Y ω}) (Ioi x) x := by
  classical
  have hg (y : ℝ) : Integrable (fun ω => gain (Y ω) y) μ :=
    (hY.sub (integrable_const y)).pos_part
  let F (y : ℝ) (ω : Ω) := slope (gain (Y ω)) x y
  have heq (y : ℝ) : (∫ ω, F y ω ∂μ) = slope (fun u => ∫ ω, gain (Y ω) u ∂μ) x y := by
    simp only [F, slope_def_field, div_eq_mul_inv, integral_mul_const, integral_sub (hg y) (hg x)]
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := F)
    (l := 𝓝[>] x) (f := fun ω => if x < Y ω then (-1:ℝ) else 0) (fun _ => (1:ℝ))
    (Eventually.of_forall fun y => by
      simp only [F, slope_def_field, div_eq_mul_inv]
      exact (((hg y).sub (hg x)).mul_const _).aestronglyMeasurable)
    (by filter_upwards [self_mem_nhdsWithin] with y hy
        exact ae_of_all _ fun ω => pente_bornee hy (Y ω))
    (integrable_const 1) (ae_of_all _ fun ω => pente_limite (Y ω) x)
  have hm : NullMeasurableSet {ω | x < Y ω} μ := hY.aemeasurable.nullMeasurable measurableSet_Ioi
  have hid : (∫ ω, (if x < Y ω then (-1:ℝ) else 0) ∂μ) = -μ.real {ω | x < Y ω} := by
    change (∫ ω, Set.indicator {ω | x < Y ω} (fun _ => (-1:ℝ)) ω ∂μ) = _
    rw [integral_indicator₀ hm, setIntegral_const]
    simp
  apply (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (lt_irrefl x)).2
  simpa only [heq, hid] using hlim

theorem calcul (t x : ℝ) :
    HasDerivAt (fun u : ℝ => (2-u)*Real.exp (-2*t-t*u/2))
      (-(1+t-t*x/2)*Real.exp (-2*t-t*x/2)) x := by
  have h := (((hasDerivAt_const x (2:ℝ)).sub (hasDerivAt_id x)).mul
    (((hasDerivAt_const x (-2*t)).sub (((hasDerivAt_id x).const_mul t).div_const 2)).exp))
  have he : -(1+t-t*x/2)*Real.exp (-2*t-t*x/2) =
      (0-1)*Real.exp (-2*t-t*x/2) + (2-x)*(Real.exp (-2*t-t*x/2)*(0-t*1/2)) := by ring
  rw [he]
  exact h

theorem loi_interieure {Y : Ω → ℝ} (hY : Integrable Y μ) (t : ℝ)
    (moment : ∀ u ∈ Icc (0:ℝ) 2, (∫ ω, gain (Y ω) u ∂μ) = (2-u)*Real.exp (-2*t-t*u/2))
    {x : ℝ} (hx : x ∈ Ico (0:ℝ) 2) :
    μ.real {ω | x < Y ω} = (1+t-t*x/2)*Real.exp (-2*t-t*x/2) := by
  have h := (calcul t x).hasDerivWithinAt (s := Ioi x)
  have he : (fun y => ∫ ω, gain (Y ω) y ∂μ) =ᶠ[𝓝[>] x]
      (fun y => (2-y)*Real.exp (-2*t-t*y/2)) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2)] with y hxy hy
    exact moment y ⟨le_trans hx.1 (le_of_lt hxy), le_of_lt hy⟩
  have hd := h.congr_of_eventuallyEq he (moment x ⟨hx.1,hx.2.le⟩)
  have hu := (uniqueDiffWithinAt_Ioi x).eq_deriv _ (derivee_droite hY x) hd
  linarith

end
end VergerLongueur
#print axioms VergerLongueur.derivee_droite
#print axioms VergerLongueur.calcul
#print axioms VergerLongueur.loi_interieure
