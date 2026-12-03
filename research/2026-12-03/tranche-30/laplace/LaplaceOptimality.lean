import OMAStatements.S_arxiv_2605_16906

/-! Recherche privée, 3 décembre 2026. Optimalité exacte du paramètre de
comparaison entre deux lois de Laplace, pour toute dimension finie, zéro compris.
Le sens suffisant reprend l'argument triangulaire du module privé racine.
La nécessité utilise un rectangle de volume un où le ratio maximal est atteint. -/

open MeasureTheory Set
open scoped BigOperators ENNReal
open OMA.S_arxiv_2605_16906

namespace LaplaceOptimality

noncomputable def lower {d : ℕ} (u v : Fin d → ℝ) (i : Fin d) : ℝ :=
  if u i ≤ v i then u i - 1 else u i

noncomputable def upper {d : ℕ} (u v : Fin d → ℝ) (i : Fin d) : ℝ :=
  if u i ≤ v i then u i else u i + 1

def rectangle {d : ℕ} (u v : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Icc (lower u v) (upper u v)

theorem measurable_rectangle {d : ℕ} (u v : Fin d → ℝ) :
    MeasurableSet (rectangle u v) := measurableSet_Icc

theorem volume_rectangle {d : ℕ} (u v : Fin d → ℝ) :
    volume (rectangle u v) = 1 := by
  rw [rectangle, Real.volume_Icc_pi]
  have h (i : Fin d) : upper u v i - lower u v i = 1 := by
    unfold upper lower
    split_ifs <;> ring
  simp only [h, ENNReal.ofReal_one, Finset.prod_const_one]

theorem distance_on_rectangle {d : ℕ} (u v z : Fin d → ℝ)
    (hz : z ∈ rectangle u v) :
    l1Dist z v = l1Dist z u + l1Dist u v := by
  unfold l1Dist
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hlo := hz.1 i
  have hhi := hz.2 i
  by_cases h : u i ≤ v i
  · simp only [upper, if_pos h] at hhi
    rw [abs_of_nonpos (by linarith : z i - v i ≤ 0),
      abs_of_nonpos (by linarith : z i - u i ≤ 0),
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · simp only [lower, if_neg h] at hlo
    have hvu := le_of_lt (lt_of_not_ge h)
    rw [abs_of_nonneg (by linarith : 0 ≤ z i - v i),
      abs_of_nonneg (sub_nonneg.mpr hlo), abs_of_nonneg (sub_nonneg.mpr hvu)]
    ring

theorem density_ratio_on_rectangle {d : ℕ} (u v : Fin d → ℝ)
    {b : ℝ} (_hb : 0 < b) {z : Fin d → ℝ} (hz : z ∈ rectangle u v) :
    laplaceDensity b u z =
      ENNReal.ofReal (Real.exp (l1Dist u v / b)) * laplaceDensity b v z := by
  unfold laplaceDensity
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  have he : -l1Dist z u / b = l1Dist u v / b + -l1Dist z v / b := by
    rw [distance_on_rectangle u v z hz]
    ring
  rw [he, Real.exp_add]
  ring

theorem measurable_density {d : ℕ} (b : ℝ) (v : Fin d → ℝ) :
    Measurable (laplaceDensity b v) := by
  unfold laplaceDensity l1Dist
  fun_prop

theorem density_pos {d : ℕ} {b : ℝ} (hb : 0 < b) (v z : Fin d → ℝ) :
    0 < laplaceDensity b v z := by
  unfold laplaceDensity
  apply ENNReal.ofReal_pos.mpr
  positivity

theorem density_le_constant {d : ℕ} {b : ℝ} (hb : 0 < b) (v z : Fin d → ℝ) :
    laplaceDensity b v z ≤ ENNReal.ofReal ((2*b)⁻¹^d) := by
  apply ENNReal.ofReal_le_ofReal
  have he : Real.exp (-l1Dist z v / b) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hd : 0 ≤ l1Dist z v := Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) hb.le
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (mul_one _)

theorem rectangle_mass_pos_finite {d : ℕ} {b : ℝ} (hb : 0 < b)
    (u v : Fin d → ℝ) :
    0 < laplaceRelease b v (rectangle u v) ∧
      laplaceRelease b v (rectangle u v) < ⊤ := by
  simp only [laplaceRelease, if_neg hb.ne', withDensity_apply _ (measurable_rectangle u v)]
  constructor
  · rw [setLIntegral_pos_iff (measurable_density b v)]
    have hs : Function.support (laplaceDensity b v) = univ := by
      ext z
      simp [Function.mem_support, (density_pos hb v z).ne']
    rw [hs, univ_inter, volume_rectangle]
    norm_num
  · have hbound := lintegral_mono (μ := volume.restrict (rectangle u v))
      (density_le_constant hb v)
    simp only [lintegral_const, Measure.restrict_apply_univ, volume_rectangle, mul_one] at hbound
    exact hbound.trans_lt ENNReal.ofReal_lt_top

theorem rectangle_mass_ratio {d : ℕ} {b : ℝ} (hb : 0 < b) (u v : Fin d → ℝ) :
    laplaceRelease b u (rectangle u v) =
      ENNReal.ofReal (Real.exp (l1Dist u v / b)) * laplaceRelease b v (rectangle u v) := by
  simp only [laplaceRelease, if_neg hb.ne', withDensity_apply _ (measurable_rectangle u v)]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun (measurable_rectangle u v)
  intro z hz
  exact density_ratio_on_rectangle u v hb hz

theorem necessary {d : ℕ} {b ε : ℝ} (hb : 0 < b) (u v : Fin d → ℝ)
    (h : ∀ s, MeasurableSet s →
      laplaceRelease b u s ≤ ENNReal.ofReal (Real.exp ε) * laplaceRelease b v s) :
    l1Dist u v ≤ ε*b := by
  have hh := h (rectangle u v) (measurable_rectangle u v)
  rw [rectangle_mass_ratio hb u v] at hh
  have hm := rectangle_mass_pos_finite hb u v
  have hc := (ENNReal.mul_le_mul_iff_left hm.1.ne' hm.2.ne).mp hh
  have hre : Real.exp (l1Dist u v / b) ≤ Real.exp ε :=
    (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos ε).le).mp hc
  exact (div_le_iff₀ hb).mp (Real.exp_le_exp.mp hre)

theorem sufficient {d : ℕ} {b ε : ℝ} (hb : 0 < b) (u v : Fin d → ℝ)
    (h : l1Dist u v ≤ ε*b) :
    ∀ s, MeasurableSet s →
      laplaceRelease b u s ≤ ENNReal.ofReal (Real.exp ε) * laplaceRelease b v s := by
  intro s hs
  simp only [laplaceRelease, if_neg hb.ne', withDensity_apply _ hs]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  have ht : l1Dist z v ≤ l1Dist z u + l1Dist u v := by
    unfold l1Dist
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => abs_sub_le (z i) (u i) (v i)
  have hd : -l1Dist z u / b ≤ ε-l1Dist z v / b := by
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hb]
    linarith
  have he := Real.exp_le_exp.mpr hd
  rw [sub_eq_add_neg, ← neg_div, Real.exp_add] at he
  unfold laplaceDensity
  dsimp only
  rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (2*b)⁻¹^d * (Real.exp ε * Real.exp (-l1Dist z v/b)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

theorem sharp_privacy_iff {d : ℕ} {b ε : ℝ} (hb : 0 < b) (u v : Fin d → ℝ) :
    (∀ s, MeasurableSet s →
      laplaceRelease b u s ≤ ENNReal.ofReal (Real.exp ε) * laplaceRelease b v s) ↔
      l1Dist u v ≤ ε*b :=
  ⟨necessary hb u v, sufficient hb u v⟩

end LaplaceOptimality

#print axioms LaplaceOptimality.sharp_privacy_iff
#print axioms LaplaceOptimality.rectangle_mass_ratio
