import OMAStatements.S_mo_334845

/-! Private finite-cell Mecke identity.  The positions are independent with a common
measure; no symmetry of the function of the ordered remaining positions is assumed.
The count reindexing is the elementary identity (n+1) P(N=n+1)=d P(N=n).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace MO334845Mecke

noncomputable section

lemma poisson_succ_mass (d : ℝ≥0) (n : ℕ) :
    (n + 1 : ℝ≥0∞) * poissonMeasure d {n+1} =
      (d : ℝ≥0∞) * poissonMeasure d {n} := by
  have hr : ((n+1 : ℕ) : ℝ) * (Real.exp (-(d:ℝ)) * (d:ℝ)^(n+1) /
      ((n+1).factorial : ℝ)) =
      (d:ℝ) * (Real.exp (-(d:ℝ)) * (d:ℝ)^n / (n.factorial:ℝ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn1 : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have he := congrArg ENNReal.ofReal hr
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg (n+1)),
    ENNReal.ofReal_mul d.coe_nonneg] at he
  simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal] at he
  simpa only [poissonMeasure_singleton, Nat.cast_add, Nat.cast_one] using he

/-- Poisson count reindexing, valid also for infinite nonnegative expectations. -/
theorem poisson_size_bias (d : ℝ≥0) (g : ℕ → ℝ≥0∞) :
    (∫⁻ n, (n : ℝ≥0∞) * g n ∂poissonMeasure d) =
      (d : ℝ≥0∞) * ∫⁻ n, g (n+1) ∂poissonMeasure d := by
  simp only [lintegral_countable']
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  calc
    ((n+1 : ℕ) : ℝ≥0∞) * g (n+1) * poissonMeasure d {n+1}
        = (((n+1 : ℕ) : ℝ≥0∞) * poissonMeasure d {n+1}) * g (n+1) := by ac_rfl
    _ = ((d : ℝ≥0∞) * poissonMeasure d {n}) * g (n+1) := by
      rw [show ((n+1 : ℕ) : ℝ≥0∞) = (n+1 : ℝ≥0∞) by push_cast; rfl,
        poisson_succ_mass]
    _ = (d : ℝ≥0∞) * (g (n+1) * poissonMeasure d {n}) := by ac_rfl

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- Integrating one selected coordinate and its ordered complement. -/
lemma delete_one_integral {n : ℕ} (i : Fin (n+1))
    (F : X → (Fin n → X) → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ x, F (x i) (fun j => x (i.succAbove j)) ∂Measure.pi (fun _ : Fin (n+1) => μ)) =
      ∫⁻ y, ∫⁻ x, F y x ∂Measure.pi (fun _ : Fin n => μ) ∂μ := by
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i
  calc
    _ = ∫⁻ p, F p.1 p.2 ∂μ.prod (Measure.pi (fun _ : Fin n => μ)) := by
      exact hp.lintegral_comp hF
    _ = _ := lintegral_prod _ hF.aemeasurable

/-- The sum over all selected coordinates contributes exactly n+1 identical integrals. -/
lemma finite_mecke {n : ℕ} (F : X → (Fin n → X) → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ x, ∑ i : Fin (n+1), F (x i) (fun j => x (i.succAbove j))
      ∂Measure.pi (fun _ : Fin (n+1) => μ)) =
      (n+1 : ℝ≥0∞) * ∫⁻ y, ∫⁻ x, F y x ∂Measure.pi (fun _ : Fin n => μ) ∂μ := by
  rw [lintegral_finsetSum]
  · simp_rw [delete_one_integral μ _ F hF]
    simp
  · intro i _
    exact hF.comp (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i).measurable

/-- Contribution of one cell whose used positions are the first n coordinates. -/
def contribution (F : (n : ℕ) → X → (Fin n → X) → ℝ≥0∞) :
    (n : ℕ) → (Fin n → X) → ℝ≥0∞
  | 0, _ => 0
  | n+1, x => ∑ i : Fin (n+1), F n (x i) (fun j => x (i.succAbove j))

/-- Mecke's identity for a Poisson number of independent positions in one cell.
The right side inserts one independently distributed marked point. -/
theorem poisson_cell_mecke (d : ℝ≥0)
    (F : (n : ℕ) → X → (Fin n → X) → ℝ≥0∞)
    (hF : ∀ n, Measurable (Function.uncurry (F n))) :
    (∫⁻ n, ∫⁻ x, contribution F n x ∂Measure.pi (fun _ : Fin n => μ)
      ∂poissonMeasure d) =
      (d : ℝ≥0∞) * ∫⁻ n, ∫⁻ y, ∫⁻ x, F n y x
        ∂Measure.pi (fun _ : Fin n => μ) ∂μ ∂poissonMeasure d := by
  let g : ℕ → ℝ≥0∞ := fun n => match n with
    | 0 => 0
    | m+1 => ∫⁻ y, ∫⁻ x, F m y x ∂Measure.pi (fun _ : Fin m => μ) ∂μ
  calc
    _ = ∫⁻ n, (n : ℝ≥0∞) * g n ∂poissonMeasure d := by
      apply lintegral_congr
      intro n
      cases n with
      | zero => simp [contribution, g]
      | succ n => simpa [contribution, g] using finite_mecke μ (F n) (hF n)
    _ = _ := poisson_size_bias d g

lemma measurable_contribution
    (F : (n : ℕ) → X → (Fin n → X) → ℝ≥0∞)
    (hF : ∀ n, Measurable (Function.uncurry (F n))) (n : ℕ) :
    Measurable (contribution F n) := by
  cases n with
  | zero => exact measurable_const
  | succ n =>
      apply Finset.measurable_sum
      intro i _
      exact (hF n).comp
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) i).measurable

variable [IsProbabilityMeasure μ]

omit [SigmaFinite μ] in
lemma prefix_measurePreserving (n : ℕ) :
    MeasurePreserving (fun x : ℕ → X => fun i : Fin n => x i)
      (Measure.infinitePi (fun _ : ℕ => μ)) (Measure.pi (fun _ : Fin n => μ)) := by
  refine ⟨by fun_prop, ?_⟩
  rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
    Measure.infinitePi_eq_pi]

/-- The same identity for the actual cell representation: a Poisson count and an
independent infinite sequence, of which only the first count positions are used. -/
theorem sequence_cell_mecke (d : ℝ≥0)
    (F : (n : ℕ) → X → (Fin n → X) → ℝ≥0∞)
    (hF : ∀ n, Measurable (Function.uncurry (F n))) :
    (∫⁻ cell : ℕ × (ℕ → X),
        contribution F cell.1 (fun i : Fin cell.1 => cell.2 i)
      ∂(poissonMeasure d).prod (Measure.infinitePi (fun _ : ℕ => μ))) =
      (d : ℝ≥0∞) * ∫⁻ n, ∫⁻ y, ∫⁻ x, F n y x
        ∂Measure.pi (fun _ : Fin n => μ) ∂μ ∂poissonMeasure d := by
  have hm : Measurable (fun cell : ℕ × (ℕ → X) =>
      contribution F cell.1 (fun i : Fin cell.1 => cell.2 i)) := by
    apply measurable_from_prod_countable_right
    intro n
    exact (measurable_contribution F hF n).comp (prefix_measurePreserving μ n).measurable
  rw [lintegral_prod _ hm.aemeasurable]
  calc
    _ = ∫⁻ n, ∫⁻ x, contribution F n x ∂Measure.pi (fun _ : Fin n => μ)
        ∂poissonMeasure d := by
      apply lintegral_congr
      intro n
      exact (prefix_measurePreserving μ n).lintegral_comp (measurable_contribution F hF n)
    _ = _ := poisson_cell_mecke μ d F hF

/-- Insertion form on exactly the count-times-infinite-sequence cell law.
It applies in particular to uniform positions on the unit square. -/
theorem sequence_cell_insertion (d : ℝ≥0)
    (F : (n : ℕ) → X → (Fin n → X) → ℝ≥0∞)
    (hF : ∀ n, Measurable (Function.uncurry (F n))) :
    (∫⁻ cell : ℕ × (ℕ → X),
        contribution F cell.1 (fun i : Fin cell.1 => cell.2 i)
      ∂(poissonMeasure d).prod (Measure.infinitePi (fun _ : ℕ => μ))) =
      (d : ℝ≥0∞) * ∫⁻ cell : ℕ × (ℕ → X), ∫⁻ y,
        F cell.1 y (fun i : Fin cell.1 => cell.2 i) ∂μ
        ∂(poissonMeasure d).prod (Measure.infinitePi (fun _ : ℕ => μ)) := by
  rw [sequence_cell_mecke μ d F hF]
  congr 1
  have hm : Measurable (fun cell : ℕ × (ℕ → X) =>
      ∫⁻ y, F cell.1 y (fun i : Fin cell.1 => cell.2 i) ∂μ) := by
    apply measurable_from_prod_countable_right
    intro n
    exact ((hF n).lintegral_prod_left' (μ := μ)).comp (prefix_measurePreserving μ n).measurable
  rw [lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro n
  calc
    _ = ∫⁻ x, ∫⁻ y, F n y x ∂μ ∂Measure.pi (fun _ : Fin n => μ) :=
      lintegral_lintegral_swap (hF n).aemeasurable
    _ = _ := ((prefix_measurePreserving μ n).lintegral_comp
      ((hF n).lintegral_prod_left' (μ := μ))).symm

end

end MO334845Mecke

namespace MO334845Mecke

open OMA.S_mo_334845

/-- The insertion identity specialized to the exact uniform-square cell law of the statement. -/
theorem uniform_cell_insertion (d : ℝ≥0)
    (F : (n : ℕ) → (unitInterval × unitInterval) →
      (Fin n → unitInterval × unitInterval) → ℝ≥0∞)
    (hF : ∀ n, Measurable (Function.uncurry (F n))) :
    (∫⁻ cell : Cell,
      contribution F cell.1 (fun i : Fin cell.1 => cell.2 i) ∂cellLaw d) =
      (d : ℝ≥0∞) * ∫⁻ cell : Cell, ∫⁻ y,
        F cell.1 y (fun i : Fin cell.1 => cell.2 i) ∂volume ∂cellLaw d := by
  exact sequence_cell_insertion volume d F hF

end MO334845Mecke

#print axioms MO334845Mecke.poisson_size_bias
#print axioms MO334845Mecke.finite_mecke
#print axioms MO334845Mecke.poisson_cell_mecke
#print axioms MO334845Mecke.sequence_cell_mecke
#print axioms MO334845Mecke.sequence_cell_insertion
#print axioms MO334845Mecke.uniform_cell_insertion
