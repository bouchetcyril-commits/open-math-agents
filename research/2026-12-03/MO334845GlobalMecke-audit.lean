import OMAStatements.S_mo_334845



/-!
Private geometric measurability for the orchard of MO 334845.
The definitions of the orchard, its tree indices and centers are imported unchanged.
The compact closed unit ball parameterizes contact points; the retained circle
equation forces unit norm when the radius is positive, while including radius zero.
No asymptotic or Mecke formula is assumed or proved in this file.
-/

namespace MO334845Measurable

open OMA.S_mo_334845 MeasureTheory Set
open scoped ENNReal NNReal

def InsertionVisible (ω : Orchard) (x : Plane) (r : ℝ) : Prop :=
  ∃ p : Plane, dist p x = r ∧
    (∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q x) ∧
    ∀ i, IsTree ω i → ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q (center ω i)

lemma continuous_center (i : TreeIndex) : Continuous (fun ω : Orchard => center ω i) := by
  unfold OMA.S_mo_334845.center
  fun_prop

lemma isClosed_isTree (i : TreeIndex) : IsClosed {ω : Orchard | IsTree ω i} := by
  exact (isClosed_discrete {n : ℕ | i.2.2 < n}).preimage
    ((continuous_apply (i.1, i.2.1)).fst)

lemma isClosed_not_isTree (i : TreeIndex) : IsClosed {ω : Orchard | ¬ IsTree ω i} := by
  exact (isClosed_discrete {n : ℕ | ¬ i.2.2 < n}).preimage
    ((continuous_apply (i.1, i.2.1)).fst)

lemma forall_segment_iff (p c : Plane) (r : ℝ) :
    (∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q c) ↔
      ∀ τ : unitInterval, r ≤ dist ((τ : ℝ) • p) c := by
  rw [segment_eq_image]
  simp only [smul_zero, zero_add, forall_mem_image]
  constructor
  · intro h τ
    exact h τ.property
  · intro h τ hτ
    exact h ⟨τ, hτ⟩

abbrev Parameters := Orchard × Plane × ℝ
abbrev Direction := ↥(Metric.closedBall (0 : Plane) 1)

noncomputable def contact (z : Parameters × Direction) : Plane :=
  z.1.2.1 + z.1.2.2 • (z.2 : Plane)

lemma continuous_contact : Continuous contact := by
  unfold contact
  fun_prop

lemma circle_contact {p x : Plane} {r : ℝ} (hp : dist p x = r) :
    ∃ u : Direction, x + r • (u : Plane) = p := by
  have hr : 0 ≤ r := hp ▸ dist_nonneg
  by_cases hzero : r = 0
  · have hpx : p = x := dist_eq_zero.mp (hp.trans hzero)
    refine ⟨⟨0, by simp⟩, ?_⟩
    simp [hzero, hpx]
  · have hn : ‖r⁻¹ • (p - x)‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hr, ← dist_eq_norm, hp]
      exact inv_mul_cancel₀ hzero
    refine ⟨⟨r⁻¹ • (p - x), ?_⟩, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right, hn] using (le_refl (1 : ℝ))
    · simp only [smul_smul, mul_inv_cancel₀ hzero, one_smul]
      abel

def ContactValid (z : Parameters × Direction) : Prop :=
  dist (contact z) z.1.2.1 = z.1.2.2 ∧
    (∀ τ : unitInterval, z.1.2.2 ≤ dist ((τ : ℝ) • contact z) z.1.2.1) ∧
    ∀ i : TreeIndex, ∀ τ : unitInterval,
      IsTree z.1.1 i → z.1.2.2 ≤ dist ((τ : ℝ) • contact z) (center z.1.1 i)

lemma isClosed_contactValid : IsClosed {z : Parameters × Direction | ContactValid z} := by
  have hc : Continuous (fun z : Parameters × Direction => z.1.2.1) := by fun_prop
  have hr : Continuous (fun z : Parameters × Direction => z.1.2.2) := by fun_prop
  have hω : Continuous (fun z : Parameters × Direction => z.1.1) := by fun_prop
  have hseg (τ : unitInterval) :
      Continuous (fun z : Parameters × Direction => (τ : ℝ) • contact z) :=
    continuous_contact.const_smul (τ : ℝ)
  have hcircle := isClosed_eq (continuous_contact.dist hc) hr
  have hself : IsClosed {z : Parameters × Direction |
      ∀ τ : unitInterval, z.1.2.2 ≤ dist ((τ : ℝ) • contact z) z.1.2.1} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun τ => isClosed_le hr
      ((hseg τ).dist hc)
  have hothers : IsClosed {z : Parameters × Direction |
      ∀ i : TreeIndex, ∀ τ : unitInterval,
        IsTree z.1.1 i → z.1.2.2 ≤ dist ((τ : ℝ) • contact z) (center z.1.1 i)} := by
    simp only [imp_iff_not_or, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun τ =>
      ((isClosed_not_isTree i).preimage hω).union
        (isClosed_le hr ((hseg τ).dist
          ((continuous_center i).comp hω)))
  exact hcircle.inter (hself.inter hothers)

lemma insertionVisible_iff_contact (z : Parameters) :
    InsertionVisible z.1 z.2.1 z.2.2 ↔ ∃ u : Direction, ContactValid (z, u) := by
  constructor
  · rintro ⟨p, hp, hs, ho⟩
    obtain ⟨u, hu⟩ := circle_contact hp
    refine ⟨u, ?_⟩
    change dist (z.2.1 + z.2.2 • (u : Plane)) z.2.1 = z.2.2 ∧ _
    simp only [contact, hu]
    exact ⟨hp, (forall_segment_iff _ _ _).mp hs,
      fun i τ hi => (forall_segment_iff _ _ _).mp (ho i hi) τ⟩
  · rintro ⟨u, hp, hs, ho⟩
    exact ⟨contact (z, u), hp, (forall_segment_iff _ _ _).mpr hs,
      fun i hi => (forall_segment_iff _ _ _).mpr (fun τ => ho i τ hi)⟩

/-- Joint closedness holds for all real radii, including the degenerate radius zero. -/
theorem isClosed_insertionVisible :
    IsClosed {z : Parameters | InsertionVisible z.1 z.2.1 z.2.2} := by
  let : CompactSpace Direction := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Plane) 1)
  have he : {z : Parameters | InsertionVisible z.1 z.2.1 z.2.2} =
      Prod.fst '' {z : Parameters × Direction | ContactValid z} := by
    ext z
    rw [mem_ofPred_eq, insertionVisible_iff_contact]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨(z, u), hu, rfl⟩
    · rintro ⟨⟨z', u⟩, hu, hz⟩
      exact ⟨u, hz ▸ hu⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ isClosed_contactValid

theorem measurableSet_insertionVisible :
    MeasurableSet {z : Parameters | InsertionVisible z.1 z.2.1 z.2.2} :=
  isClosed_insertionVisible.measurableSet

lemma visible_iff_insertion (ω : Orchard) (r : ℝ) (i : TreeIndex) :
    Visible ω r i ↔ IsTree ω i ∧ InsertionVisible ω (center ω i) r := by
  constructor
  · rintro ⟨hi, p, hp, ho⟩
    exact ⟨hi, p, hp, ho i hi, ho⟩
  · rintro ⟨hi, p, hp, _, ho⟩
    exact ⟨hi, p, hp, ho⟩

theorem isClosed_visible (i : TreeIndex) :
    IsClosed {z : Orchard × ℝ | Visible z.1 z.2 i} := by
  have hm : Continuous (fun z : Orchard × ℝ => (z.1, center z.1 i, z.2)) :=
    continuous_fst.prodMk (((continuous_center i).comp continuous_fst).prodMk continuous_snd)
  convert ((isClosed_isTree i).preimage continuous_fst).inter
      (isClosed_insertionVisible.preimage hm) using 1
  ext z
  exact visible_iff_insertion z.1 z.2 i

theorem measurable_visibleCount :
    Measurable (fun z : Orchard × ℝ => visibleCount z.1 z.2) := by
  apply measurable_encard.comp
  exact measurable_set_iff.mpr fun i =>
    measurableSet_setOfPred.mp (isClosed_visible i).measurableSet

theorem measurable_insertion_indicator :
    Measurable ({z : Parameters | InsertionVisible z.1 z.2.1 z.2.2}.indicator
      (fun _ => (1 : ℝ))) :=
  measurable_const.indicator measurableSet_insertionVisible

noncomputable def insertionProbability (μ : Measure Orchard) (x : Plane) (r : ℝ) : ℝ :=
  μ.real {ω | InsertionVisible ω x r}

theorem measurable_insertionProbability (μ : Measure Orchard) [SFinite μ] :
    Measurable (fun z : Plane × ℝ => insertionProbability μ z.1 z.2) := by
  exact (measurable_measure_prodMk_right (μ := μ)
    measurableSet_insertionVisible).ennreal_toReal

noncomputable def angularAverage (μ : Measure Orchard) (d : ℝ) (r t : ℝ) : ℝ :=
  (2 / Real.pi) * t * ∫ θ in Ioo 0 (Real.pi / 2),
    insertionProbability μ !₂[(t / (d * r)) * Real.cos θ,
      (t / (d * r)) * Real.sin θ] r

theorem measurable_angularAverage (μ : Measure Orchard) [SFinite μ] (d : ℝ) :
    Measurable (fun z : ℝ × ℝ => angularAverage μ d z.1 z.2) := by
  have hm : Measurable (fun z : (ℝ × ℝ) × ℝ =>
      ((!₂[(z.1.2 / (d * z.1.1)) * Real.cos z.2,
        (z.1.2 / (d * z.1.1)) * Real.sin z.2] : Plane), z.1.1)) := by
    fun_prop
  have hi := ((measurable_insertionProbability μ).comp hm).stronglyMeasurable
  have havg : Measurable (fun z : ℝ × ℝ => ∫ θ in Ioo 0 (Real.pi / 2),
      insertionProbability μ !₂[(z.2 / (d * z.1)) * Real.cos θ,
        (z.2 / (d * z.1)) * Real.sin θ] z.1) :=
    (hi.integral_prod_right' (ν := volume.restrict (Ioo 0 (Real.pi / 2)))).measurable
  exact (measurable_const.mul measurable_snd).mul havg

instance orchardLaw_probability (d : ℝ≥0) : IsProbabilityMeasure (orchardLaw d) := by
  unfold orchardLaw cellLaw
  infer_instance

/-- The exact angular integrand appearing in H1/H2 is jointly measurable;
no eventual restriction to positive radius or positive scaled distance is needed. -/
theorem measurable_orchard_angularAverage (d : ℝ≥0) :
    Measurable (fun z : ℝ × ℝ => angularAverage (orchardLaw d) d z.1 z.2) :=
  measurable_angularAverage (orchardLaw d) d

theorem aestronglyMeasurable_orchard_angularAverage (d : ℝ≥0) (r : ℝ) :
    AEStronglyMeasurable (angularAverage (orchardLaw d) d r)
      (volume.restrict (Ioi 0)) :=
  ((measurable_orchard_angularAverage d).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable

end MO334845Measurable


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

namespace MO334845GlobalMecke

open OMA.S_mo_334845 MO334845Measurable MeasureTheory Set
open scoped ENNReal NNReal BigOperators

noncomputable section

abbrev Square := unitInterval × unitInterval
abbrev CellIndex := ℕ × ℕ

def index (c : CellIndex) (j : ℕ) : TreeIndex := (c.1, c.2, j)
def cellIndex (t : TreeIndex) : CellIndex := (t.1, t.2.1)

def location (c : CellIndex) (y : Square) : Plane :=
  !₂[(c.1 : ℝ) + (y.1 : ℝ), (c.2 : ℝ) + (y.2 : ℝ)]

def finiteCell {n : ℕ} (v : Fin n → Square) : Cell :=
  (n, fun j => if h : j < n then v ⟨j,h⟩ else 0)

def replace {n : ℕ} (ω : Orchard) (c : CellIndex) (v : Fin n → Square) : Orchard :=
  Function.update ω c (finiteCell v)

def Clear (ω : Orchard) (p : Plane) (r : ℝ) : Prop :=
  ∀ t, IsTree ω t → ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q (center ω t)

lemma isTree_update_same (ω : Orchard) (c : CellIndex) (z : Cell) (j : ℕ) :
    IsTree (Function.update ω c z) (index c j) ↔ j < z.1 := by
  simp [IsTree, index]

lemma center_update_same (ω : Orchard) (c : CellIndex) (z : Cell) (j : ℕ) :
    center (Function.update ω c z) (index c j) = location c (z.2 j) := by
  simp [OMA.S_mo_334845.center, index, location]

lemma isTree_update_other (ω : Orchard) (c : CellIndex) (z : Cell) (t : TreeIndex)
    (ht : cellIndex t ≠ c) :
    IsTree (Function.update ω c z) t ↔ IsTree ω t := by
  change (t.1,t.2.1) ≠ c at ht
  simp [IsTree, ht]

lemma center_update_other (ω : Orchard) (c : CellIndex) (z : Cell) (t : TreeIndex)
    (ht : cellIndex t ≠ c) :
    center (Function.update ω c z) t = center ω t := by
  change (t.1,t.2.1) ≠ c at ht
  simp [OMA.S_mo_334845.center, ht]

lemma clear_update (ω : Orchard) (c : CellIndex) (z : Cell) (p : Plane) (r : ℝ) :
    Clear (Function.update ω c z) p r ↔
      (∀ j : Fin z.1, ∀ q ∈ segment ℝ (0 : Plane) p,
        r ≤ dist q (location c (z.2 j))) ∧
      (∀ t, cellIndex t ≠ c → IsTree ω t →
        ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q (center ω t)) := by
  constructor
  · intro h
    constructor
    · intro j q hq
      have hh := h (index c j) ((isTree_update_same ω c z j).mpr j.isLt) q hq
      simpa only [center_update_same] using hh
    · intro t htc ht q hq
      have hh := h t ((isTree_update_other ω c z t htc).mpr ht) q hq
      simpa only [center_update_other ω c z t htc] using hh
  · rintro ⟨hl, ho⟩ t ht q hq
    by_cases htc : cellIndex t = c
    · have he : t = index c t.2.2 := by
        rcases t with ⟨a,b,k⟩
        cases c with | mk c1 c2 =>
          simp only [cellIndex, Prod.mk.injEq] at htc
          simp [index, htc.1, htc.2]
      rw [he] at ht ⊢
      rw [isTree_update_same] at ht
      rw [center_update_same]
      exact hl ⟨t.2.2,ht⟩ q hq
    · rw [center_update_other ω c z t htc]
      exact ho t htc ((isTree_update_other ω c z t htc).mp ht) q hq

lemma clear_replace {n : ℕ} (ω : Orchard) (c : CellIndex) (v : Fin n → Square)
    (p : Plane) (r : ℝ) :
    Clear (replace ω c v) p r ↔
      (∀ j : Fin n, ∀ q ∈ segment ℝ (0 : Plane) p,
        r ≤ dist q (location c (v j))) ∧
      (∀ t, cellIndex t ≠ c → IsTree ω t →
        ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q (center ω t)) := by
  simpa [replace, finiteCell] using clear_update ω c (finiteCell v) p r

/-- Deleting a marked tree preserves exactly the other obstacle disks.  The marked
tree's own disk is retained by the self-disk clause of InsertionVisible. -/
theorem visible_delete_iff {n : ℕ} (ω : Orchard) (c : CellIndex)
    (v : Fin (n+1) → Square) (i : Fin (n+1)) (r : ℝ) :
    Visible (replace ω c v) r (index c i) ↔
      InsertionVisible (replace ω c (fun j => v (i.succAbove j))) (location c (v i)) r := by
  have hit : IsTree (replace ω c v) (index c i) := by
    exact (isTree_update_same ω c (finiteCell v) i).mpr i.isLt
  have hc : center (replace ω c v) (index c i) = location c (v i) := by
    unfold replace
    rw [center_update_same]
    simp only [finiteCell, dif_pos i.isLt]
  constructor
  · rintro ⟨_, p, hp, hall⟩
    rw [hc] at hp
    obtain ⟨hl,ho⟩ := (clear_replace ω c v p r).mp hall
    refine ⟨p,hp,hl i,?_⟩
    exact (clear_replace ω c (fun j => v (i.succAbove j)) p r).mpr
      ⟨fun j => hl (i.succAbove j),ho⟩
  · rintro ⟨p,hp,hself,hrest⟩
    refine ⟨hit,p,?_,?_⟩
    · simpa only [hc] using hp
    · obtain ⟨hl,ho⟩ := (clear_replace ω c (fun j => v (i.succAbove j)) p r).mp hrest
      apply (clear_replace ω c v p r).mpr
      refine ⟨?_,ho⟩
      exact (i.forall_iff_succAbove).mpr ⟨hself,hl⟩

/-- The unused coordinates of a cell do not affect insertion visibility. -/
theorem insertion_truncate (ω : Orchard) (c : CellIndex) (z : Cell) (x : Plane) (r : ℝ) :
    InsertionVisible (replace ω c (fun j : Fin z.1 => z.2 j)) x r ↔
      InsertionVisible (Function.update ω c z) x r := by
  simp only [InsertionVisible]
  apply exists_congr
  intro p
  rw [show (∀ i, IsTree (replace ω c (fun j : Fin z.1 => z.2 j)) i →
        ∀ q ∈ segment ℝ (0 : Plane) p,
          r ≤ dist q (center (replace ω c (fun j : Fin z.1 => z.2 j)) i)) ↔
      Clear (Function.update ω c z) p r from
      (clear_replace ω c (fun j : Fin z.1 => z.2 j) p r).trans
        (clear_update ω c z p r).symm]
  rfl

section Resample

variable {I Y : Type*} [DecidableEq I] [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ]

/-- Replacing one coordinate by a fresh independent sample preserves the product law. -/
theorem resample_measurePreserving (c : I) :
    MeasurePreserving (fun z : Y × (I → Y) => Function.update z.2 c z.1)
      (μ.prod (Measure.infinitePi (fun _ : I => μ)))
      (Measure.infinitePi (fun _ : I => μ)) := by
  have hm : Measurable (fun z : Y × (I → Y) => Function.update z.2 c z.1) := by fun_prop
  refine ⟨hm, Measure.eq_infinitePi _ ?_⟩
  intro s t ht
  rw [Measure.map_apply hm (MeasurableSet.pi s.finite_toSet.countable (fun i _ => ht i))]
  by_cases hc : c ∈ s
  · have he : (fun z : Y × (I → Y) => Function.update z.2 c z.1) ⁻¹' Set.pi s t =
        (t c) ×ˢ Set.pi (s.erase c) t := by
      ext ⟨y,ω⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod]
      constructor
      · intro h
        refine ⟨by simpa using h c hc,?_⟩
        intro i hi
        exact (Function.update_of_ne (Finset.mem_erase.mp hi).1 y ω) ▸ h i (Finset.mem_erase.mp hi).2
      · rintro ⟨hy,hω⟩ i hi
        by_cases hic : i = c
        · subst i; simpa using hy
        · simpa [Function.update_of_ne hic] using hω i (Finset.mem_erase.mpr ⟨hic,hi⟩)
    rw [he, Measure.prod_prod, Measure.infinitePi_pi (fun _ : I => μ) (fun i _ => ht i)]
    exact Finset.mul_prod_erase s (fun i => μ (t i)) hc
  · have he : (fun z : Y × (I → Y) => Function.update z.2 c z.1) ⁻¹' Set.pi s t =
        Set.univ ×ˢ Set.pi s t := by
      ext ⟨y,ω⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ, true_and]
      apply forall_congr'
      intro i
      apply imp_congr_right
      intro hi
      have hic : i ≠ c := by rintro rfl; exact hc hi
      simp [Function.update_of_ne hic]
    rw [he, Measure.prod_prod, measure_univ, one_mul,
      Measure.infinitePi_pi (fun _ : I => μ) (fun i _ => ht i)]

theorem lintegral_resample (c : I) (f : (I → Y) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, f ω ∂Measure.infinitePi (fun _ : I => μ)) =
      ∫⁻ ω, ∫⁻ y, f (Function.update ω c y) ∂μ
        ∂Measure.infinitePi (fun _ : I => μ) := by
  have hm : Measurable (fun z : Y × (I → Y) => f (Function.update z.2 c z.1)) :=
    hf.comp (resample_measurePreserving μ c).measurable
  calc
    _ = ∫⁻ z : Y × (I → Y), f (Function.update z.2 c z.1)
        ∂μ.prod (Measure.infinitePi (fun _ : I => μ)) :=
      ((resample_measurePreserving μ c).lintegral_comp hf).symm
    _ = ∫⁻ y, ∫⁻ ω, f (Function.update ω c y)
        ∂Measure.infinitePi (fun _ : I => μ) ∂μ := lintegral_prod _ hm.aemeasurable
    _ = _ := lintegral_lintegral_swap hm.aemeasurable

end Resample

def visibleScore (ω : Orchard) (r : ℝ) (t : TreeIndex) : ℝ≥0∞ := by
  classical
  exact if Visible ω r t then 1 else 0

def cellScore (ω : Orchard) (c : CellIndex) (r : ℝ) : ℝ≥0∞ :=
  ∑' j, visibleScore ω r (index c j)

def insertedScore (ω : Orchard) (x : Plane) (r : ℝ) : ℝ≥0∞ := by
  classical
  exact if InsertionVisible ω x r then 1 else 0

def kernel (ω : Orchard) (c : CellIndex) (r : ℝ) (n : ℕ)
    (y : Square) (v : Fin n → Square) : ℝ≥0∞ :=
  insertedScore (replace ω c v) (location c y) r

lemma measurable_visibleScore (r : ℝ) (t : TreeIndex) :
    Measurable (fun ω => visibleScore ω r t) := by
  apply Measurable.ite _ measurable_const measurable_const
  exact (isClosed_visible t).measurableSet.preimage
    (measurable_id.prodMk measurable_const)

lemma measurable_cellScore (c : CellIndex) (r : ℝ) :
    Measurable (fun ω => cellScore ω c r) :=
  Measurable.tsum (fun j => measurable_visibleScore r (index c j))

@[fun_prop] lemma measurable_insertedScore :
    Measurable (fun z : Orchard × Plane × ℝ => insertedScore z.1 z.2.1 z.2.2) :=
  Measurable.ite measurableSet_insertionVisible measurable_const measurable_const

@[fun_prop] lemma measurable_location (c : CellIndex) : Measurable (location c) := by
  unfold location
  fun_prop

@[fun_prop] lemma measurable_finiteCell (n : ℕ) :
    Measurable (fun v : Fin n → Square => finiteCell v) := by
  apply measurable_const.prodMk
  apply measurable_pi_lambda
  intro j
  by_cases hj : j < n
  · simpa only [finiteCell, dif_pos hj] using
      (measurable_pi_apply (⟨j,hj⟩ : Fin n) : Measurable (fun v : Fin n → Square => v ⟨j,hj⟩))
  · simpa only [finiteCell, dif_neg hj] using
      (measurable_const : Measurable (fun _ : Fin n → Square => (0 : Square)))

@[fun_prop] lemma measurable_replace (ω : Orchard) (c : CellIndex) (n : ℕ) :
    Measurable (fun v : Fin n → Square => replace ω c v) := by
  unfold replace
  fun_prop

lemma measurable_kernel (ω : Orchard) (c : CellIndex) (r : ℝ) (n : ℕ) :
    Measurable (Function.uncurry (kernel ω c r n)) := by
  change Measurable ((fun z : Orchard × Plane × ℝ => insertedScore z.1 z.2.1 z.2.2) ∘
    (fun z : Square × (Fin n → Square) => (replace ω c z.2, location c z.1, r)))
  exact measurable_insertedScore.comp
    (show Measurable (fun z : Square × (Fin n → Square) =>
      (replace ω c z.2,location c z.1,r)) from by fun_prop)

lemma cellScore_update (ω : Orchard) (c : CellIndex) (z : Cell) (r : ℝ) :
    cellScore (Function.update ω c z) c r =
      ∑ i : Fin z.1, visibleScore (Function.update ω c z) r (index c i) := by
  unfold cellScore
  rw [tsum_eq_sum (s := Finset.range z.1)]
  · exact (Fin.sum_univ_eq_sum_range _ _).symm
  · intro j hj
    have hn : ¬ Visible (Function.update ω c z) r (index c j) := by
      intro hv
      exact hj (Finset.mem_range.mpr ((isTree_update_same ω c z j).mp hv.1))
    simp [visibleScore,hn]

lemma visible_update_truncate (ω : Orchard) (c : CellIndex) (z : Cell)
    (i : Fin z.1) (r : ℝ) :
    Visible (Function.update ω c z) r (index c i) ↔
      Visible (replace ω c (fun j : Fin z.1 => z.2 j)) r (index c i) := by
  rw [visible_iff_insertion, visible_iff_insertion]
  have hit : IsTree (Function.update ω c z) (index c i) :=
    (isTree_update_same ω c z i).mpr i.isLt
  have hit' : IsTree (replace ω c (fun j : Fin z.1 => z.2 j)) (index c i) :=
    (isTree_update_same ω c (finiteCell (fun j : Fin z.1 => z.2 j)) i).mpr i.isLt
  have hc : center (replace ω c (fun j : Fin z.1 => z.2 j)) (index c i) =
      location c (z.2 i) := by
    unfold replace
    rw [center_update_same]
    simp only [finiteCell, dif_pos i.isLt]
  simp only [hit,hit',true_and,center_update_same,hc,insertion_truncate]

lemma cellScore_contribution (ω : Orchard) (c : CellIndex) (z : Cell) (r : ℝ) :
    cellScore (Function.update ω c z) c r =
      MO334845Mecke.contribution (kernel ω c r) z.1 (fun i : Fin z.1 => z.2 i) := by
  rw [cellScore_update]
  rcases z with ⟨n,s⟩
  cases n with
  | zero => simp [MO334845Mecke.contribution]
  | succ n =>
      apply Finset.sum_congr rfl
      intro i _
      simp only [visibleScore,kernel,insertedScore]
      rw [visible_update_truncate ω c (n+1,s) i r,
        visible_delete_iff ω c (fun j : Fin (n+1) => s j) i r]

/-- Mecke after fixing every exterior cell, using the exact visibility predicate. -/
theorem fixed_exterior_mecke (ω : Orchard) (c : CellIndex) (d : ℝ≥0) (r : ℝ) :
    (∫⁻ z, cellScore (Function.update ω c z) c r ∂cellLaw d) =
      (d : ℝ≥0∞) * ∫⁻ z, ∫⁻ y,
        insertedScore (Function.update ω c z) (location c y) r ∂volume ∂cellLaw d := by
  simp_rw [cellScore_contribution]
  rw [MO334845Mecke.uniform_cell_insertion d (kernel ω c r) (measurable_kernel ω c r)]
  congr 1
  apply lintegral_congr
  intro z
  apply lintegral_congr
  intro y
  simp only [kernel,insertedScore]
  rw [insertion_truncate ω c z (location c y) r]

lemma visibleCount_eq_cellScore (ω : Orchard) (r : ℝ) :
    (visibleCount ω r : ℝ≥0∞) = ∑' c : CellIndex, cellScore ω c r := by
  classical
  unfold visibleCount
  rw [← ENNReal.tsum_set_one, tsum_subtype _ (fun _ : TreeIndex => (1 : ℝ≥0∞))]
  change (∑' t : TreeIndex, if Visible ω r t then (1 : ℝ≥0∞) else 0) = _
  simp only [cellScore, visibleScore, index, ENNReal.tsum_prod']
  rfl

lemma measurable_insert_cell (c : CellIndex) (r : ℝ) :
    Measurable (fun z : Orchard × Square => insertedScore z.1 (location c z.2) r) := by
  change Measurable ((fun z : Orchard × Plane × ℝ => insertedScore z.1 z.2.1 z.2.2) ∘
    (fun z : Orchard × Square => (z.1,location c z.2,r)))
  exact measurable_insertedScore.comp
    (show Measurable (fun z : Orchard × Square => (z.1,location c z.2,r)) from by fun_prop)

lemma expected_cell (c : CellIndex) (d : ℝ≥0) (r : ℝ) :
    (∫⁻ ω, cellScore ω c r ∂orchardLaw d) =
      (d : ℝ≥0∞) * ∫⁻ ω, ∫⁻ y, insertedScore ω (location c y) r ∂volume ∂orchardLaw d := by
  let : IsProbabilityMeasure (cellLaw d) := by unfold cellLaw; infer_instance
  have hr₁ := lintegral_resample (cellLaw d) c (fun ω => cellScore ω c r)
    (measurable_cellScore c r)
  have hm : Measurable (fun ω => ∫⁻ y, insertedScore ω (location c y) r ∂volume) :=
    (measurable_insert_cell c r).lintegral_prod_right'
  have hr₂ := lintegral_resample (cellLaw d) c
    (fun ω => ∫⁻ y, insertedScore ω (location c y) r ∂volume) hm
  change (∫⁻ ω, cellScore ω c r ∂Measure.infinitePi (fun _ : CellIndex => cellLaw d)) = _
  rw [hr₁]
  simp_rw [fixed_exterior_mecke]
  rw [lintegral_const_mul' (d : ℝ≥0∞) _ ENNReal.coe_ne_top]
  exact congrArg (fun z : ℝ≥0∞ => (d : ℝ≥0∞) * z) hr₂.symm

lemma measurableSet_fixed_insertion (x : Plane) (r : ℝ) :
    MeasurableSet {ω : Orchard | InsertionVisible ω x r} := by
  change MeasurableSet ((fun ω : Orchard => (ω,x,r)) ⁻¹'
    {z : Parameters | InsertionVisible z.1 z.2.1 z.2.2})
  exact measurableSet_insertionVisible.preimage
    (show Measurable (fun ω : Orchard => (ω,x,r)) from by fun_prop)

/-- Global Mecke for the exact orchard, before the geometric change to polar coordinates.
The formula holds for every real radius and every nonnegative intensity, and permits
infinite expectations. -/
theorem global_mecke (d : ℝ≥0) (r : ℝ) :
    (∫⁻ ω, (visibleCount ω r : ℝ≥0∞) ∂orchardLaw d) =
      (d : ℝ≥0∞) * ∑' c : CellIndex, ∫⁻ y : Square,
        (orchardLaw d) {ω | InsertionVisible ω (location c y) r} ∂volume := by
  simp_rw [visibleCount_eq_cellScore]
  rw [lintegral_tsum (fun c => (measurable_cellScore c r).aemeasurable)]
  simp_rw [expected_cell]
  rw [ENNReal.tsum_mul_left]
  congr 1
  apply tsum_congr
  intro c
  rw [lintegral_lintegral_swap (measurable_insert_cell c r).aemeasurable]
  apply lintegral_congr
  intro y
  change (∫⁻ ω, {ω | InsertionVisible ω (location c y) r}.indicator
    (fun _ => (1 : ℝ≥0∞)) ω ∂orchardLaw d) = _
  apply lintegral_indicator_one
  exact measurableSet_fixed_insertion (location c y) r

end
end MO334845GlobalMecke


#print axioms MO334845GlobalMecke.visible_delete_iff
#print axioms MO334845GlobalMecke.insertion_truncate
#print axioms MO334845GlobalMecke.lintegral_resample
#print axioms MO334845GlobalMecke.fixed_exterior_mecke
#print axioms MO334845GlobalMecke.global_mecke

