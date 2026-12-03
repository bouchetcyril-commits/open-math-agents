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

#print axioms MO334845Measurable.isClosed_insertionVisible
#print axioms MO334845Measurable.measurable_visibleCount
#print axioms MO334845Measurable.measurable_orchard_angularAverage
