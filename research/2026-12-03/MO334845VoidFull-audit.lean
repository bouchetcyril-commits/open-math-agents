import OMAStatements.S_mo_334845

/-! Private void probabilities for the actual Poisson-count / iid-sequence model.
No Mecke identity is used. -/
namespace MO334845Void

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def CellAvoids (A : Set X) (c : ℕ × (ℕ → X)) : Prop :=
  ∀ k : ℕ, k < c.1 → c.2 k ∉ A

noncomputable def markedCellLaw (d : ℝ≥0) : Measure (ℕ × (ℕ → X)) :=
  (poissonMeasure d).prod (Measure.infinitePi (fun _ : ℕ => μ))

instance markedCellLaw_probability (d : ℝ≥0) : IsProbabilityMeasure (markedCellLaw μ d) := by
  unfold markedCellLaw
  infer_instance

lemma measurableSet_cellAvoids {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet {c : ℕ × (ℕ → X) | CellAvoids A c} := by
  simp only [CellAvoids, imp_iff_not_or, not_lt, ofPred_forall]
  exact MeasurableSet.iInter fun k =>
    (measurableSet_le measurable_fst measurable_const).union
      (hA.compl.preimage ((measurable_pi_apply k).comp measurable_snd))

lemma prefix_avoid_probability {A : Set X} (hA : MeasurableSet A) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)) {x : ℕ → X | ∀ k, k < n → x k ∉ A} =
      μ Aᶜ ^ n := by
  have he : {x : ℕ → X | ∀ k, k < n → x k ∉ A} =
      Set.pi (Finset.range n) (fun _ => Aᶜ) := by
    ext x
    simp [Set.pi]
  rw [he, Measure.infinitePi_pi (fun _ : ℕ => μ) (fun _ _ => hA.compl)]
  simp

lemma poisson_power_integral (d : ℝ≥0) (q : ℝ) (hq : 0 ≤ q) :
    (∫⁻ n : ℕ, ENNReal.ofReal q ^ n ∂poissonMeasure d) =
      ENNReal.ofReal (Real.exp ((d : ℝ) * (q - 1))) := by
  have hs : HasSum (fun n : ℕ => Real.exp (-(d : ℝ)) *
      ((d : ℝ) * q) ^ n / (n.factorial : ℝ))
      (Real.exp ((d : ℝ) * (q - 1))) := by
    have hb := (NormedSpace.expSeries_div_hasSum_exp ((d : ℝ) * q)).mul_left
      (Real.exp (-(d : ℝ)))
    have he : Real.exp (-(d : ℝ)) * NormedSpace.exp ((d : ℝ) * q) =
        Real.exp ((d : ℝ) * (q - 1)) := by
      rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
      congr 1
      ring
    rw [he] at hb
    simpa only [mul_div_assoc] using hb
  rw [lintegral_countable', ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
  apply tsum_congr
  intro n
  rw [poissonMeasure_singleton, ← ENNReal.ofReal_pow hq,
    ← ENNReal.ofReal_mul (pow_nonneg hq n)]
  congr 1
  rw [mul_pow]
  ring

/-- Exact void probability in a cell, including empty/full forbidden mark sets. -/
theorem cell_void_probability (d : ℝ≥0) {A : Set X} (hA : MeasurableSet A) :
    markedCellLaw μ d {c | CellAvoids A c} =
      ENNReal.ofReal (Real.exp (-(d : ℝ) * μ.real A)) := by
  unfold markedCellLaw
  rw [Measure.prod_apply (measurableSet_cellAvoids hA)]
  change (∫⁻ n : ℕ, (Measure.infinitePi (fun _ : ℕ => μ))
    {x : ℕ → X | ∀ k, k < n → x k ∉ A} ∂poissonMeasure d) = _
  simp_rw [prefix_avoid_probability μ hA]
  have hq : ENNReal.ofReal (μ.real Aᶜ) = μ Aᶜ :=
    ENNReal.ofReal_toReal (measure_ne_top μ Aᶜ)
  rw [← hq, poisson_power_integral d _ measureReal_nonneg]
  have hc : μ.real A + μ.real Aᶜ = 1 := by
    simpa using measureReal_add_measureReal_compl (μ := μ) hA
  congr 2
  nlinarith

variable {ι : Type*}

/-- Independence gives the exact void probability for any finite collection of cells. -/
theorem finite_cells_void_probability (d : ℝ≥0) (s : Finset ι) (A : ι → Set X)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    (Measure.infinitePi (fun _ : ι => markedCellLaw μ d))
      {ω | ∀ i ∈ s, CellAvoids (A i) (ω i)} =
      ENNReal.ofReal (Real.exp (-(d : ℝ) * ∑ i ∈ s, μ.real (A i))) := by
  classical
  have he : {ω : ι → ℕ × (ℕ → X) | ∀ i ∈ s, CellAvoids (A i) (ω i)} =
      Set.pi s (fun i => {c | CellAvoids (A i) c}) := rfl
  rw [he, Measure.infinitePi_pi (fun _ : ι => markedCellLaw μ d)
    (fun i hi => measurableSet_cellAvoids (hA i hi))]
  have hp : (∏ i ∈ s, markedCellLaw μ d {c | CellAvoids (A i) c}) =
      ∏ i ∈ s, ENNReal.ofReal (Real.exp (-(d : ℝ) * μ.real (A i))) :=
    Finset.prod_congr rfl (fun i hi => cell_void_probability μ d (hA i hi))
  rw [hp, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le),
    ← Real.exp_sum]
  congr 2
  rw [Finset.mul_sum]

end MO334845Void


namespace MO334845Void

open OMA.S_mo_334845 MeasureTheory Set
open scoped ENNReal NNReal BigOperators

def cellPoint (c : ℕ × ℕ) (u : unitInterval × unitInterval) : Plane :=
  !₂[(c.1 : ℝ) + (u.1 : ℝ), (c.2 : ℝ) + (u.2 : ℝ)]

def OrchardAvoids (B : Set Plane) (ω : Orchard) : Prop :=
  ∀ i, IsTree ω i → OMA.S_mo_334845.center ω i ∉ B

lemma continuous_cellPoint (c : ℕ × ℕ) : Continuous (cellPoint c) := by
  unfold cellPoint
  fun_prop

lemma orchardAvoids_iff_cells (B : Set Plane) (ω : Orchard) :
    OrchardAvoids B ω ↔ ∀ c : ℕ × ℕ, CellAvoids (cellPoint c ⁻¹' B) (ω c) := by
  constructor
  · intro h c k hk
    exact h (c.1, c.2, k) hk
  · intro h i hi
    exact h (i.1, i.2.1) i.2.2 hi

/-- Exact void probability in the imported orchard, when the region meets
only cells from the explicitly given finite set. -/
theorem orchard_void_probability_finite_cover (d : ℝ≥0) (B : Set Plane)
    (hB : MeasurableSet B) (s : Finset (ℕ × ℕ))
    (hcover : ∀ c u, cellPoint c u ∈ B → c ∈ s) :
    orchardLaw d {ω | OrchardAvoids B ω} =
      ENNReal.ofReal (Real.exp (-(d : ℝ) * ∑ c ∈ s,
        (volume : Measure (unitInterval × unitInterval)).real (cellPoint c ⁻¹' B))) := by
  have he : {ω : Orchard | OrchardAvoids B ω} =
      {ω | ∀ c ∈ s, CellAvoids (cellPoint c ⁻¹' B) (ω c)} := by
    ext ω
    rw [mem_ofPred_eq, orchardAvoids_iff_cells]
    constructor
    · exact fun h c _ => h c
    · intro h c k hk hc
      exact h c (hcover c ((ω c).2 k) hc) k hk hc
  rw [he]
  exact finite_cells_void_probability (volume : Measure (unitInterval × unitInterval))
    d s (fun c => cellPoint c ⁻¹' B)
    (fun c _ => hB.preimage (continuous_cellPoint c).measurable)

/-- A coordinate bound gives a concrete finite cover by lattice cells. -/
lemma finite_cover_of_coordinate_bound (B : Set Plane) (M : ℕ)
    (hB : ∀ z ∈ B, z 0 ≤ M ∧ z 1 ≤ M) :
    ∀ c u, cellPoint c u ∈ B →
      c ∈ (Finset.range (M+1)).product (Finset.range (M+1)) := by
  intro c u hu
  have hb := hB (cellPoint c u) hu
  have h0 : (c.1 : ℝ) + (u.1 : ℝ) ≤ M := hb.1
  have h1 : (c.2 : ℝ) + (u.2 : ℝ) ≤ M := hb.2
  have hc0 : c.1 ≤ M := by
    exact_mod_cast (show (c.1 : ℝ) ≤ M by linarith [u.1.property.1])
  have hc1 : c.2 ≤ M := by
    exact_mod_cast (show (c.2 : ℝ) ≤ M by linarith [u.2.property.1])
  exact Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hc0),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hc1)⟩

theorem orchard_void_probability_bounded (d : ℝ≥0) (B : Set Plane)
    (hB : MeasurableSet B) (M : ℕ) (hbound : ∀ z ∈ B, z 0 ≤ M ∧ z 1 ≤ M) :
    orchardLaw d {ω | OrchardAvoids B ω} =
      ENNReal.ofReal (Real.exp (-(d : ℝ) *
        ∑ c ∈ (Finset.range (M+1)).product (Finset.range (M+1)),
          (volume : Measure (unitInterval × unitInterval)).real (cellPoint c ⁻¹' B))) :=
  orchard_void_probability_finite_cover d B hB _ (finite_cover_of_coordinate_bound B M hbound)

end MO334845Void


namespace MO334845Void

open OMA.S_mo_334845 MeasureTheory Set
open scoped ENNReal NNReal BigOperators

def pairToPlane (z : ℝ × ℝ) : Plane := !₂[z.1, z.2]

lemma pairToPlane_measurePreserving : MeasurePreserving pairToPlane := by
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp
    ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow)

lemma shifted_unit_interval (i : ℕ) :
    MeasurePreserving (fun u : unitInterval => (i : ℝ) + (u : ℝ)) volume
      (volume.restrict (Ico (i : ℝ) ((i : ℝ) + 1))) := by
  have ht := (measurePreserving_add_left (volume : Measure ℝ) (i : ℝ)).restrict_preimage
    (measurableSet_Icc (a := (i : ℝ)) (b := (i : ℝ) + 1))
  have he : (fun x : ℝ => (i : ℝ) + x) ⁻¹' Icc (i : ℝ) ((i : ℝ) + 1) = Icc 0 1 := by
    ext x
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h0,h1⟩ <;> constructor <;> linarith
  rw [he] at ht
  rw [restrict_Ico_eq_restrict_Icc]
  exact ht.comp unitInterval.measurePreserving_coe

def coordinateCell (c : ℕ × ℕ) (u : unitInterval × unitInterval) : ℝ × ℝ :=
  ((c.1 : ℝ) + (u.1 : ℝ), (c.2 : ℝ) + (u.2 : ℝ))

def cellRectangle (c : ℕ × ℕ) : Set (ℝ × ℝ) :=
  Ico (c.1 : ℝ) ((c.1 : ℝ) + 1) ×ˢ Ico (c.2 : ℝ) ((c.2 : ℝ) + 1)

lemma coordinateCell_measurePreserving (c : ℕ × ℕ) :
    MeasurePreserving (coordinateCell c) volume (volume.restrict (cellRectangle c)) := by
  have h := (shifted_unit_interval c.1).prod (shifted_unit_interval c.2)
  rw [Measure.prod_restrict] at h
  exact h

lemma cell_mass_eq {B : Set Plane} (hB : MeasurableSet B) (c : ℕ × ℕ) :
    (volume : Measure (unitInterval × unitInterval)) (cellPoint c ⁻¹' B) =
      volume ((pairToPlane ⁻¹' B) ∩ cellRectangle c) := by
  have hpre : MeasurableSet (pairToPlane ⁻¹' B) :=
    hB.preimage pairToPlane_measurePreserving.measurable
  have hm := (coordinateCell_measurePreserving c).measure_preimage hpre.nullMeasurableSet
  rw [Measure.restrict_apply hpre] at hm
  exact hm

lemma rectangle_index_unique {c d : ℕ × ℕ} {z : ℝ × ℝ}
    (hc : z ∈ cellRectangle c) (hd : z ∈ cellRectangle d) : c = d := by
  have hc0 := (Nat.floor_eq_iff ((Nat.cast_nonneg c.1).trans hc.1.1)).mpr hc.1
  have hd0 := (Nat.floor_eq_iff ((Nat.cast_nonneg d.1).trans hd.1.1)).mpr hd.1
  have hc1 := (Nat.floor_eq_iff ((Nat.cast_nonneg c.2).trans hc.2.1)).mpr hc.2
  have hd1 := (Nat.floor_eq_iff ((Nat.cast_nonneg d.2).trans hd.2.1)).mpr hd.2
  exact Prod.ext (hc0.symm.trans hd0) (hc1.symm.trans hd1)

lemma grid_union (M : ℕ) :
    (⋃ c ∈ (Finset.range M).product (Finset.range M), cellRectangle c) =
      Ico (0 : ℝ) M ×ˢ Ico (0 : ℝ) M := by
  ext z
  constructor
  · intro hz
    obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.mp hz
    obtain ⟨hc0, hc1⟩ := Finset.mem_product.mp hc
    have h0 : (c.1 : ℝ) + 1 ≤ M := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hc0)
    have h1 : (c.2 : ℝ) + 1 ≤ M := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hc1)
    exact ⟨⟨(Nat.cast_nonneg c.1).trans hzc.1.1, hzc.1.2.trans_le h0⟩,
      ⟨(Nat.cast_nonneg c.2).trans hzc.2.1, hzc.2.2.trans_le h1⟩⟩
  · rintro ⟨hz0,hz1⟩
    refine mem_iUnion₂.mpr ⟨(⌊z.1⌋₊,⌊z.2⌋₊), ?_, ?_⟩
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr ((Nat.floor_lt hz0.1).mpr hz0.2),
          Finset.mem_range.mpr ((Nat.floor_lt hz1.1).mpr hz1.2)⟩
    · exact ⟨⟨Nat.floor_le hz0.1, Nat.lt_floor_add_one z.1⟩,
        ⟨Nat.floor_le hz1.1, Nat.lt_floor_add_one z.2⟩⟩

theorem sum_cell_masses {B : Set Plane} (hB : MeasurableSet B) (M : ℕ) :
    (∑ c ∈ (Finset.range M).product (Finset.range M),
      (volume : Measure (unitInterval × unitInterval)) (cellPoint c ⁻¹' B)) =
        volume ((pairToPlane ⁻¹' B) ∩ (Ico (0 : ℝ) M ×ˢ Ico (0 : ℝ) M)) := by
  classical
  simp_rw [cell_mass_eq hB]
  have hd : PairwiseDisjoint (↑((Finset.range M).product (Finset.range M)))
      (fun c => (pairToPlane ⁻¹' B) ∩ cellRectangle c) := by
    intro c _ d _ hcd
    apply Set.disjoint_left.mpr
    intro z hzc hzd
    exact hcd (rectangle_index_unique hzc.2 hzd.2)
  rw [← measure_biUnion_finset hd (fun c _ =>
    (hB.preimage pairToPlane_measurePreserving.measurable).inter
      (measurableSet_Ico.prod measurableSet_Ico))]
  congr 1
  rw [← grid_union M]
  ext z
  simp only [mem_iUnion, mem_inter_iff]
  constructor
  · rintro ⟨c,hc,hBz,hcz⟩
    exact ⟨hBz,c,hc,hcz⟩
  · rintro ⟨hBz,c,hc,hcz⟩
    exact ⟨c,hc,hBz,hcz⟩

/-- Exact area identity: overlaps of the original closed cells have disappeared
through the atomless replacement of each Icc by Ico. -/
theorem sum_cell_masses_eq_area {B : Set Plane} (hB : MeasurableSet B) (M : ℕ)
    (hbox : ∀ z ∈ B, (0 ≤ z 0 ∧ z 0 < M) ∧ (0 ≤ z 1 ∧ z 1 < M)) :
    (∑ c ∈ (Finset.range M).product (Finset.range M),
      (volume : Measure (unitInterval × unitInterval)) (cellPoint c ⁻¹' B)) = volume B := by
  rw [sum_cell_masses hB M]
  have hs : pairToPlane ⁻¹' B ⊆ Ico (0 : ℝ) M ×ˢ Ico (0 : ℝ) M := by
    intro z hz
    exact hbox (pairToPlane z) hz
  rw [inter_eq_left.mpr hs]
  exact pairToPlane_measurePreserving.measure_preimage hB.nullMeasurableSet

theorem sum_cell_real_masses_eq_area {B : Set Plane} (hB : MeasurableSet B) (M : ℕ)
    (hbox : ∀ z ∈ B, (0 ≤ z 0 ∧ z 0 < M) ∧ (0 ≤ z 1 ∧ z 1 < M)) :
    (∑ c ∈ (Finset.range M).product (Finset.range M),
      (volume : Measure (unitInterval × unitInterval)).real (cellPoint c ⁻¹' B)) =
      (volume : Measure Plane).real B := by
  have he := congrArg ENNReal.toReal (sum_cell_masses_eq_area hB M hbox)
  simpa only [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), measureReal_def] using he

/-- The imported cell process has the usual Poisson void law for every measurable
region in a bounded quadrant box. -/
theorem orchard_void_probability_area (d : ℝ≥0) (B : Set Plane) (hB : MeasurableSet B)
    (M : ℕ) (hbox : ∀ z ∈ B, (0 ≤ z 0 ∧ z 0 ≤ M) ∧ (0 ≤ z 1 ∧ z 1 ≤ M)) :
    orchardLaw d {ω | OrchardAvoids B ω} =
      ENNReal.ofReal (Real.exp (-(d : ℝ) * (volume : Measure Plane).real B)) := by
  rw [orchard_void_probability_bounded d B hB M (fun z hz =>
    ⟨(hbox z hz).1.2, (hbox z hz).2.2⟩)]
  rw [sum_cell_real_masses_eq_area hB (M+1) (fun z hz => ?_)]
  have h := hbox z hz
  push_cast
  exact ⟨⟨h.1.1, by linarith [h.1.2]⟩, ⟨h.2.1, by linarith [h.2.2]⟩⟩

end MO334845Void



#print axioms MO334845Void.orchard_void_probability_bounded
#print axioms MO334845Void.orchard_void_probability_area
