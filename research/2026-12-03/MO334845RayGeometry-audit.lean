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


namespace MO334845RayGeometry

noncomputable section

open OMA.S_mo_334845 MO334845Measurable Set

/-- Open tube of obstacle centres forbidden by the segment from the origin to y. -/
def tube (y : Plane) (r : ℝ) : Set Plane :=
  {c | ∃ t ∈ Icc (0 : ℝ) 1, dist (t • y) c < r}

def RayClear (ω : Orchard) (y : Plane) (r : ℝ) : Prop :=
  ∀ i, IsTree ω i → ∀ t ∈ Icc (0 : ℝ) 1, r ≤ dist (t • y) (center ω i)

theorem rayClear_iff_no_centres (ω : Orchard) (y : Plane) (r : ℝ) :
    RayClear ω y r ↔ ∀ i, IsTree ω i → center ω i ∉ tube y r := by
  simp only [RayClear,tube,Set.mem_ofPred_eq,not_exists,not_and,not_lt]

theorem isOpen_tube (y : Plane) (r : ℝ) : IsOpen (tube y r) := by
  have he : tube y r = ⋃ t ∈ Icc (0 : ℝ) 1, Metric.ball (t • y) r := by
    ext c
    simp [tube,dist_comm]
  rw [he]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball

theorem tube_subset_ball (y : Plane) (r : ℝ) :
    tube y r ⊆ Metric.ball 0 (‖y‖+r) := by
  intro c ⟨t,ht,hc⟩
  rw [Metric.mem_ball,dist_zero_right]
  have hn : ‖t • y‖ ≤ ‖y‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    nlinarith [norm_nonneg y,ht.2]
  have htri := dist_triangle c (t • y) 0
  rw [dist_zero_right,dist_zero_right,dist_comm c (t • y)] at htri
  linarith

theorem isBounded_tube (y : Plane) (r : ℝ) : Bornology.IsBounded (tube y r) :=
  Metric.isBounded_ball.subset (tube_subset_ball y r)

/-- First contact along a segment entering a closed target ball. The segment ending
at the first contact enters no point of the target's open ball. -/
theorem first_contact {x y : Plane} {r : ℝ}
    (hout : r < dist (0 : Plane) x) (hin : dist y x ≤ r) :
    ∃ u ∈ Icc (0 : ℝ) 1, dist (u • y) x = r ∧
      ∀ t ∈ Icc (0 : ℝ) 1, r ≤ dist (t • (u • y)) x := by
  let f : ℝ → ℝ := fun u => dist (u • y) x
  have hf : Continuous f := by fun_prop
  let S : Set ℝ := Icc 0 1 ∩ {u | f u ≤ r}
  have hS : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_le hf continuous_const)
  have hSne : S.Nonempty := ⟨1,by simpa [S,f] using hin⟩
  obtain ⟨u,hu,hmin⟩ := hS.exists_isMinOn hSne continuousOn_id
  have hu01 : u ∈ Icc (0 : ℝ) 1 := hu.1
  have hf0 : r < f 0 := by simpa [f] using hout
  have hueq : f u = r := by
    rcases lt_or_eq_of_le (show f u ≤ r from hu.2) with hlt | heq
    · obtain ⟨v,hv,hfv⟩ :=
        intermediate_value_Ioo' hu01.1 hf.continuousOn ⟨hlt,hf0⟩
      have hvS : v ∈ S := ⟨⟨hv.1.le,hv.2.le.trans hu01.2⟩,hfv.le⟩
      have hminv : u ≤ v := hmin hvS
      exact False.elim (not_lt_of_ge hminv hv.2)
    · exact heq
  refine ⟨u,hu01,hueq,?_⟩
  intro t ht
  rw [smul_smul]
  change r ≤ f (t*u)
  by_contra hbad
  have hbad' : f (t*u) < r := lt_of_not_ge hbad
  have htu0 : 0 ≤ t*u := mul_nonneg ht.1 hu01.1
  have htu : t*u ≤ u := by nlinarith [hu01.1,ht.2]
  obtain ⟨v,hv,hfv⟩ :=
    intermediate_value_Ioo' htu0 hf.continuousOn ⟨hbad',hf0⟩
  have hvS : v ∈ S := ⟨⟨hv.1.le,(hv.2.le.trans htu).trans hu01.2⟩,hfv.le⟩
  have hminv : u ≤ v := hmin hvS
  exact not_lt_of_ge hminv (hv.2.trans_le htu)

/-- A clear segment reaching the target closed disk gives exact insertion visibility.
The target's own disk is handled by first_contact, not discarded. -/
theorem rayClear_implies_visible (ω : Orchard) {x y : Plane} {r : ℝ}
    (hout : r < dist (0 : Plane) x) (hin : dist y x ≤ r)
    (hclear : RayClear ω y r) : InsertionVisible ω x r := by
  obtain ⟨u,hu,hcontact,hself⟩ := first_contact hout hin
  refine ⟨u • y,hcontact,?_,?_⟩
  · exact (forall_segment_iff _ _ _).mpr fun t => hself t t.property
  · intro i hi
    apply (forall_segment_iff _ _ _).mpr
    intro t
    rw [smul_smul]
    apply hclear i hi (t*u)
    constructor
    · exact mul_nonneg t.property.1 hu.1
    · nlinarith [t.property.1,t.property.2,hu.1,hu.2]

/-- Moving a truncated endpoint by at most δ only requires reducing the obstacle
radius by δ. This estimate is rotation invariant and holds for every orchard. -/
theorem rayClear_perturb (ω : Orchard) {p y : Plane} {r δ u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hclose : dist y (u • p) ≤ δ)
    (hclear : RayClear ω p r) : RayClear ω y (r-δ) := by
  intro i hi t ht
  have hprod : t*u ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact mul_nonneg ht.1 hu.1
    · nlinarith [ht.1,ht.2,hu.1,hu.2]
  have horig := hclear i hi (t*u) hprod
  rw [← smul_smul] at horig
  have hδ : 0 ≤ δ := dist_nonneg.trans hclose
  have hdist : dist (t • (u • p)) (t • y) ≤ δ := by
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,
      ← dist_eq_norm,dist_comm]
    nlinarith [ht.2,dist_nonneg (x := y) (y := u • p)]
  have htri := dist_triangle (t • (u • p)) (t • y) (center ω i)
  linarith

theorem visible_implies_perturbed_ray (ω : Orchard) {x : Plane} {r : ℝ}
    (hvis : InsertionVisible ω x r) :
    ∃ p : Plane, dist p x = r ∧ ∀ {y : Plane} {u δ : ℝ},
      u ∈ Icc (0 : ℝ) 1 → dist y (u • p) ≤ δ → RayClear ω y (r-δ) := by
  obtain ⟨p,hp,_,hothers⟩ := hvis
  refine ⟨p,hp,?_⟩
  intro y u δ hu hδ
  apply rayClear_perturb ω hu hδ
  intro i hi t ht
  exact (forall_segment_iff _ _ _).mp (hothers i hi) ⟨t,ht⟩

def gridHeight (r : ℝ) (m j : ℕ) : ℝ := -r + 2*r*j/m

def gridEnd (s r : ℝ) (m j : ℕ) : Plane := !₂[s,gridHeight r m j]

def shortGridEnd (s r : ℝ) (m j : ℕ) : Plane :=
  !₂[(1-1/(m:ℝ))*s,(1-1/(m:ℝ))*gridHeight r m j]

lemma gridHeight_bounds {r : ℝ} (hr : 0 ≤ r) {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) :
    |gridHeight r m j| ≤ r := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hjR : (j:ℝ) ≤ m := by exact_mod_cast hj
  have hh0 : 0 ≤ 2*r*j/(m:ℝ) := by positivity
  have hh1 : 2*r*j/(m:ℝ) ≤ 2*r := (div_le_iff₀ hmR).mpr (by nlinarith)
  rw [gridHeight,abs_le]
  constructor <;> linarith

/-- Nearest grid point, with an explicit allowance outside the target interval. -/
lemma exists_gridHeight_near {r w δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    {m : ℕ} (hm : 0 < m) (hw : |w| ≤ r+δ) :
    ∃ j ≤ m, |w-gridHeight r m j| ≤ r/(m:ℝ)+δ := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hstep : 0 ≤ r/(m:ℝ) := div_nonneg hr.le hmR.le
  by_cases hwlo : w < -r
  · refine ⟨0,Nat.zero_le _,?_⟩
    simp only [gridHeight,Nat.cast_zero,mul_zero,zero_div,add_zero,sub_neg_eq_add]
    rw [abs_of_nonpos (by linarith)]
    linarith [(abs_le.mp hw).1]
  by_cases hwhi : r < w
  · refine ⟨m,le_rfl,?_⟩
    have he : gridHeight r m m = r := by
      unfold gridHeight
      rw [mul_div_cancel_right₀ _ hmR.ne']
      ring
    rw [he,abs_of_nonneg (by linarith)]
    linarith [(abs_le.mp hw).2]
  have hw0 : -r ≤ w := le_of_not_gt hwlo
  have hw1 : w ≤ r := le_of_not_gt hwhi
  let x : ℝ := (w+r)*(m:ℝ)/(2*r)
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) hmR.le) (by linarith)
  have hx1 : x ≤ m := (div_le_iff₀ (by linarith : 0 < 2*r)).mpr (by nlinarith)
  let j : ℕ := ⌊x+(1/2:ℝ)⌋₊
  have hjm : j ≤ m := by
    apply Nat.le_of_lt_succ
    apply (Nat.floor_lt (by linarith : 0 ≤ x+(1/2:ℝ))).mpr
    push_cast
    linarith
  have hj0 : (j:ℝ) ≤ x+1/2 := Nat.floor_le (by linarith)
  have hj1 : x+1/2 < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hnear : |x-j| ≤ (1/2:ℝ) := by rw [abs_le]; constructor <;> linarith
  have he : w-gridHeight r m j = (2*r/(m:ℝ))*(x-j) := by
    dsimp [gridHeight,x]
    field_simp
    ring
  have hh := mul_le_mul_of_nonneg_left hnear (by positivity : 0 ≤ 2*r/(m:ℝ))
  refine ⟨j,hjm,?_⟩
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*r/(m:ℝ))]
  have heq : (2*r/(m:ℝ))*(1/2) = r/(m:ℝ) := by ring
  rw [heq] at hh
  linarith

-- The vertical norm calculation is the same elementary identity as in the
-- independently checked MO334845BlockingRectangle module of this collaboration.
lemma norm_vertical (b : ℝ) : ‖(!₂[0,b] : Plane)‖ = |b| := by
  have hs := EuclideanSpace.real_norm_sq_eq (!₂[0,b] : Plane)
  simp [Fin.sum_univ_two] at hs
  nlinarith [norm_nonneg (!₂[0,b] : Plane),abs_nonneg b,sq_abs b]

lemma norm_horizontal (b : ℝ) : ‖(!₂[b,0] : Plane)‖ = |b| := by
  have hs := EuclideanSpace.real_norm_sq_eq (!₂[b,0] : Plane)
  simp [Fin.sum_univ_two] at hs
  nlinarith [norm_nonneg (!₂[b,0] : Plane),abs_nonneg b,sq_abs b]

theorem full_grid_ray_implies_visible (ω : Orchard) (R : Plane ≃ₗᵢ[ℝ] Plane)
    {s r : ℝ} (hr : 0 < r) (hs : r < s) {m j : ℕ} (hm : 0 < m) (hj : j ≤ m)
    (hclear : RayClear ω (R (gridEnd s r m j)) r) :
    InsertionVisible ω (R (!₂[s,0] : Plane)) r := by
  apply rayClear_implies_visible ω (y := R (gridEnd s r m j)) _ _ hclear
  · simpa only [dist_zero_left,R.norm_map,norm_horizontal,abs_of_pos (hr.trans hs)] using hs
  · have he : (gridEnd s r m j) - (!₂[s,0] : Plane) =
        (!₂[0,gridHeight r m j] : Plane) := by
      ext i
      fin_cases i <;> simp [gridEnd]
    rw [R.isometry.dist_eq,dist_eq_norm,he,norm_vertical]
    exact gridHeight_bounds hr.le hm hj

/-- Quantitative approximation of a target contact by a truncated grid ray.
The sufficient threshold s≥(m+1)r is slightly stronger than needed in some cases,
and follows from the simpler threshold s≥2mr when m≥1. -/
theorem contact_near_short_grid {s r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 3 ≤ m)
    (hs : ((m:ℝ)+1)*r ≤ s) (p : Plane) (hp : dist p (!₂[s,0] : Plane) ≤ r) :
    ∃ j ≤ m, ∃ u ∈ Icc (0 : ℝ) 1,
      dist (shortGridEnd s r m j) (u • p) ≤ 2*r/(m:ℝ) := by
  have hmR : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : 0 < (m:ℝ) := by linarith
  have hs0 : 0 < s := by nlinarith
  have hpx : |p 0-s| ≤ r := by
    have h := (PiLp.norm_apply_le (p-(!₂[s,0] : Plane)) 0).trans
      (show ‖p-(!₂[s,0] : Plane)‖ ≤ r by simpa only [dist_eq_norm] using hp)
    simpa using h
  have hpy : |p 1| ≤ r := by
    have h := (PiLp.norm_apply_le (p-(!₂[s,0] : Plane)) 1).trans
      (show ‖p-(!₂[s,0] : Plane)‖ ≤ r by simpa only [dist_eq_norm] using hp)
    simpa using h
  have hp0 : 0 < p 0 := by nlinarith [(abs_le.mp hpx).1]
  have hmult : (m:ℝ)*s ≤ ((m:ℝ)+1)*p 0 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ (m:ℝ)+1)
      (show 0 ≤ p 0-(s-r) by linarith [(abs_le.mp hpx).1])]
  have hratio : s*r/p 0 ≤ r+r/(m:ℝ) := by
    apply (div_le_iff₀ hp0).mpr
    calc
      s*r ≤ (((m:ℝ)+1)*p 0*r)/(m:ℝ) :=
        (le_div_iff₀ hmpos).mpr (by nlinarith [mul_le_mul_of_nonneg_right hmult hr.le])
      _ = (r+r/(m:ℝ))*p 0 := by field_simp
  let w : ℝ := s*p 1/p 0
  have hw : |w| ≤ r+r/(m:ℝ) := by
    dsimp [w]
    rw [abs_div,abs_mul,abs_of_pos hs0,abs_of_pos hp0]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpy hs0.le) hp0.le).trans hratio
  obtain ⟨j,hjm,hj⟩ := exists_gridHeight_near hr (by positivity : 0 ≤ r/(m:ℝ))
    (show 0 < m by omega) hw
  let β : ℝ := 1-1/(m:ℝ)
  have hβ : β ∈ Icc (0 : ℝ) 1 := by
    have hi0 : 0 ≤ (1:ℝ)/(m:ℝ) := by positivity
    have hi1 : (1:ℝ)/(m:ℝ) ≤ 1 := (div_le_iff₀ hmpos).mpr (by linarith)
    constructor <;> dsimp [β] <;> linarith
  have hsr : r ≤ s/(m:ℝ) := (le_div_iff₀ hmpos).mpr (by nlinarith)
  have hβs : β*s ≤ p 0 := by
    have he : β*s = s-s/(m:ℝ) := by dsimp [β]; ring
    rw [he]
    linarith [(abs_le.mp hpx).1]
  let u : ℝ := β*s/p 0
  have hu : u ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (mul_nonneg hβ.1 hs0.le) hp0.le,
      (div_le_iff₀ hp0).mpr (by simpa using hβs)⟩
  have he : shortGridEnd s r m j - u • p =
      (!₂[0,β*(gridHeight r m j-w)] : Plane) := by
    ext i
    fin_cases i
    · simp [shortGridEnd,u,β,div_mul_cancel₀ _ hp0.ne']
    · simp [shortGridEnd,u,β,w]
      ring
  refine ⟨j,hjm,u,hu,?_⟩
  rw [dist_eq_norm,he,norm_vertical,abs_mul,abs_of_nonneg hβ.1,abs_sub_comm]
  have hh := mul_le_mul_of_nonneg_left hj hβ.1
  have hδ : 0 ≤ r/(m:ℝ) := by positivity
  calc
    β * |w-gridHeight r m j| ≤ β * (r/(m:ℝ)+r/(m:ℝ)) := hh
    _ ≤ 1 * (r/(m:ℝ)+r/(m:ℝ)) :=
      mul_le_mul_of_nonneg_right hβ.2 (add_nonneg hδ hδ)
    _ = 2*r/(m:ℝ) := by ring

theorem visible_implies_short_grid_ray (ω : Orchard) (R : Plane ≃ₗᵢ[ℝ] Plane)
    {s r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 3 ≤ m)
    (hs : ((m:ℝ)+1)*r ≤ s)
    (hvis : InsertionVisible ω (R (!₂[s,0] : Plane)) r) :
    ∃ j ≤ m, RayClear ω (R (shortGridEnd s r m j)) (r*(1-2/(m:ℝ))) := by
  obtain ⟨p,hp,hperturb⟩ := visible_implies_perturbed_ray ω hvis
  have hp' : dist (R.symm p) (!₂[s,0] : Plane) ≤ r := by
    calc
      _ = dist p (R (!₂[s,0] : Plane)) := by
        simpa using R.symm.isometry.dist_eq p (R (!₂[s,0] : Plane))
      _ ≤ r := hp.le
  obtain ⟨j,hj,u,hu,hclose⟩ := contact_near_short_grid hr hm hs (R.symm p) hp'
  refine ⟨j,hj,?_⟩
  have hdist : dist (R (shortGridEnd s r m j)) (u • p) ≤ 2*r/(m:ℝ) := by
    have he := R.isometry.dist_eq (shortGridEnd s r m j) (u • R.symm p)
    simpa only [map_smul,R.apply_symm_apply] using he.trans_le hclose
  have hclear := hperturb hu hdist
  have he : r-2*r/(m:ℝ) = r*(1-2/(m:ℝ)) := by ring
  simpa only [he] using hclear

theorem grid_event_subset_visible (R : Plane ≃ₗᵢ[ℝ] Plane)
    {s r : ℝ} (hr : 0 < r) (hs : r < s) {m : ℕ} (hm : 0 < m) :
    (⋃ j ∈ Finset.range (m+1), {ω | RayClear ω (R (gridEnd s r m j)) r}) ⊆
      {ω | InsertionVisible ω (R (!₂[s,0] : Plane)) r} := by
  intro ω hω
  simp only [Set.mem_iUnion] at hω
  obtain ⟨j,hj,hclear⟩ := hω
  exact full_grid_ray_implies_visible ω R hr hs hm
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hclear

theorem visible_subset_short_grid_event (R : Plane ≃ₗᵢ[ℝ] Plane)
    {s r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 3 ≤ m)
    (hs : ((m:ℝ)+1)*r ≤ s) :
    {ω | InsertionVisible ω (R (!₂[s,0] : Plane)) r} ⊆
      ⋃ j ∈ Finset.range (m+1),
        {ω | RayClear ω (R (shortGridEnd s r m j)) (r*(1-2/(m:ℝ)))} := by
  intro ω hω
  obtain ⟨j,hj,hclear⟩ := visible_implies_short_grid_ray ω R hr hm hs hω
  simp only [Set.mem_iUnion]
  exact ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),hclear⟩

end

end MO334845RayGeometry

#print axioms MO334845RayGeometry.grid_event_subset_visible
#print axioms MO334845RayGeometry.visible_subset_short_grid_event
#print axioms MO334845RayGeometry.isBounded_tube
