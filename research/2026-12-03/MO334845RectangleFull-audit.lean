import OMAStatements.S_mo_334845

/-! Private blocking geometry for MO334845, with exact Euclidean distances.
The elementary witness uses the same horizontal coordinate as the blocking center.
No trigonometric approximation or visibility probability is assumed. -/
namespace MO334845BlockingRectangle

open OMA.S_mo_334845 Set MeasureTheory
open scoped ENNReal NNReal

lemma norm_vertical (b : ℝ) : ‖(!₂[0,b] : Plane)‖ = |b| := by
  have hs := EuclideanSpace.real_norm_sq_eq (!₂[0,b] : Plane)
  simp [Fin.sum_univ_two] at hs
  nlinarith [norm_nonneg (!₂[0,b] : Plane), abs_nonneg b, sq_abs b]

/-- A blocker in the central rectangle intersects every segment to the unit disk. -/
theorem horizontal_blocking_parameter (s v w : ℝ) (hs : 12 ≤ s)
    (hv : s/6 ≤ v ∧ v ≤ s/3) (hw : |w| ≤ 1/3)
    (p : Plane) (hp : dist p (!₂[s,0] : Plane) ≤ 1) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ dist (τ • p) (!₂[v,w] : Plane) < 1 := by
  have hpx : |p 0 - s| ≤ 1 := by
    have h := (PiLp.norm_apply_le (p - (!₂[s,0] : Plane)) 0).trans
      (show ‖p - (!₂[s,0] : Plane)‖ ≤ 1 by simpa only [dist_eq_norm] using hp)
    simpa using h
  have hpy : |p 1| ≤ 1 := by
    have h := (PiLp.norm_apply_le (p - (!₂[s,0] : Plane)) 1).trans
      (show ‖p - (!₂[s,0] : Plane)‖ ≤ 1 by simpa only [dist_eq_norm] using hp)
    simpa using h
  have hp0 : 0 < p 0 := by linarith [(abs_le.mp hpx).1]
  have hv0 : 0 ≤ v := by linarith [hv.1]
  let τ : ℝ := v / p 0
  have hτ0 : 0 ≤ τ := div_nonneg hv0 hp0.le
  have hτhalf : τ ≤ 1/2 := by
    apply (div_le_iff₀ hp0).mpr
    linarith [hv.2, (abs_le.mp hpx).1]
  have hprod : |τ * p 1| ≤ τ := by
    rw [abs_mul, abs_of_nonneg hτ0]
    simpa using mul_le_mul_of_nonneg_left hpy hτ0
  have hb : |τ * p 1 - w| ≤ 5/6 := by
    have ht := abs_sub_le (τ * p 1) 0 w
    simp only [sub_zero, zero_sub, abs_neg] at ht
    linarith
  have he : τ • p - (!₂[v,w] : Plane) = (!₂[0,τ * p 1 - w] : Plane) := by
    ext i
    fin_cases i
    · simp [τ, div_mul_cancel₀ v hp0.ne']
    · simp
  refine ⟨τ,hτ0,by linarith,?_⟩
  rw [dist_eq_norm,he,norm_vertical]
  linarith

theorem horizontal_blocking_segment (s v w : ℝ) (hs : 12 ≤ s)
    (hv : s/6 ≤ v ∧ v ≤ s/3) (hw : |w| ≤ 1/3)
    (p : Plane) (hp : dist p (!₂[s,0] : Plane) ≤ 1) :
    ∃ q ∈ segment ℝ (0 : Plane) p, dist q (!₂[v,w] : Plane) < 1 := by
  obtain ⟨τ,hτ0,hτ1,hτ⟩ := horizontal_blocking_parameter s v w hs hv hw p hp
  refine ⟨τ • p,?_,hτ⟩
  rw [segment_eq_image]
  exact ⟨τ,⟨hτ0,hτ1⟩,by simp⟩

def rotate (c d : ℝ) (p : Plane) : Plane :=
  !₂[c*p 0-d*p 1, d*p 0+c*p 1]

noncomputable def rotation (c d : ℝ) (hunit : c^2+d^2=1) : Plane ≃ₗᵢ[ℝ] Plane where
  toLinearEquiv :=
    { toFun := rotate c d
      invFun := rotate c (-d)
      left_inv := by
        intro p
        ext i
        fin_cases i <;> simp [rotate]
        · linear_combination p 0 * hunit
        · linear_combination p 1 * hunit
      right_inv := by
        intro p
        ext i
        fin_cases i <;> simp [rotate]
        · linear_combination p 0 * hunit
        · linear_combination p 1 * hunit
      map_add' := by
        intro p q
        ext i
        fin_cases i <;> simp [rotate] <;> ring
      map_smul' := by
        intro a p
        ext i
        fin_cases i <;> simp [rotate] <;> ring }
  norm_map' := by
    intro p
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two]
    calc
      (c*p 0-d*p 1)^2+(d*p 0+c*p 1)^2 = (c^2+d^2)*((p 0)^2+(p 1)^2) := by ring
      _ = _ := by rw [hunit,one_mul]

theorem rotated_blocking_segment (R : Plane ≃ₗᵢ[ℝ] Plane) (s v w : ℝ)
    (hs : 12 ≤ s) (hv : s/6 ≤ v ∧ v ≤ s/3) (hw : |w| ≤ 1/3)
    (p : Plane) (hp : dist p (R (!₂[s,0] : Plane)) ≤ 1) :
    ∃ q ∈ segment ℝ (0 : Plane) p, dist q (R (!₂[v,w] : Plane)) < 1 := by
  have hp' : dist (R.symm p) (!₂[s,0] : Plane) ≤ 1 := by
    calc
      dist (R.symm p) (!₂[s,0] : Plane) = dist p (R (!₂[s,0] : Plane)) := by
        simpa using R.symm.isometry.dist_eq p (R (!₂[s,0] : Plane))
      _ ≤ 1 := hp
  obtain ⟨τ,hτ0,hτ1,hτ⟩ := horizontal_blocking_parameter s v w hs hv hw (R.symm p) hp'
  refine ⟨τ • p,?_,?_⟩
  · rw [segment_eq_image]
    exact ⟨τ,⟨hτ0,hτ1⟩,by simp⟩
  · have h := R.isometry.dist_eq (τ • R.symm p) (!₂[v,w] : Plane)
    simpa only [map_smul,R.apply_symm_apply] using h.trans_lt hτ

end MO334845BlockingRectangle


namespace MO334845BlockingRectangle

open OMA.S_mo_334845 Set MeasureTheory
open scoped ENNReal NNReal

def baseRectangle (s : ℝ) (upper : Bool) : Set Plane :=
  (fun p : Plane => (p 0,p 1)) ⁻¹'
    (Icc (s/6) (s/3) ×ˢ if upper then Icc 0 (1/3) else Icc (-1/3) 0)

def rotatedRectangle (R : Plane ≃ₗᵢ[ℝ] Plane) (s : ℝ) (upper : Bool) : Set Plane :=
  R.symm ⁻¹' baseRectangle s upper

lemma measurableSet_baseRectangle (s : ℝ) (upper : Bool) : MeasurableSet (baseRectangle s upper) := by
  unfold baseRectangle
  split_ifs <;> exact (measurableSet_Icc.prod measurableSet_Icc).preimage (by fun_prop)

lemma measurableSet_rotatedRectangle (R : Plane ≃ₗᵢ[ℝ] Plane) (s : ℝ) (upper : Bool) :
    MeasurableSet (rotatedRectangle R s upper) :=
  (measurableSet_baseRectangle s upper).preimage R.symm.continuous.measurable

lemma planeToPair_measurePreserving : MeasurePreserving (fun p : Plane => (p 0,p 1)) :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

lemma volume_baseRectangle (s : ℝ) (hs : 0 ≤ s) (upper : Bool) :
    volume (baseRectangle s upper) = ENNReal.ofReal (s/18) := by
  have hw : 0 ≤ s/3-s/6 := by linarith
  unfold baseRectangle
  split_ifs
  all_goals
    rw [planeToPair_measurePreserving.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
    change (volume : Measure ℝ).prod volume (_ ×ˢ _) = _
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul hw]
    congr 1
    ring

theorem volume_rotatedRectangle (R : Plane ≃ₗᵢ[ℝ] Plane) (s : ℝ) (hs : 0 ≤ s) (upper : Bool) :
    volume (rotatedRectangle R s upper) = ENNReal.ofReal (s/18) := by
  rw [rotatedRectangle, R.symm.measurePreserving.measure_preimage
    (measurableSet_baseRectangle s upper).nullMeasurableSet, volume_baseRectangle s hs]

lemma upper_rectangle_nonnegative (c d s : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hdc : d ≤ c) (hs : 12 ≤ s) {p : Plane} (hp : p ∈ baseRectangle s true) :
    0 ≤ rotate c d p 0 ∧ 0 ≤ rotate c d p 1 := by
  change (s/6 ≤ p 0 ∧ p 0 ≤ s/3) ∧ (0 ≤ p 1 ∧ p 1 ≤ 1/3) at hp
  have hv : 0 ≤ p 0 := by linarith [hp.1.1]
  have hm : 0 ≤ p 0-p 1 := by linarith [hp.1.1,hp.2.2]
  change 0 ≤ c*p 0-d*p 1 ∧ 0 ≤ d*p 0+c*p 1
  constructor
  · nlinarith [mul_nonneg hc hm, mul_nonneg (sub_nonneg.mpr hdc) hp.2.1]
  · exact add_nonneg (mul_nonneg hd hv) (mul_nonneg hc hp.2.1)

lemma lower_rectangle_nonnegative (c d s : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : c ≤ d) (hs : 12 ≤ s) {p : Plane} (hp : p ∈ baseRectangle s false) :
    0 ≤ rotate c d p 0 ∧ 0 ≤ rotate c d p 1 := by
  change (s/6 ≤ p 0 ∧ p 0 ≤ s/3) ∧ (-1/3 ≤ p 1 ∧ p 1 ≤ 0) at hp
  have hv : 0 ≤ p 0 := by linarith [hp.1.1]
  have hm : 0 ≤ p 0+p 1 := by linarith [hp.1.1,hp.2.1]
  change 0 ≤ c*p 0-d*p 1 ∧ 0 ≤ d*p 0+c*p 1
  constructor
  · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hd hp.2.2).trans (mul_nonneg hc hv))
  · nlinarith [mul_nonneg hd hm, mul_nonneg (sub_nonneg.mpr hcd) (neg_nonneg.mpr hp.2.2)]

theorem rotatedRectangle_subset_quadrant (c d s : ℝ) (hunit : c^2+d^2=1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : 12 ≤ s) :
    rotatedRectangle (rotation c d hunit) s (decide (d ≤ c)) ⊆
      {p : Plane | 0 ≤ p 0 ∧ 0 ≤ p 1} := by
  intro z hz
  let R := rotation c d hunit
  by_cases hdc : d ≤ c
  · have hp : R.symm z ∈ baseRectangle s true := by simpa [rotatedRectangle,hdc,R] using hz
    have h := upper_rectangle_nonnegative c d s hc hd hdc hs hp
    change 0 ≤ (R (R.symm z)) 0 ∧ 0 ≤ (R (R.symm z)) 1 at h
    simpa using h
  · have hp : R.symm z ∈ baseRectangle s false := by simpa [rotatedRectangle,hdc,R] using hz
    have h := lower_rectangle_nonnegative c d s hc hd (le_of_not_ge hdc) hs hp
    change 0 ≤ (R (R.symm z)) 0 ∧ 0 ≤ (R (R.symm z)) 1 at h
    simpa using h

theorem every_point_blocks (R : Plane ≃ₗᵢ[ℝ] Plane) (s : ℝ) (hs : 12 ≤ s)
    (upper : Bool) {z : Plane} (hz : z ∈ rotatedRectangle R s upper)
    (p : Plane) (hp : dist p (R (!₂[s,0] : Plane)) ≤ 1) :
    ∃ q ∈ segment ℝ (0 : Plane) p, dist q z < 1 := by
  have hbase : R.symm z ∈ baseRectangle s upper := hz
  have hv : s/6 ≤ R.symm z 0 ∧ R.symm z 0 ≤ s/3 := hbase.1
  have hw : |R.symm z 1| ≤ 1/3 := by
    cases upper
    · have h : -1/3 ≤ R.symm z 1 ∧ R.symm z 1 ≤ 0 := hbase.2
      exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
    · have h : 0 ≤ R.symm z 1 ∧ R.symm z 1 ≤ 1/3 := hbase.2
      exact abs_le.mpr ⟨by linarith [h.1],h.2⟩
  have he : (!₂[R.symm z 0,R.symm z 1] : Plane) = R.symm z := by
    ext i
    fin_cases i <;> simp
  simpa only [he,R.apply_symm_apply] using
    rotated_blocking_segment R s (R.symm z 0) (R.symm z 1) hs hv hw p hp

/-- A measurable rectangle of area s/18 inside the quadrant blocks every
segment from the origin to any point of the closed unit target disk. -/
theorem exists_blocking_rectangle (c d s : ℝ) (hunit : c^2+d^2=1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : 12 ≤ s) :
    ∃ B : Set Plane, MeasurableSet B ∧
      B ⊆ {p : Plane | 0 ≤ p 0 ∧ 0 ≤ p 1} ∧
      volume B = ENNReal.ofReal (s/18) ∧
      ∀ z ∈ B, ∀ p : Plane, dist p (!₂[s*c,s*d] : Plane) ≤ 1 →
        ∃ q ∈ segment ℝ (0 : Plane) p, dist q z < 1 := by
  let R := rotation c d hunit
  refine ⟨rotatedRectangle R s (decide (d ≤ c)),
    measurableSet_rotatedRectangle R s _,
    rotatedRectangle_subset_quadrant c d s hunit hc hd hs,
    volume_rotatedRectangle R s (by linarith) _, ?_⟩
  intro z hz p hp
  have he : R (!₂[s,0] : Plane) = (!₂[s*c,s*d] : Plane) := by
    ext i
    fin_cases i <;> simp [R,rotation,rotate,mul_comm]
  exact every_point_blocks R s hs _ hz p (he ▸ hp)

lemma rotatedRectangle_coordinate_bound (R : Plane ≃ₗᵢ[ℝ] Plane) (s : ℝ)
    (hs : 12 ≤ s) (upper : Bool) {z : Plane} (hz : z ∈ rotatedRectangle R s upper)
    (i : Fin 2) : |z i| ≤ s/3+1/3 := by
  have hb : R.symm z ∈ baseRectangle s upper := hz
  have hv : s/6 ≤ R.symm z 0 ∧ R.symm z 0 ≤ s/3 := hb.1
  have hv0 : 0 ≤ R.symm z 0 := by linarith [hv.1]
  have hw : |R.symm z 1| ≤ 1/3 := by
    cases upper
    · have h : -1/3 ≤ R.symm z 1 ∧ R.symm z 1 ≤ 0 := hb.2
      exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
    · have h : 0 ≤ R.symm z 1 ∧ R.symm z 1 ≤ 1/3 := hb.2
      exact abs_le.mpr ⟨by linarith [h.1],h.2⟩
  have hsq := EuclideanSpace.real_norm_sq_eq (R.symm z)
  simp only [Fin.sum_univ_two] at hsq
  have hn : ‖R.symm z‖ ≤ R.symm z 0 + |R.symm z 1| := by
    nlinarith [norm_nonneg (R.symm z), abs_nonneg (R.symm z 1),
      sq_abs (R.symm z 1), mul_nonneg hv0 (abs_nonneg (R.symm z 1))]
  have hzNorm : ‖z‖ ≤ s/3+1/3 := by
    rw [← R.symm.norm_map z]
    linarith [hv.2]
  have hcoord : |z i| ≤ ‖z‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  exact hcoord.trans hzNorm

/-- The same witness with an explicit finite quadrant box, ready for the void law. -/
theorem exists_blocking_rectangle_bounded (c d s : ℝ) (hunit : c^2+d^2=1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : 12 ≤ s) :
    ∃ (M : ℕ) (B : Set Plane), MeasurableSet B ∧
      (∀ z ∈ B, (0 ≤ z 0 ∧ z 0 ≤ M) ∧ (0 ≤ z 1 ∧ z 1 ≤ M)) ∧
      volume B = ENNReal.ofReal (s/18) ∧
      ∀ z ∈ B, ∀ p : Plane, dist p (!₂[s*c,s*d] : Plane) ≤ 1 →
        ∃ q ∈ segment ℝ (0 : Plane) p, dist q z < 1 := by
  let R := rotation c d hunit
  let B := rotatedRectangle R s (decide (d ≤ c))
  let M : ℕ := ⌈s/3+1/3⌉₊
  refine ⟨M,B,measurableSet_rotatedRectangle R s _,?_,
    volume_rotatedRectangle R s (by linarith) _,?_⟩
  · intro z hz
    have hq := rotatedRectangle_subset_quadrant c d s hunit hc hd hs hz
    have h0 := rotatedRectangle_coordinate_bound R s hs _ hz 0
    have h1 := rotatedRectangle_coordinate_bound R s hs _ hz 1
    have hM : s/3+1/3 ≤ (M : ℝ) := Nat.le_ceil _
    exact ⟨⟨hq.1,(le_abs_self _).trans (h0.trans hM)⟩,
      ⟨hq.2,(le_abs_self _).trans (h1.trans hM)⟩⟩
  · intro z hz p hp
    have he : R (!₂[s,0] : Plane) = (!₂[s*c,s*d] : Plane) := by
      ext i
      fin_cases i <;> simp [R,rotation,rotate,mul_comm]
    exact every_point_blocks R s hs _ hz p (he ▸ hp)

end MO334845BlockingRectangle

#print axioms MO334845BlockingRectangle.exists_blocking_rectangle_bounded
