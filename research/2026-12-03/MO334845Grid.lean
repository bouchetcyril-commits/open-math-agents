import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite-grid probability identities for the private orchard argument.
The upper bound is universal. Equality assumes that the true grid indices
form an interval, in the one-step endpoint form `hchain` below.
No geometric or Poisson assertion is assumed implicitly.
-/

namespace MO334845Grid

open Set MeasureTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : ℕ → Set Ω)

def eventUnion (n : ℕ) : Set Ω := ⋃ i ∈ Finset.range n, A i

omit [MeasurableSpace Ω] in
lemma prefix_succ (n : ℕ) : eventUnion A (n+1) = eventUnion A n ∪ A n := by
  ext x
  simp only [eventUnion, Set.mem_iUnion, Finset.mem_range, Set.mem_union]
  constructor
  · rintro ⟨i,hi,hx⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact Or.inl ⟨i,hi,hx⟩
    · exact Or.inr hx
  · rintro (⟨i,hi,hx⟩ | hx)
    · exact ⟨i,Nat.lt_succ_of_lt hi,hx⟩
    · exact ⟨n,Nat.lt_succ_self n,hx⟩

omit [MeasurableSpace Ω] in
lemma subset_prefix (n : ℕ) : A n ⊆ eventUnion A (n+1) := by
  intro x hx
  exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n),hx⟩⟩

/-- The expected number of runs of true events bounds their union probability. -/
theorem measure_prefix_add_adjacent_le (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) :
    μ.real (eventUnion A (n+1)) +
        ∑ i ∈ Finset.range n, μ.real (A i ∩ A (i+1)) ≤
      ∑ i ∈ Finset.range (n+1), μ.real (A i) := by
  induction n with
  | zero => simp [eventUnion]
  | succ n ih =>
      have hu := measureReal_union_add_inter (μ := μ)
        (s := eventUnion A (n+1)) (hA (n+1))
      have hm : μ.real (A n ∩ A (n+1)) ≤
          μ.real (eventUnion A (n+1) ∩ A (n+1)) :=
        measureReal_mono (Set.inter_subset_inter_left _ (subset_prefix A n))
      rw [prefix_succ A (n+1), Finset.sum_range_succ,
        Finset.sum_range_succ (f := fun i => μ.real (A i))]
      linarith

omit [MeasurableSpace Ω] in
lemma prefix_inter_eq
    (hchain : ∀ i j, i ≤ j → A i ∩ A (j+1) ⊆ A j) (n : ℕ) :
    eventUnion A (n+1) ∩ A (n+1) = A n ∩ A (n+1) := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx,hnext⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hi,hxi⟩ := Set.mem_iUnion.mp hi
    exact ⟨hchain i n (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) ⟨hxi,hnext⟩,hnext⟩
  · exact Set.inter_subset_inter_left _ (subset_prefix A n)

/-- Equality holds when hits cannot have a gap between a previous hit and a new hit. -/
theorem measure_prefix_add_adjacent_eq (hA : ∀ i, MeasurableSet (A i))
    (hchain : ∀ i j, i ≤ j → A i ∩ A (j+1) ⊆ A j) (n : ℕ) :
    μ.real (eventUnion A (n+1)) +
        ∑ i ∈ Finset.range n, μ.real (A i ∩ A (i+1)) =
      ∑ i ∈ Finset.range (n+1), μ.real (A i) := by
  induction n with
  | zero => simp [eventUnion]
  | succ n ih =>
      have hu := measureReal_union_add_inter (μ := μ)
        (s := eventUnion A (n+1)) (hA (n+1))
      rw [prefix_inter_eq A hchain n] at hu
      rw [prefix_succ A (n+1), Finset.sum_range_succ,
        Finset.sum_range_succ (f := fun i => μ.real (A i))]
      linarith

theorem measure_prefix_le (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) :
    μ.real (eventUnion A (n+1)) ≤
      (∑ i ∈ Finset.range (n+1), μ.real (A i)) -
        ∑ i ∈ Finset.range n, μ.real (A i ∩ A (i+1)) := by
  have h := measure_prefix_add_adjacent_le μ A hA n
  linarith

/-- Constant marginal and adjacent-intersection probabilities give the grid formula. -/
theorem constant_grid_formula (hA : ∀ i, MeasurableSet (A i))
    (hchain : ∀ i j, i ≤ j → A i ∩ A (j+1) ⊆ A j)
    (p q : ℝ) (hp : ∀ i, μ.real (A i) = p)
    (hpq : ∀ i, μ.real (A i ∩ A (i+1)) = p*q) (n : ℕ) :
    μ.real (eventUnion A (n+1)) = p * (1 + n*(1-q)) := by
  have h := measure_prefix_add_adjacent_eq μ A hA hchain n
  simp only [hp,hpq,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  simp only [Nat.cast_add,Nat.cast_one] at h
  nlinarith

/-- Every failure of adjacent cancellation is witnessed by a skipped grid event. -/
theorem adjacent_error_bounds (n : ℕ) :
    0 ≤ μ.real (eventUnion A (n+1) ∩ A (n+1)) - μ.real (A n ∩ A (n+1)) ∧
      μ.real (eventUnion A (n+1) ∩ A (n+1)) - μ.real (A n ∩ A (n+1)) ≤
        ∑ i ∈ Finset.range n, μ.real ((A i ∩ A (n+1)) \ A n) := by
  have hlo : μ.real (A n ∩ A (n+1)) ≤
      μ.real (eventUnion A (n+1) ∩ A (n+1)) :=
    measureReal_mono (Set.inter_subset_inter_left _ (subset_prefix A n))
  have hs : eventUnion A (n+1) ∩ A (n+1) ⊆
      (A n ∩ A (n+1)) ∪ ⋃ i ∈ Finset.range n, ((A i ∩ A (n+1)) \ A n) := by
    rintro x ⟨hx,hnext⟩
    by_cases hn : x ∈ A n
    · exact Or.inl ⟨hn,hnext⟩
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨hi,hxi⟩ := Set.mem_iUnion.mp hi
      have hin : i < n := by
        have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        have hne : i ≠ n := by rintro rfl; exact hn hxi
        exact lt_of_le_of_ne hle hne
      exact Or.inr (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
        ⟨Finset.mem_range.mpr hin,⟨⟨hxi,hnext⟩,hn⟩⟩⟩)
  have h₁ := measureReal_mono (μ := μ) hs
  have h₂ := measureReal_union_le (μ := μ) (A n ∩ A (n+1))
    (⋃ i ∈ Finset.range n, ((A i ∩ A (n+1)) \ A n))
  have h₃ := measureReal_biUnion_finset_le (μ := μ) (Finset.range n)
    (fun i => (A i ∩ A (n+1)) \ A n)
  constructor <;> linarith

section Limits

open Filter
open scoped Topology

variable {X : Type*} (ν : X → Measure Ω) [∀ x, IsFiniteMeasure (ν x)]
    (E : X → ℕ → Set Ω) {l : Filter X}

/-- Pointwise interval structure is unnecessary: it suffices that every hole vanishes
in probability. This applies to geometrically perturbed grids before taking their limit. -/
theorem tendsto_prefix_of_vanishing_holes
    (hE : ∀ x i, MeasurableSet (E x i)) (p q : ℕ → ℝ) (n : ℕ)
    (hp : ∀ i, i ≤ n → Tendsto (fun x => (ν x).real (E x i)) l (𝓝 (p i)))
    (hq : ∀ i, i < n → Tendsto (fun x => (ν x).real (E x i ∩ E x (i+1))) l (𝓝 (q i)))
    (hhole : ∀ i j, i < j → j < n → Tendsto
      (fun x => (ν x).real ((E x i ∩ E x (j+1)) \ E x j)) l (𝓝 0)) :
    Tendsto (fun x => (ν x).real (eventUnion (E x) (n+1))) l
      (𝓝 ((∑ i ∈ Finset.range (n+1), p i) - ∑ i ∈ Finset.range n, q i)) := by
  revert hp hq hhole
  induction n with
  | zero =>
      intro hp _ _
      simpa [eventUnion] using hp 0 (Nat.zero_le _)
  | succ n ih =>
      intro hp hq hhole
      have hprev := ih
        (fun i hi => hp i (Nat.le.step hi))
        (fun i hi => hq i (Nat.lt_succ_of_lt hi))
        (fun i j hij hj => hhole i j hij (Nat.lt_succ_of_lt hj))
      have hsum : Tendsto
          (fun x => ∑ i ∈ Finset.range n,
            (ν x).real ((E x i ∩ E x (n+1)) \ E x n)) l (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.range n)
          (fun i hi => hhole i n (Finset.mem_range.mp hi) (Nat.lt_succ_self n))
      have herr : Tendsto (fun x =>
          (ν x).real (eventUnion (E x) (n+1) ∩ E x (n+1)) -
            (ν x).real (E x n ∩ E x (n+1))) l (𝓝 0) :=
        squeeze_zero (fun x => (adjacent_error_bounds (ν x) (E x) n).1)
          (fun x => (adjacent_error_bounds (ν x) (E x) n).2) hsum
      have hlim := ((hprev.add (hp (n+1) le_rfl)).sub (hq n (Nat.lt_succ_self n))).sub herr
      convert hlim using 1
      · ext x
        rw [prefix_succ (E x) (n+1)]
        have hu := measureReal_union_add_inter (μ := ν x)
          (s := eventUnion (E x) (n+1)) (hE x (n+1))
        linarith
      · congr 1
        rw [Finset.sum_range_succ, Finset.sum_range_succ (f := q)]
        ring

/-- Equal limits for an endpoint intersection and the corresponding triple
intersection imply disappearance of the intervening hole. -/
theorem tendsto_hole_of_same_intersection_limit
    (hE : ∀ x i, MeasurableSet (E x i)) (i j : ℕ) (v : ℝ)
    (hpair : Tendsto (fun x => (ν x).real (E x i ∩ E x (j+1))) l (𝓝 v))
    (htriple : Tendsto (fun x =>
      (ν x).real ((E x i ∩ E x (j+1)) ∩ E x j)) l (𝓝 v)) :
    Tendsto (fun x => (ν x).real ((E x i ∩ E x (j+1)) \ E x j)) l (𝓝 0) := by
  have h := hpair.sub htriple
  simp only [sub_self] at h
  convert h using 1
  ext x
  have he := measureReal_sdiff_add_inter (μ := ν x)
    (s := E x i ∩ E x (j+1)) (hE x j)
  linarith

theorem tendsto_constant_grid_of_vanishing_holes
    (hE : ∀ x i, MeasurableSet (E x i)) (p q : ℝ) (n : ℕ)
    (hp : ∀ i, i ≤ n → Tendsto (fun x => (ν x).real (E x i)) l (𝓝 p))
    (hpq : ∀ i, i < n → Tendsto
      (fun x => (ν x).real (E x i ∩ E x (i+1))) l (𝓝 (p*q)))
    (hhole : ∀ i j, i < j → j < n → Tendsto
      (fun x => (ν x).real ((E x i ∩ E x (j+1)) \ E x j)) l (𝓝 0)) :
    Tendsto (fun x => (ν x).real (eventUnion (E x) (n+1))) l
      (𝓝 (p * (1+n*(1-q)))) := by
  have h := tendsto_prefix_of_vanishing_holes ν E hE (fun _ => p) (fun _ => p*q)
    n hp hpq hhole
  convert h using 1
  congr 1
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

end Limits

end MO334845Grid

#print axioms MO334845Grid.measure_prefix_le
#print axioms MO334845Grid.constant_grid_formula
#print axioms MO334845Grid.tendsto_prefix_of_vanishing_holes
#print axioms MO334845Grid.tendsto_hole_of_same_intersection_limit
#print axioms MO334845Grid.tendsto_constant_grid_of_vanishing_holes
