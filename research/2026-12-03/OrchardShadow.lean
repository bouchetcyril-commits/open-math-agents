import Mathlib

/-!
Visibilité dans un intervalle angulaire pour une famille finie d'ombres
de largeur supérieure à celle de la cible. Le résultat déterministe permet
de compter la probabilité par l'extrémité gauche et les extrémités exposées.
Question Q1 de Joseph O'Rourke, MathOverflow 334845, 3 décembre 2026.
-/
namespace OrchardShadow

open Finset Set

variable {ι : Type*} (s : Finset ι) (a b : ι → ℝ)

/-- Le rayon d'angle x évite l'intérieur de toutes les ombres. -/
def Clear (x : ℝ) : Prop := ∀ i ∈ s, ¬ (a i < x ∧ x < b i)

/-- Une extrémité droite découverte à l'intérieur de l'intervalle de visée. -/
def Exposed (L R : ℝ) (i : ι) : Prop :=
  i ∈ s ∧ L < b i ∧ b i < R ∧ Clear s a b (b i)

theorem cannot_both {L R : ℝ}
    (width : ∀ i ∈ s, R-L ≤ b i-a i) (hL : Clear s a b L)
    {i : ι} (hi : Exposed s a b L R i) : False := by
  obtain ⟨his, hLi, hiR, _⟩ := hi
  exact hL i his ⟨by linarith [width i his], hLi⟩

theorem unique_exposed {L R : ℝ}
    (width : ∀ i ∈ s, R-L ≤ b i-a i) (distinct : Set.InjOn b ↑s)
    {i j : ι} (hi : Exposed s a b L R i) (hj : Exposed s a b L R j) : i = j := by
  obtain ⟨his, hLi, hiR, clearI⟩ := hi
  obtain ⟨hjs, hLj, hjR, clearJ⟩ := hj
  apply distinct his hjs
  rcases lt_trichotomy (b i) (b j) with h | h | h
  · exact (clearI j hjs ⟨by linarith [width j hjs], h⟩).elim
  · exact h
  · exact (clearJ i his ⟨by linarith [width i his], h⟩).elim

theorem visibility_iff {L R : ℝ} (hLR : L ≤ R)
    (width : ∀ i ∈ s, R-L ≤ b i-a i) (endpoints : ∀ i ∈ s, b i ≠ R) :
    (∃ x ∈ Icc L R, Clear s a b x) ↔
      Clear s a b L ∨ ∃ i, Exposed s a b L R i := by
  classical
  constructor
  · rintro ⟨x, ⟨hLx, hxR⟩, hx⟩
    by_cases hL : Clear s a b L
    · exact Or.inl hL
    right
    change ¬ (∀ i ∈ s, ¬ (a i < L ∧ L < b i)) at hL
    push Not at hL
    obtain ⟨k, hks, hak, hkb⟩ := hL
    let active := s.filter (fun i => a i < L ∧ L < b i)
    have hka : k ∈ active := mem_filter.mpr ⟨hks, hak, hkb⟩
    have hne : (active.image b).Nonempty := ⟨b k, mem_image_of_mem b hka⟩
    obtain ⟨i, hia, hi⟩ := mem_image.mp (max'_mem _ hne)
    have ha := mem_filter.mp hia
    have hmax : ∀ j ∈ active, b j ≤ b i := by
      intro j hj
      rw [hi]
      exact le_max' _ _ (mem_image_of_mem b hj)
    have hix : b i ≤ x := by
      by_contra! h
      exact hx i ha.1 ⟨ha.2.1.trans_le hLx, h⟩
    have hiR := lt_of_le_of_ne (hix.trans hxR) (endpoints i ha.1)
    refine ⟨i, ha.1, ha.2.2, hiR, ?_⟩
    intro j hjs hj
    have hbx : b j ≤ x := by
      by_contra! h
      exact hx j hjs ⟨hj.1.trans_le hix, h⟩
    have hbR := lt_of_le_of_ne (hbx.trans hxR) (endpoints j hjs)
    have hja : j ∈ active := mem_filter.mpr ⟨hjs, by linarith [width j hjs], ha.2.2.trans hj.2⟩
    exact hj.2.not_ge (hmax j hja)
  · rintro (hL | ⟨i, _, hLi, hiR, hi⟩)
    · exact ⟨L, ⟨le_rfl, hLR⟩, hL⟩
    · exact ⟨b i, ⟨hLi.le, hiR.le⟩, hi⟩

open scoped Classical in
theorem exact_count {L R : ℝ} (hLR : L ≤ R)
    (width : ∀ i ∈ s, R-L ≤ b i-a i) (endpoints : ∀ i ∈ s, b i ≠ R)
    (distinct : Set.InjOn b ↑s) :
    (if ∃ x ∈ Icc L R, Clear s a b x then 1 else 0 : ℕ) =
      (if Clear s a b L then 1 else 0) +
        (s.filter (Exposed s a b L R)).card := by
  classical
  rw [visibility_iff s a b hLR width endpoints]
  by_cases hL : Clear s a b L
  · have empty : s.filter (Exposed s a b L R) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact cannot_both s a b width hL (mem_filter.mp hi).2
    simp [hL, empty]
  · by_cases he : ∃ i, Exposed s a b L R i
    · obtain ⟨i, hi⟩ := he
      have one : s.filter (Exposed s a b L R) = {i} := by
        ext j
        constructor
        · intro hj
          exact mem_singleton.mpr (unique_exposed s a b width distinct (mem_filter.mp hj).2 hi)
        · intro hj
          have hji := mem_singleton.mp hj
          subst j
          exact mem_filter.mpr ⟨hi.1, hi⟩
      simp [hL, show ∃ j, Exposed s a b L R j from ⟨i, hi⟩, one]
    · have empty : s.filter (Exposed s a b L R) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact he ⟨i,(mem_filter.mp hi).2⟩
      simp [hL, he, empty]

end OrchardShadow

#print axioms OrchardShadow.visibility_iff
#print axioms OrchardShadow.cannot_both
#print axioms OrchardShadow.unique_exposed
#print axioms OrchardShadow.exact_count
