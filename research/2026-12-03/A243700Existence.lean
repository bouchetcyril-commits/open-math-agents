import OMAStatements.S_oeis_a243700

/-! Existence et unicité de la suite lexicographiquement minimale de l'énoncé. -/

namespace A243700Existence

open Finset OMA.S_oeis_a243700

private def oddSeq (n : ℕ) := 2 * n - 1

private theorem sum_oddSeq (m : ℕ) : ∑ k ∈ Icc 1 m, oddSeq k = m * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show Icc 1 (m + 1) = insert (m+1) (Icc 1 m) by
      ext k
      simp only [mem_Icc, mem_insert]
      omega, sum_insert (by simp), ih]
    have h : oddSeq (m + 1) = 2 * m + 1 := by unfold oddSeq; omega
    rw [h]
    ring

private theorem oddValid : IsValidA243700 oddSeq := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro n hn
    unfold oddSeq
    omega
  · intro m n hm hn he
    unfold oddSeq at he
    omega
  · intro n _
    rw [sum_oddSeq]
    exact dvd_mul_right _ _

private abbrev Valid := {f : ℕ → ℕ // IsValidA243700 f}

private def possible (n : ℕ) (f : Valid) (v : ℕ) : Prop :=
  ∃ g : Valid, (∀ i < n, g.val i = f.val i) ∧ g.val n = v

private theorem feasible (n : ℕ) (f : Valid) : ∃ v, possible n f v :=
  ⟨f.val n, f, fun _ _ => rfl, rfl⟩

private noncomputable def advance (n : ℕ) (f : Valid) : Valid := by
  classical
  exact Classical.choose (Nat.find_spec (feasible n f))

private theorem advance_agrees (n : ℕ) (f : Valid) :
    ∀ i < n, (advance n f).val i = f.val i := by
  classical
  exact (Classical.choose_spec (Nat.find_spec (feasible n f))).1

private theorem advance_min (n : ℕ) (f g : Valid) (h : ∀ i < n, g.val i = f.val i) :
    (advance n f).val n ≤ g.val n := by
  classical
  have he : (advance n f).val n = Nat.find (feasible n f) :=
    (Classical.choose_spec (Nat.find_spec (feasible n f))).2
  rw [he]
  exact Nat.find_min' (feasible n f) (show possible n f (g.val n) from ⟨g, h, rfl⟩)

private noncomputable def stage : ℕ → Valid
  | 0 => ⟨oddSeq, oddValid⟩
  | n+1 => advance n (stage n)

private noncomputable def leastSeq (n : ℕ) : ℕ := (stage (n+1)).val n

private theorem stable (i j : ℕ) : i < j → (stage j).val i = leastSeq i := by
  induction j with
  | zero => omega
  | succ j ih =>
    intro hij
    by_cases h : i < j
    · exact (advance_agrees j (stage j) i h).trans (ih h)
    · have he : i = j := by omega
      subst i
      rfl

private theorem leastValid : IsValidA243700 leastSeq := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (stage 1).property.1
  · exact (stage 2).property.2.1
  · intro n hn
    exact (stage (n+1)).property.2.2.1 n hn
  · intro m n hm hn he
    let M := max m n + 1
    have hm' : m < M := by dsimp [M]; omega
    have hn' : n < M := by dsimp [M]; omega
    exact (stage M).property.2.2.2.1 m n hm hn
      ((stable m M hm').trans (he.trans (stable n M hn').symm))
  · intro n hn
    let M := max n (leastSeq n) + 1
    have hnm : n < M := by dsimp [M]; omega
    have hvm : leastSeq n < M := by dsimp [M]; omega
    have hd := (stage M).property.2.2.2.2 n hn
    rw [stable n M hnm] at hd
    convert hd using 1
    apply Finset.sum_congr rfl
    intro k hk
    exact (stable k M (lt_of_le_of_lt (mem_Icc.mp hk).2 hvm)).symm

private theorem leastIsA : IsA243700 leastSeq := by
  classical
  refine ⟨leastValid, ?_⟩
  intro b hb
  by_cases he : leastSeq = b
  · exact Or.inl he
  · right
    have hex : ∃ i, leastSeq i ≠ b i := Function.ne_iff.mp he
    let n := Nat.find hex
    have neq : leastSeq n ≠ b n := Nat.find_spec hex
    have before : ∀ i < n, leastSeq i = b i := by
      intro i hi
      exact Classical.byContradiction (Nat.find_min hex hi)
    have hn : 1 ≤ n := by
      by_contra h
      have hzero : n = 0 := by omega
      exact neq (by rw [hzero, leastValid.1, hb.1])
    refine ⟨n, hn, fun i _ hi => before i hi, lt_of_le_of_ne ?_ neq⟩
    exact advance_min n (stage n) ⟨b, hb⟩ (fun i hi =>
      (before i hi).symm.trans (stable i n hi).symm)

theorem existsUnique_sequence : ∃! a, IsA243700 a := by
  refine ⟨leastSeq, leastIsA, ?_⟩
  intro b hb
  rcases hb.2 leastSeq leastValid with he | ⟨i, hi, hbi, hlt⟩
  · exact he
  rcases leastIsA.2 b hb.1 with he | ⟨j, hj, hbj, hgt⟩
  · exact he.symm
  rcases lt_trichotomy i j with hij | he | hji
  · have := hbj i hi hij
    omega
  · subst j
    omega
  · have := hbi j hj hji
    omega

end A243700Existence

#print axioms A243700Existence.existsUnique_sequence
