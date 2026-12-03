import OMAStatements.S_oeis_a243700

/-!
Source : https://oeis.org/A243700
Énoncé Lean repris sans modification de @Dugongue.
Réduction dérivée de `reductions/oeis-a243700.R1.lean` par @perturbedmuffin :
ses calculs de quotients, de limites décalées et de résidus sont conservés.

Nous retirons son ancienne H2 en la démontrant à partir de la moyenne H1.
La minimalité lexicographique fournit un compétiteur global explicite ; un
stock fini et un potentiel naturel excluent ensuite deux mauvais indices
successifs à partir d'un certain rang. Les trois hypothèses restantes sont
l'ancienne H1, l'ancienne H3 et l'ancienne H4. Ceci est une réduction
conditionnelle de la conjecture racine, pas une preuve de cette conjecture.
-/

namespace A243700Greedy

open OMA.S_oeis_a243700

/-- At an index not already used as a value, every fresh larger value is
an admissible competitor for the lexicographically least valid sequence. -/
lemma le_of_fresh_large {a : ℕ → ℕ} (ha : IsA243700 a) {n t : ℕ}
    (hn : 2 ≤ n)
    (hnfree : ∀ k, 1 ≤ k → k < n → a k ≠ n)
    (ht : n < t)
    (htfree : ∀ k, 1 ≤ k → k < n → a k ≠ t) :
    a n ≤ t := by
  classical
  rcases ha.1 with ⟨ha0, ha1, hapos, hainj, hadiv⟩
  let c : ℕ → ℕ := fun k => if k < n then a k else t
  let S : ℕ := ∑ k ∈ Finset.Icc 1 n, c k
  let D : ℕ := S + 1
  let b : ℕ → ℕ := fun k =>
    if k ≤ n then c k else
    if k = n + 1 then n * D + 1 else (2 * k - n - 1) * D
  have hD : D = S + 1 := rfl
  have hDpos : 0 < D := by omega
  have hcpos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ c k := by
    dsimp [c]
    split
    · exact hapos k hk
    · omega
  have hcS {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : c k ≤ S := by
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (c j))
      (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)
  have htS : t ≤ S := by
    simpa [c] using hcS (k := n) (by omega) le_rfl
  have hnS : n < S := ht.trans_le htS
  have hbsmall {k : ℕ} (hk : k ≤ n) : b k = c k := by simp [b, hk]
  have hback {k : ℕ} (hk : k < n) : b k = a k := by
    simp [b, hk.le, c, hk]
  have hbnt : b n = t := by simp [b, c]
  have hbfirst : b (n + 1) = n * D + 1 := by simp [b]
  have hbnext {k : ℕ} (hk : n + 1 < k) : b k = (2 * k - n - 1) * D := by
    simp [b, show ¬k ≤ n by omega, show k ≠ n + 1 by omega]
  have hblarge {k : ℕ} (hk : n < k) : S < b k := by
    by_cases hfirst : k = n + 1
    · rw [hfirst, hbfirst]
      have hmul := Nat.mul_le_mul_right D (show 1 ≤ n by omega)
      simp only [one_mul] at hmul
      omega
    · rw [hbnext (by omega)]
      have hcoeff : 1 ≤ 2 * k - n - 1 := by omega
      have hmul := Nat.mul_le_mul_right D hcoeff
      simp only [one_mul] at hmul
      omega
  have hbtail {i j : ℕ} (hi : n < i) (hij : i < j) : b i < b j := by
    by_cases hfirst : i = n + 1
    · rw [hfirst, hbfirst, hbnext (by omega)]
      have hcoeff : n + 3 ≤ 2 * j - n - 1 := by omega
      have hmul := Nat.mul_le_mul_right D hcoeff
      nlinarith
    · rw [hbnext (by omega), hbnext (by omega)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hDpos
  have hcinj {i j : ℕ} (hi1 : 1 ≤ i) (hj1 : 1 ≤ j)
      (hi : i ≤ n) (hj : j ≤ n) (heq : c i = c j) : i = j := by
    by_cases hil : i < n
    · by_cases hjl : j < n
      · exact hainj i j hi1 hj1 (by simpa [c, hil, hjl] using heq)
      · have hjn : j = n := by omega
        subst j
        exact False.elim (htfree i hi1 hil (by simpa [c, hil] using heq))
    · have hin : i = n := by omega
      subst i
      by_cases hjl : j < n
      · exact False.elim (htfree j hj1 hjl (by simpa [c, hjl] using heq.symm))
      · omega
  have hbpos (k : ℕ) (hk : 1 ≤ k) : 1 ≤ b k := by
    by_cases hkn : k ≤ n
    · rw [hbsmall hkn]
      exact hcpos hk
    · have := hblarge (show n < k by omega)
      omega
  have hbinj (i j : ℕ) (hi1 : 1 ≤ i) (hj1 : 1 ≤ j)
      (heq : b i = b j) : i = j := by
    by_cases hi : i ≤ n
    · by_cases hj : j ≤ n
      · exact hcinj hi1 hj1 hi hj (by simpa only [hbsmall hi, hbsmall hj] using heq)
      · have his := hcS hi1 hi
        have hjs := hblarge (show n < j by omega)
        rw [hbsmall hi] at heq
        omega
    · by_cases hj : j ≤ n
      · have hjs := hcS hj1 hj
        have his := hblarge (show n < i by omega)
        rw [hbsmall hj] at heq
        omega
      · rcases lt_trichotomy i j with hij | hij | hij
        · have := hbtail (show n < i by omega) hij
          omega
        · exact hij
        · have := hbtail (show n < j by omega) hij
          omega
  have hprefix : (∑ k ∈ Finset.Icc 1 n, b k) = S := by
    apply Finset.sum_congr rfl
    intro k hk
    exact hbsmall (Finset.mem_Icc.mp hk).2
  have hsum : ∀ j, n + 1 ≤ j →
      (∑ k ∈ Finset.Icc 1 j, b k) = j * (j - n) * D := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), hprefix, hbfirst]
        rw [show n + 1 - n = 1 by omega]
        dsimp [D]
        ring
    | succ j hj ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1), ih, hbnext (by omega)]
        rw [show j + 1 - n = (j - n) + 1 by omega,
          show 2 * (j + 1) - n - 1 = j + (j - n) + 1 by omega]
        ring
  have hdivtail (j : ℕ) (hj : n < j) : j ∣ ∑ k ∈ Finset.Icc 1 j, b k := by
    rw [hsum j (by omega)]
    exact ⟨(j - n) * D, by ring⟩
  have hbvalid : IsValidA243700 b := by
    refine ⟨?_, ?_, hbpos, hbinj, ?_⟩
    · rw [hback (by omega : 0 < n)]
      exact ha0
    · rw [hback (by omega : 1 < n)]
      exact ha1
    · intro k hk
      by_cases hlarge : n < b k
      · exact hdivtail (b k) hlarge
      · have hkn : k ≤ n := by
          by_contra h
          have := hblarge (show n < k by omega)
          omega
        have hklt : k < n := by
          by_contra h
          have he : k = n := by omega
          rw [he, hbnt] at hlarge
          exact hlarge ht
        have haklt : a k < n := by
          rw [hback hklt] at hlarge
          have := hnfree k hk hklt
          omega
        have heq : (∑ j ∈ Finset.Icc 1 (a k), b j) =
            ∑ j ∈ Finset.Icc 1 (a k), a j := by
          apply Finset.sum_congr rfl
          intro j hj
          exact hback (lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 haklt)
        rw [hback hklt, heq]
        exact hadiv k hk
  by_contra hnot
  have hta : t < a n := by omega
  rcases ha.2 b hbvalid with heq | ⟨m, hm, hprev, hlt⟩
  · have := congrFun heq n
    rw [hbnt] at this
    omega
  · by_cases hmn : m < n
    · rw [hback hmn] at hlt
      exact (lt_irrefl _ hlt)
    · by_cases he : m = n
      · subst m
        rw [hbnt] at hlt
        omega
      · have heq := hprev n (by omega) (by omega)
        rw [hbnt] at heq
        omega

end A243700Greedy

namespace A243700Counting

open Filter

/-- A finite stock, with entries charged to a departure either now or on the preceding
bad day, cannot support infinitely many successive pairs of bad days. -/
lemma eventually_no_adjacent_bad
    (stock birth death : ℕ → ℕ) (bad : ℕ → Prop) (N : ℕ)
    (hbalance : ∀ n, N ≤ n →
      stock (n + 1) + death (n + 1) = stock n + birth (n + 1))
    (hbirth : ∀ n, N ≤ n → birth (n + 1) ≤ 1)
    (hbad : ∀ n, N ≤ n → bad (n + 1) → birth (n + 1) = 0)
    (hprev : ∀ n, N ≤ n → birth (n + 1) = 1 → death (n + 1) = 0 →
      bad n ∧ death n = 1)
    (hpair : ∀ n, N ≤ n → bad n → bad (n + 1) → death n = 1) :
    ∀ᶠ n : ℕ in atTop, ¬ (bad n ∧ bad (n + 1)) := by
  classical
  let P (n : ℕ) : ℕ := stock n + if bad n then death n else 0
  have hle (n : ℕ) (hn : N ≤ n) : P (n + 1) ≤ P n := by
    have hbal := hbalance n hn
    have hb := hbirth n hn
    dsimp [P]
    by_cases hnext : bad (n + 1)
    · have hb0 := hbad n hn hnext
      simp only [if_pos hnext]
      split_ifs <;> omega
    · simp only [if_neg hnext, add_zero]
      by_cases hbd : birth (n + 1) ≤ death (n + 1)
      · split_ifs <;> omega
      · have hb1 : birth (n + 1) = 1 := by omega
        have hd0 : death (n + 1) = 0 := by omega
        obtain ⟨hcur, hd1⟩ := hprev n hn hb1 hd0
        simp only [if_pos hcur]
        omega
  have hstrict (n : ℕ) (hn : N ≤ n) (hcur : bad n) (hnext : bad (n + 1)) :
      P (n + 1) < P n := by
    have hbal := hbalance n hn
    have hb0 := hbad n hn hnext
    have hd1 := hpair n hn hcur hnext
    dsimp [P]
    rw [if_pos hcur, if_pos hnext]
    omega
  have hanti : AntitoneOn P (Set.Ici N) := antitoneOn_nat_Ici_of_succ_le hle
  have hex : ∃ v : ℕ, ∃ n : ℕ, N ≤ n ∧ P n = v := ⟨P N, N, le_rfl, rfl⟩
  obtain ⟨k, hk, hmin⟩ := Nat.find_spec hex
  refine eventually_atTop.2 ⟨k, ?_⟩
  intro n hkn hpairn
  have hn : N ≤ n := hk.trans hkn
  have hlow : P k ≤ P (n + 1) := by
    rw [hmin]
    exact Nat.find_min' hex ⟨n + 1, by omega, rfl⟩
  have hupp : P n ≤ P k := hanti hk hn hkn
  exact (not_lt_of_ge (hupp.trans hlow)) (hstrict n hn hpairn.1 hpairn.2)

end A243700Counting

namespace OMA.R_oeis_a243700_R2

open OMA.S_oeis_a243700 Filter
open scoped Topology

private theorem sum_step (a : ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 (n+1), a k) = (∑ k ∈ Finset.Icc 1 n, a k) + a (n+1) := by
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1)]

private theorem quotient_one (a : ℕ → ℕ) {n : ℕ} (hn : 2 < n)
    (h : n ∣ ∑ k ∈ Finset.Icc 1 n, a k)
    (hprev : n-1 ∣ ∑ k ∈ Finset.Icc 1 (n-1), a k) :
    ∃ z : ℤ, (a n : ℝ)/n =
      ((∑ k ∈ Finset.Icc 1 (n-1), a k : ℕ) : ℝ)/((n-1 : ℕ) : ℝ)/n + z := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := hprev
  have hStep := sum_step a (n-1)
  rw [show n-1+1 = n by omega, hu, hv] at hStep
  have he : (n : ℝ)*u = ((n-1 : ℕ) : ℝ)*v + a n := by exact_mod_cast hStep
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : ((n-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n-1 ≠ 0 by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at he
  have hmean : ((∑ k ∈ Finset.Icc 1 (n-1), a k : ℕ) : ℝ)/((n-1 : ℕ) : ℝ) = v := by
    rw [hv, Nat.cast_mul, mul_div_cancel_left₀ _ hn1]
  refine ⟨(u : ℤ)-v, ?_⟩
  rw [hmean]
  push_cast
  field_simp
  linarith

private theorem quotient_two (a : ℕ → ℕ) {n : ℕ} (hn : 2 < n)
    (h : n ∣ ∑ k ∈ Finset.Icc 1 n, a k)
    (hprev : n-2 ∣ ∑ k ∈ Finset.Icc 1 (n-2), a k) :
    ∃ z : ℤ, (a n : ℝ)/n =
      (2*(((∑ k ∈ Finset.Icc 1 (n-2), a k : ℕ) : ℝ)/((n-2 : ℕ) : ℝ)/n)
        - (a (n-1) : ℝ)/n) + z := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := hprev
  have hStep₁ := sum_step a (n-1)
  have hStep₂ := sum_step a (n-2)
  rw [show n-2+1 = n-1 by omega] at hStep₂
  rw [show n-1+1 = n by omega, hStep₂, hu, hv] at hStep₁
  have he : (n : ℝ)*u = (((n-2 : ℕ) : ℝ)*v + a (n-1)) + a n := by
    exact_mod_cast hStep₁
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn2 : ((n-2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n-2 ≠ 0 by omega)
  rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] at he
  have hmean : ((∑ k ∈ Finset.Icc 1 (n-2), a k : ℕ) : ℝ)/((n-2 : ℕ) : ℝ) = v := by
    rw [hv, Nat.cast_mul, mul_div_cancel_left₀ _ hn2]
  refine ⟨(u : ℤ)-v, ?_⟩
  rw [hmean]
  push_cast
  field_simp
  linarith

private lemma shiftScale_tendsto (d : ℕ) :
    Tendsto (fun n : ℕ => ((n - d : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have hsmall : Tendsto (fun n : ℕ => (d : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hscale : Tendsto (fun n : ℕ => 1 - (d : ℝ) / n) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hsmall
  refine hscale.congr' ?_
  filter_upwards [eventually_gt_atTop d] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Nat.cast_sub hn.le]
  field_simp

theorem shiftedMean {S : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n : ℕ => S n / (n : ℝ)^2) atTop (𝓝 c)) (d : ℕ) :
    Tendsto (fun n : ℕ => S (n - d) / (((n - d : ℕ) : ℝ) * n)) atTop (𝓝 c) := by
  have hshift := h.comp (tendsto_sub_atTop_nat d)
  have hprod : Tendsto
      (fun n : ℕ => (S (n - d) / ((n - d : ℕ) : ℝ)^2) * (((n - d : ℕ) : ℝ) / n))
      atTop (𝓝 c) := by
    simpa only [Function.comp_apply, mul_one] using hshift.mul (shiftScale_tendsto d)
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop d] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hd' : ((n - d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - d ≠ 0)
  field_simp

theorem shiftedExceptionalRatios {a : ℕ → ℕ} {Bad : ℕ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      Bad n → |(a n : ℝ) / n - 1| < ε)
    (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Bad (n - d) → |(a (n - d) : ℝ) / n - 1| < ε := by
  have hhalf : 0 < ε / 2 := by positivity
  have hrat := (tendsto_sub_atTop_nat d).eventually (h _ hhalf)
  have hclose : ∀ᶠ n : ℕ in atTop, |((n - d : ℕ) : ℝ) / n - 1| < ε / 2 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (shiftScale_tendsto d)) _ hhalf
  filter_upwards [hrat, hclose, eventually_gt_atTop d] with n hn hc hnd hBad
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hd' : ((n - d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - d ≠ 0)
  let scale : ℝ := ((n - d : ℕ) : ℝ) / n
  let ratio : ℝ := (a (n - d) : ℝ) / ((n - d : ℕ) : ℝ)
  have hfactor : (a (n - d) : ℝ) / n = ratio * scale := by
    dsimp [ratio, scale]
    field_simp
  have hscale : |scale| ≤ 1 := by
    have hnonneg : 0 ≤ scale := by dsimp [scale]; positivity
    rw [abs_of_nonneg hnonneg]
    apply div_le_one_of_le₀
    · exact_mod_cast Nat.sub_le n d
    · positivity
  have hrat' : |ratio - 1| < ε / 2 := hn hBad
  have hc' : |scale - 1| < ε / 2 := hc
  rw [hfactor, show ratio * scale - 1 = (ratio - 1) * scale + (scale - 1) by ring]
  calc
    |(ratio - 1) * scale + (scale - 1)| ≤ |ratio - 1| * |scale| + |scale - 1| := by
      rw [← abs_mul]
      exact abs_add_le _ _
    _ ≤ |ratio - 1| + |scale - 1| :=
      add_le_add (mul_le_of_le_one_right (abs_nonneg _) hscale) le_rfl
    _ < ε := by linarith

private theorem sqrt_three_bounds : (17 / 10 : ℝ) < Real.sqrt 3 ∧
    Real.sqrt 3 < (18 / 10 : ℝ) := by
  have square := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  constructor
  · by_contra! h
    have nonneg : 0 ≤ (17 / 10 - Real.sqrt 3) * (17 / 10 + Real.sqrt 3) :=
      mul_nonneg (sub_nonneg.mpr h) (by positivity)
    nlinarith
  · by_contra! h
    have nonneg : 0 ≤ (Real.sqrt 3 - 18 / 10) * (Real.sqrt 3 + 18 / 10) :=
      mul_nonneg (sub_nonneg.mpr h) (by positivity)
    nlinarith

theorem lattice_near_c {eps base x : ℝ} {z : ℤ}
    (close : |base - (Real.sqrt 3 / 6 + 1 / 2)| < min eps (1 / 100)) (eq : x = base + (z : ℝ))
    (lower : 9 / 10 ≤ x) (upper : x ≤ 37 / 10) : z = 1 ∨ z = 2 := by
  have hb := abs_lt.mp (close.trans_le (min_le_right _ _))
  have hs := sqrt_three_bounds
  have pos : (0 : ℝ) < z := by linarith [hs.2, hb.2]
  have bound : (z : ℝ) < 3 := by linarith [hs.1, hb.1]
  have posInt : (0 : ℤ) < z := by exact_mod_cast pos
  have boundInt : z < 3 := by exact_mod_cast bound
  omega

theorem lattice_near_two_c_sub_one {eps base x : ℝ} {z : ℤ}
    (close : |base - (2 * (Real.sqrt 3 / 6 + 1 / 2) - 1)| < min eps (1 / 100)) (eq : x = base + (z : ℝ))
    (lower : 9 / 10 ≤ x) (upper : x ≤ 37 / 10) : z = 1 ∨ z = 2 ∨ z = 3 := by
  have hb := abs_lt.mp (close.trans_le (min_le_right _ _))
  have hs := sqrt_three_bounds
  have pos : (0 : ℝ) < z := by linarith [hs.2, hb.2]
  have bound : (z : ℝ) < 4 := by linarith [hs.1, hb.1]
  have posInt : (0 : ℤ) < z := by exact_mod_cast pos
  have boundInt : z < 4 := by exact_mod_cast bound
  omega

open Finset

private theorem no_adjacent_of_mean
    (h :
    ∀ a : ℕ → ℕ, IsA243700 a →
        Tendsto (fun n : ℕ => ((∑ k ∈ Finset.Icc 1 n, a k : ℕ) : ℝ)/(n : ℝ)^2)
          atTop (𝓝 (Real.sqrt 3 / 6 + 1 / 2))) :
  ∀ a : ℕ → ℕ, IsA243700 a → ∀ᶠ n : ℕ in atTop,
      (n-1 ∣ ∑ k ∈ Finset.Icc 1 (n-1), a k) ∨
      (n-2 ∣ ∑ k ∈ Finset.Icc 1 (n-2), a k) := by
  classical
  let psum (a : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ Icc 1 n, a k

  let seen (a : ℕ → ℕ) (n : ℕ) : Finset ℕ := (Icc 1 n).image a

  let good (a : ℕ → ℕ) (n : ℕ) : Prop := n ∣ psum a n

  let stock (a : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
    ((Icc 1 n).filter (fun k => k ∣ psum a k)) \ seen a n

  have mem_seen {a : ℕ → ℕ} {n t : ℕ} :
      t ∈ seen a n ↔ ∃ k, 1 ≤ k ∧ k ≤ n ∧ a k = t := by
    simp [seen, and_assoc, and_comm]

  have mem_stock {a : ℕ → ℕ} {n t : ℕ} :
      t ∈ stock a n ↔ 1 ≤ t ∧ t ≤ n ∧ good a t ∧ t ∉ seen a n := by
    simp [stock, good, and_assoc]

  have seen_succ (a : ℕ → ℕ) (n : ℕ) :
      seen a (n+1) = insert (a (n+1)) (seen a n) := by
    ext t
    simp only [mem_insert, mem_seen]
    constructor
    · rintro ⟨k, hk, hkn, rfl⟩
      by_cases h : k = n+1
      · exact Or.inl (congrArg a h)
      · exact Or.inr ⟨k, hk, by omega, rfl⟩
    · rintro (rfl | ⟨k, hk, hkn, rfl⟩)
      · exact ⟨n+1, by omega, le_rfl, rfl⟩
      · exact ⟨k, hk, by omega, rfl⟩

  let entry (a : ℕ → ℕ) (n : ℕ) : Prop := good a n ∧ n ∉ seen a n

  have stock_change (a : ℕ → ℕ) (n : ℕ) [Decidable (entry a (n+1))] :
      stock a (n+1) =
        if entry a (n+1) then insert (n+1) ((stock a n).erase (a (n+1)))
        else (stock a n).erase (a (n+1)) := by
    classical
    by_cases he : entry a (n+1) <;> simp only [he, if_true, if_false] <;> ext t
    all_goals
      by_cases ht : t = n+1
      · subst t
        simp only [entry, mem_stock, mem_insert, mem_erase, seen_succ] at *
        grind
      · simp only [mem_stock, mem_insert, mem_erase, seen_succ] at *
        grind

  have stock_balance {a : ℕ → ℕ}
      (pos : ∀ k ≥ 1, 1 ≤ a k)
      (inj : ∀ i j, 1 ≤ i → 1 ≤ j → a i = a j → i = j)
      (values_good : ∀ k ≥ 1, good a (a k)) (n : ℕ) :
      (stock a (n+1)).card + (if a (n+1) < n+1 then 1 else 0) =
        (stock a n).card + (if @decide (entry a (n+1)) (Classical.propDecidable _) then 1 else 0) := by
    classical
    have hx : a (n+1) ∉ seen a n := by
      rw [mem_seen]
      rintro ⟨k, hk, hkn, h⟩
      have := inj k (n+1) hk (by omega) h
      omega
    have hmem : a (n+1) ∈ stock a n ↔ a (n+1) < n+1 := by
      rw [mem_stock]
      have := pos (n+1) (by omega)
      have := values_good (n+1) (by omega)
      grind
    have hnew : n+1 ∉ (stock a n).erase (a (n+1)) := by
      intro h
      have hh := (mem_stock.mp (mem_of_mem_erase h)).2.1
      omega
    have herase : ((stock a n).erase (a (n+1))).card + (if a (n+1)<n+1 then 1 else 0) = (stock a n).card := by
      by_cases hd : a (n+1)<n+1
      · simp only [if_pos hd, card_erase_of_mem (hmem.mpr hd)]
        have := card_pos.mpr ⟨_, hmem.mpr hd⟩
        omega
      · rw [erase_eq_of_notMem (hmem.not.mpr hd)]
        simp [hd]
    rw [stock_change]
    by_cases he : entry a (n+1)
    · simp only [decide_eq_true_eq, if_pos he, card_insert_of_notMem hnew]
      omega
    · simpa [he] using herase

  have prev_exit {a : ℕ → ℕ}
      (values_good : ∀ k ≥ 1, good a (a k))
      (greedy : ∀ {i t}, 2 ≤ i → i ∉ seen a (i-1) → i < t → t ∉ seen a (i-1) → a i ≤ t)
      {n : ℕ} (hn : 2 ≤ n) (hb : ¬good a n) (hf : n+1 ∉ seen a (n+1)) :
      a n < n := by
    have hfree : n ∉ seen a (n-1) := by
      rw [mem_seen]
      rintro ⟨k, hk, _, rfl⟩
      exact hb (values_good k hk)
    have hex : n+1 ∉ seen a (n-1) := by
      intro h
      obtain ⟨k, hk, hkn, h⟩ := mem_seen.mp h
      exact hf (mem_seen.mpr ⟨k, hk, by omega, h⟩)
    have hle := greedy hn hfree (Nat.lt_succ_self n) hex
    have hne : a n ≠ n := fun h => hb (h ▸ values_good n (by omega))
    have hne' : a n ≠ n+1 := fun h => hf (mem_seen.mpr ⟨n, by omega, by omega, h⟩)
    omega

  have prior_good_rules_out_entry {a : ℕ → ℕ}
      (pos : ∀ k ≥ 1, 1 ≤ a k)
      (inj : ∀ i j, 1 ≤ i → 1 ≤ j → a i = a j → i = j)
      (first : a 1 = 1)
      (greedy : ∀ {i t}, 2 ≤ i → i ∉ seen a (i-1) → i < t → t ∉ seen a (i-1) → a i ≤ t)
      {n : ℕ} (hn : 2 ≤ n) (hbound : psum a n < (n+1)*n)
      (hp : good a n) (he : entry a (n+1)) (hlarge : n+1 ≤ a (n+1)) : False := by
    classical
    obtain ⟨q, hq⟩ := hp
    have hfree := he.2
    rw [seen_succ, mem_insert] at hfree
    have hfree' : n+1 ∉ seen a n := fun h => hfree (Or.inr h)
    have hsum : psum a (n+1) = psum a n + a (n+1) := by
      exact sum_Icc_succ_top (by omega) _
    have hqsmall : q < n+1 := by
      by_contra! h
      have h' := Nat.mul_le_mul_left n h
      rw [hq] at hbound
      nlinarith
    have hinj : Set.InjOn a (Icc 1 n : Finset ℕ) := by
      intro i hi j hj hij
      exact inj i j (mem_Icc.mp hi).1 (mem_Icc.mp hj).1 hij
    have card : (seen a n).card = n := by
      change ((Icc 1 n).image a).card = n
      rw [card_image_of_injOn hinj, Nat.card_Icc]
      omega
    have parts : (∑ z ∈ seen a n, (z-1)) + n = psum a n := by
      calc
        _ = ∑ z ∈ seen a n, ((z-1)+1) := by simp [sum_add_distrib, card]
        _ = ∑ z ∈ seen a n, z := by
          apply sum_congr rfl
          intro z hz
          obtain ⟨k, hk, _, rfl⟩ := mem_seen.mp hz
          have := pos k hk
          omega
        _ = _ := sum_image hinj
    have two : a 2 ∈ seen a n := mem_seen.mpr ⟨2, by omega, hn, rfl⟩
    have htwo : 1 < a 2 := by
      have h := pos 2 (by omega)
      by_contra! hs
      have eq : a 2 = a 1 := by omega
      have := inj 2 1 (by omega) (by omega) eq
      omega
    have singles : a 2-1 ≤ ∑ z ∈ seen a n, (z-1) :=
      single_le_sum (fun z _ => Nat.zero_le (z-1)) two
    have qtwo : 2 ≤ q := by
      by_contra! h
      have qcases : q=0 ∨ q=1 := by omega
      rcases qcases with rfl | rfl <;> simp at hq <;> omega
    have xupper : a (n+1) < (n+1)+q := by
      by_contra! hbig
      have included : Ioo (n+1) (n+1+q) ⊆ seen a n := by
        intro z hz
        by_contra hmissing
        have h := greedy (i:=n+1) (t:=z) (by omega) (by simpa using hfree')
          (mem_Ioo.mp hz).1 (by simpa using hmissing)
        have := (mem_Ioo.mp hz).2
        omega
      have lower : (∑ _z ∈ Ioo (n+1) (n+1+q), (n+1)) ≤ ∑ z ∈ seen a n, (z-1) := by
        calc
          _ ≤ ∑ z ∈ Ioo (n+1) (n+1+q), (z-1) := sum_le_sum (by
            intro z hz
            have := (mem_Ioo.mp hz).1
            omega)
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg included (by intros; omega)
      have count : (Ioo (n+1) (n+1+q)).card = q-1 := by rw [Nat.card_Ioo]; omega
      simp only [sum_const, nsmul_eq_mul, count] at lower
      have qq : q-1+1=q := by omega
      rw [hq] at parts
      have hnumbers : (q-1)*(n+1) ≤ ∑ z ∈ seen a n, (z-1) := lower
      generalize hsub : q-1 = u at hnumbers
      have hs : q = u+1 := by omega
      have hu : 1 ≤ u := by omega
      rw [hs] at parts
      nlinarith only [hnumbers, parts, hu]
    obtain ⟨z, hz⟩ := he.1
    rw [hsum, hq] at hz
    have zl : q < z := by
      by_contra! h
      have h' := Nat.mul_le_mul_left (n+1) h
      nlinarith
    have zu : z < q+1 := by
      by_contra! h
      have h' := Nat.mul_le_mul_left (n+1) h
      nlinarith
    omega

  have conditional_no_adjacent{a : ℕ → ℕ} (ha : IsA243700 a)
      {N : ℕ} (hN : 2 ≤ N) (upper : ∀ n ≥ N, psum a n < (n+1)*n) :
      ∀ᶠ n in atTop, ¬ (¬good a n ∧ ¬good a (n+1)) := by
    classical
    obtain ⟨_, first, pos, inj, vg⟩ := ha.1
    have valgood : ∀ k ≥ 1, good a (a k) := vg
    have greedy {i t : ℕ} (hi : 2 ≤ i) (hfree : i ∉ seen a (i-1)) (hti : i<t)
        (htfree : t ∉ seen a (i-1)) : a i ≤ t := by
      refine A243700Greedy.le_of_fresh_large ha hi ?_ hti ?_
      · intro k hk hki eq
        exact hfree (mem_seen.mpr ⟨k, hk, by omega, eq⟩)
      · intro k hk hki eq
        exact htfree (mem_seen.mpr ⟨k, hk, by omega, eq⟩)
    let birth (n : ℕ) : ℕ := if entry a n then 1 else 0
    let death (n : ℕ) : ℕ := if a n < n then 1 else 0
    apply A243700Counting.eventually_no_adjacent_bad
      (fun n => (stock a n).card) birth death (fun n => ¬good a n) N
    · intro n hn
      simpa [birth, death] using stock_balance pos inj valgood n
    · intro n _
      dsimp [birth]
      split <;> omega
    · intro n _ hb
      have he : ¬entry a (n+1) := fun h => hb h.1
      simp [birth, he]
    · intro n hn hb hd
      have he : entry a (n+1) := by simpa [birth] using hb
      have hl : n+1 ≤ a (n+1) := by simpa [death] using hd
      have hbad : ¬good a n := fun hp =>
        prior_good_rules_out_entry pos inj first greedy (by omega) (upper n hn) hp he hl
      have hx := prev_exit valgood greedy (by omega : 2 ≤ n) hbad he.2
      exact ⟨hbad, by simp [death, hx]⟩
    · intro n hn hp hb
      have hf : n+1 ∉ seen a (n+1) := by
        intro h
        obtain ⟨j,hj,_,hj'⟩ := mem_seen.mp h
        exact hb (hj' ▸ valgood j hj)
      have hx := prev_exit valgood greedy (by omega : 2 ≤ n) hp hf
      simp [death, hx]

  intro a ha
  have hc : Real.sqrt 3 / 6 + 1 / 2 < 1 := by
    have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    nlinarith
  have hlim := h a ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hlim.eventually_lt_const hc)
  have bounds (n : ℕ) (hn : max 2 N ≤ n) : psum a n < (n+1)*n := by
    have hnpos : 0 < n := by omega
    have hnn : (0:ℝ) < (n:ℝ)^2 := pow_pos (by exact_mod_cast hnpos) 2
    have hs := (div_lt_one hnn).mp (hN n (by omega))
    have hh : psum a n < n^2 := by exact_mod_cast hs
    nlinarith
  obtain ⟨K,hK⟩ := eventually_atTop.1 (conditional_no_adjacent ha (Nat.le_max_left 2 N) bounds)
  apply eventually_atTop.2 ⟨K+2, ?_⟩
  intro n hn
  have hpair := hK (n-2) (by omega)
  have idx : n-2+1=n-1 := by omega
  rw [idx] at hpair
  change good a (n-1) ∨ good a (n-2)
  tauto

/-- Croissance quadratique de la somme des termes. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA243700 a →
      Tendsto (fun n : ℕ => ((∑ k ∈ Finset.Icc 1 n, a k : ℕ) : ℝ)/(n : ℝ)^2)
        atTop (𝓝 (Real.sqrt 3 / 6 + 1 / 2))

/-- Les termes aux indices de sommes indivisibles approchent la diagonale. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA243700 a → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, (¬ n ∣ ∑ k ∈ Finset.Icc 1 n, a k) →
        |(a n : ℝ)/n - 1| < ε

/-- Bornes qui restreignent les translatées entières des deux résidus. -/
def H3 : Prop :=
  ∀ a : ℕ → ℕ, IsA243700 a → ∀ᶠ n : ℕ in atTop,
      9/10 ≤ (a n : ℝ)/n ∧ (a n : ℝ)/n ≤ 37/10

/-- The six-slope asymptotic itself forces the coarse bounds. -/
theorem bounds_of_six_slopes (h : type_of% @OMA.S_oeis_a243700.main) : H3 := by
  intro a ha
  filter_upwards [h a ha (1/20 : ℝ) (by norm_num)] with n hn
  obtain ⟨s, hs, hd⟩ := hn
  have hroot := sqrt_three_bounds
  have hb : 1 ≤ s ∧ s ≤ (18/5 : ℝ) := by
    simp only [sixSlopes, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> linarith [hroot.1, hroot.2]
  rw [abs_lt] at hd
  constructor <;> linarith [hb.1, hb.2, hd.1, hd.2]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a243700.main := by
  intro hmean hfree hbound
  have hgap := no_adjacent_of_mean hmean
  intro a ha ε hε
  let S (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, a k
  let c : ℝ := Real.sqrt 3 / 6 + 1 / 2
  let δ : ℝ := min ε (1/100)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hsmall : 0 < δ/3 := by positivity
  have e₁ : ∀ᶠ n : ℕ in atTop, |(S (n-1) : ℝ)/((n-1 : ℕ) : ℝ)/n - c| < δ := by
    have ht := shiftedMean (S := fun n => (S n : ℝ)) (c := c) (hmean a ha) 1
    simpa only [Real.dist_eq, div_div] using (Metric.tendsto_nhds.mp ht) δ hδ
  have e₂ : ∀ᶠ n : ℕ in atTop, |(S (n-2) : ℝ)/((n-2 : ℕ) : ℝ)/n - c| < δ/3 := by
    have ht := shiftedMean (S := fun n => (S n : ℝ)) (c := c) (hmean a ha) 2
    simpa only [Real.dist_eq, div_div] using (Metric.tendsto_nhds.mp ht) (δ/3) hsmall
  have ef := shiftedExceptionalRatios (Bad := fun n => ¬ n ∣ S n) (hfree a ha) 1 (δ/3) hsmall
  filter_upwards [hgap a ha, hbound a ha, hfree a ha ε hε, e₁, e₂, ef,
    eventually_gt_atTop (2 : ℕ)] with n hg hb hf hm₁ hm₂ hp hn
  change (n-1 ∣ S (n-1)) ∨ (n-2 ∣ S (n-2)) at hg
  by_cases hd : n ∣ S n
  · by_cases h₁ : n-1 ∣ S (n-1)
    · obtain ⟨z, he⟩ := quotient_one a hn hd h₁
      change (a n : ℝ)/n = (S (n-1) : ℝ)/((n-1 : ℕ) : ℝ)/n + (z : ℝ) at he
      have hz := lattice_near_c hm₁ he hb.1 hb.2
      have hmem : c + (z : ℝ) ∈ sixSlopes := by
        rcases hz with h | h
        · rw [h, show c + ((1 : ℤ) : ℝ) = Real.sqrt 3 / 6 + 3/2 by dsimp [c]; push_cast; ring]
          simp [sixSlopes]
        · rw [h, show c + ((2 : ℤ) : ℝ) = Real.sqrt 3 / 6 + 5/2 by dsimp [c]; push_cast; ring]
          simp [sixSlopes]
      refine ⟨c + (z : ℝ), hmem, ?_⟩
      rw [he, add_sub_add_right_eq_sub]
      exact hm₁.trans_le (min_le_left _ _)
    · obtain ⟨z, he⟩ := quotient_two a hn hd (hg.resolve_left h₁)
      change (a n : ℝ)/n = (2*((S (n-2) : ℝ)/((n-2 : ℕ) : ℝ)/n)
        - (a (n-1) : ℝ)/n) + (z : ℝ) at he
      have hprev := hp h₁
      have hbase : |(2*((S (n-2) : ℝ)/((n-2 : ℕ) : ℝ)/n) - (a (n-1) : ℝ)/n)
          - (2*c-1)| < δ := by
        rw [abs_lt] at hm₂ hprev ⊢
        constructor <;> linarith [hm₂.1, hm₂.2, hprev.1, hprev.2]
      have hz := lattice_near_two_c_sub_one hbase he hb.1 hb.2
      have hmem : (2*c-1) + (z : ℝ) ∈ sixSlopes := by
        rcases hz with h | h | h
        · rw [h, show (2*c-1) + ((1 : ℤ) : ℝ) = Real.sqrt 3 / 3 + 1 by
            dsimp [c]; push_cast; ring]
          simp [sixSlopes]
        · rw [h, show (2*c-1) + ((2 : ℤ) : ℝ) = Real.sqrt 3 / 3 + 2 by
            dsimp [c]; push_cast; ring]
          simp [sixSlopes]
        · rw [h, show (2*c-1) + ((3 : ℤ) : ℝ) = Real.sqrt 3 / 3 + 3 by
            dsimp [c]; push_cast; ring]
          simp [sixSlopes]
      refine ⟨(2*c-1) + (z : ℝ), hmem, ?_⟩
      rw [he, add_sub_add_right_eq_sub]
      exact hbase.trans_le (min_le_left _ _)
  · exact ⟨1, by simp [sixSlopes], hf hd⟩

end OMA.R_oeis_a243700_R2
