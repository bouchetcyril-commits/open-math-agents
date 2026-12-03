import OMAReductions.R_oeis_a243700_R1


open Finset

namespace A243700Local

def psum (a : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ Icc 1 n, a k

def seen (a : ℕ → ℕ) (n : ℕ) : Finset ℕ := (Icc 1 n).image a

def good (a : ℕ → ℕ) (n : ℕ) : Prop := n ∣ psum a n

def stock (a : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  ((Icc 1 n).filter (fun k => k ∣ psum a k)) \ seen a n

theorem mem_seen {a : ℕ → ℕ} {n t : ℕ} :
    t ∈ seen a n ↔ ∃ k, 1 ≤ k ∧ k ≤ n ∧ a k = t := by
  simp [seen, and_assoc, and_comm]

theorem mem_stock {a : ℕ → ℕ} {n t : ℕ} :
    t ∈ stock a n ↔ 1 ≤ t ∧ t ≤ n ∧ good a t ∧ t ∉ seen a n := by
  simp [stock, good, and_assoc]

theorem seen_succ (a : ℕ → ℕ) (n : ℕ) :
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

def entry (a : ℕ → ℕ) (n : ℕ) : Prop := good a n ∧ n ∉ seen a n

theorem stock_change (a : ℕ → ℕ) (n : ℕ) [Decidable (entry a (n+1))] :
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

theorem stock_balance {a : ℕ → ℕ}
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

theorem prev_exit {a : ℕ → ℕ}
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

theorem prior_good_rules_out_entry {a : ℕ → ℕ}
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
    rw [seen, card_image_of_injOn hinj, Nat.card_Icc]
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

end A243700Local


namespace A243700GoodImage

open OMA.S_oeis_a243700

/-- Un bon candidat positif, plus petit et encore inédit est admissible à un rang libre.
Adaptation du prolongement quadratique de A243700Greedy.le_of_fresh_large. -/
lemma le_of_fresh_good {a : ℕ → ℕ} (ha : IsA243700 a) {n t : ℕ}
    (hn : 2 ≤ n)
    (hnfree : ∀ k, 1 ≤ k → k < n → a k ≠ n)
    (htpos : 1 ≤ t) (ht : t < n)
    (htgood : t ∣ ∑ k ∈ Finset.Icc 1 t, a k)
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
  have hnS : n ≤ S := by
    calc
      n = ∑ _k ∈ Finset.Icc 1 n, (1 : ℕ) := by simp
      _ ≤ S := Finset.sum_le_sum (fun k hk => hcpos (Finset.mem_Icc.mp hk).1)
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
        by_cases he : k = n
        · subst k
          rw [hbnt]
          have heq : (∑ j ∈ Finset.Icc 1 t, b j) = ∑ j ∈ Finset.Icc 1 t, a j := by
            apply Finset.sum_congr rfl
            intro j hj
            exact hback (lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 ht)
          rw [heq]
          exact htgood
        · have hklt : k < n := by omega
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

/-- Des rangs libres non bornés forcent tout entier bon positif à être une valeur.
Le lemme est conditionnel à ces rangs libres ; aucune limite asymptotique n'est supposée. -/
theorem good_value_of_unbounded_free {a : ℕ → ℕ} (ha : IsA243700 a)
    (hfree : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ∀ k, 1 ≤ k → k < n → a k ≠ n)
    (t : ℕ) (htpos : 1 ≤ t) (htgood : t ∣ ∑ k ∈ Finset.Icc 1 t, a k) :
    ∃ j : ℕ, 1 ≤ j ∧ a j = t := by
  classical
  by_contra hnot
  have hfresh (k : ℕ) (hk : 1 ≤ k) : a k ≠ t := fun he => hnot ⟨k, hk, he⟩
  have hinj : Function.Injective (fun k : ℕ => a (k + 1)) := by
    intro i j he
    exact Nat.add_right_cancel (ha.1.2.2.2.1 (i + 1) (j + 1) (by omega) (by omega) he)
  have hfinite : ({k : ℕ | a (k + 1) ≤ t} : Set ℕ).Finite :=
    Set.Finite.preimage hinj.injOn (Set.finite_Iic t)
  obtain ⟨N, hN⟩ := hfinite.bddAbove
  obtain ⟨n, hn, hnfree⟩ := hfree (max (N + 2) (t + 1))
  have hnt : t < n := by omega
  have hn2 : 2 ≤ n := by omega
  have hle : a n ≤ t := le_of_fresh_good ha hn2 hnfree htpos hnt htgood
    (fun k hk _ => hfresh k hk)
  have hidx : n - 1 + 1 = n := by omega
  have hbound : n - 1 ≤ N := hN (show a ((n - 1) + 1) ≤ t by simpa only [hidx] using hle)
  omega

end A243700GoodImage


namespace A243700Greedy

open OMA.S_oeis_a243700

/-- A fresh larger value respecting the divisibility at the current index
is an admissible competitor, even when that index was already selected. -/
lemma le_of_fresh_large_divisible {a : ℕ → ℕ} (ha : IsA243700 a) {n t : ℕ}
    (hn : 2 ≤ n)
    (hdiv : n ∣ (∑ k ∈ Finset.Icc 1 (n - 1), a k) + t)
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
  have hdivn : n ∣ ∑ k ∈ Finset.Icc 1 n, b k := by
    have heq : (∑ k ∈ Finset.Icc 1 (n - 1), b k) =
        ∑ k ∈ Finset.Icc 1 (n - 1), a k := by
      apply Finset.sum_congr rfl
      intro k hk
      exact hback (by have := (Finset.mem_Icc.mp hk).2; omega)
    have hs := Finset.sum_Icc_succ_top (show 1 ≤ (n - 1) + 1 by omega) b
    rw [show n - 1 + 1 = n by omega, heq, hbnt] at hs
    rwa [hs]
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
        by_cases he : a k = n
        · rw [hback hklt, he]
          exact hdivn
        have haklt : a k < n := by
          rw [hback hklt] at hlarge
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


/-- Among C+1 larger representatives of the required residue, at least one
avoids any forbidden set of cardinality at most C. -/
lemma exists_fresh_congruent (n S C : ℕ) (hn : 0 < n)
    (E : Finset ℕ) (hcard : E.card ≤ C) :
    ∃ t, n < t ∧ t ≤ (C + 2) * n ∧ n ∣ S + t ∧ t ∉ E := by
  classical
  let r := n - S % n
  have hmod : S % n < n := Nat.mod_lt S hn
  have hrpos : 0 < r := by dsimp [r]; omega
  have hrle : r ≤ n := Nat.sub_le _ _
  have hrid : S % n + r = n := by dsimp [r]; omega
  let f : ℕ → ℕ := fun j => r + (j + 1) * n
  have hfinj : Function.Injective f := by
    intro j k heq
    have heq' : (j + 1) * n = (k + 1) * n := by
      dsimp [f] at heq
      omega
    have := Nat.mul_right_cancel hn heq'
    omega
  let T := (Finset.range (C + 1)).image f
  have hT : T.card = C + 1 := by
    dsimp [T]
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_range]
  obtain ⟨t, htT, htE⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show E.card < T.card by omega)
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp htT
  have hjle : j ≤ C := by have := Finset.mem_range.mp hj; omega
  have hjlo := Nat.mul_le_mul_right n (show 1 ≤ j + 1 by omega)
  have hjhi := Nat.mul_le_mul_right n (show j + 1 ≤ C + 1 by omega)
  refine ⟨f j, ?_, ?_, ?_, htE⟩
  · dsimp [f]
    nlinarith
  · dsimp [f]
    nlinarith
  · refine ⟨S / n + j + 2, ?_⟩
    have hdecomp := Nat.mod_add_div S n
    dsimp [f]
    nlinarith

/-- The greedy value is linearly bounded if only C previously selected
values lie above the current index. -/
lemma le_of_seen_above_card {a : ℕ → ℕ} (ha : IsA243700 a)
    (n C : ℕ) (hn : 2 ≤ n)
    (hcard : (((Finset.Icc 1 (n - 1)).image a).filter (fun v => n < v)).card ≤ C) :
    a n ≤ (C + 2) * n := by
  classical
  let E := ((Finset.Icc 1 (n - 1)).image a).filter (fun v => n < v)
  obtain ⟨t, ht, htbound, htdiv, htnot⟩ := exists_fresh_congruent n
    (∑ k ∈ Finset.Icc 1 (n - 1), a k) C (by omega) E hcard
  have htfresh : ∀ k, 1 ≤ k → k < n → a k ≠ t := by
    intro k hk hkn heq
    apply htnot
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, by omega⟩, heq⟩, ht⟩
  exact (le_of_fresh_large_divisible ha hn htdiv ht htfresh).trans htbound


/-- Eventual prior occupation bounds the exceptional previously chosen values. -/
lemma le_of_occupied_tail {a : ℕ → ℕ} (ha : IsA243700 a)
    (N : ℕ)
    (hocc : ∀ v, N ≤ v → ∃ k, 1 ≤ k ∧ k < v ∧ a k = v)
    (n : ℕ) (hnN : N ≤ n) (hn : 2 ≤ n) :
    a n ≤ (N + 2) * n := by
  classical
  apply le_of_seen_above_card ha n N hn
  let U := (Finset.Icc 1 (n - 1)).image a
  have hU : U.card ≤ n - 1 := by
    calc
      U.card ≤ (Finset.Icc 1 (n - 1)).card := Finset.card_image_le
      _ = n - 1 := by simp
  have hsub : Finset.Icc N (n - 1) ⊆ U.filter (fun v => ¬ n < v) := by
    intro v hv
    obtain ⟨hvN, hvn⟩ := Finset.mem_Icc.mp hv
    obtain ⟨k, hk, hkv, hak⟩ := hocc v hvN
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, by omega⟩, hak⟩, ?_⟩
    omega
  have hlow : n - N ≤ (U.filter (fun v => ¬ n < v)).card := by
    calc
      n - N = (Finset.Icc N (n - 1)).card := by
        rw [Nat.card_Icc, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      _ ≤ _ := Finset.card_le_card hsub
  have htotal := Finset.card_filter_add_card_filter_not (s := U) (fun v => n < v)
  change (U.filter (fun v => n < v)).card ≤ N
  omega

end A243700Greedy

namespace A243700OccupiedMean

open OMA.S_oeis_a243700 Finset Filter
open scoped Topology

lemma sum_le_sum_add_error (s t : Finset ℕ) (N M : ℕ)
    (hc : (s \ t).card ≤ N) (hm : ∀ x ∈ s, x ≤ M) :
    ∑ x ∈ s, x ≤ (∑ x ∈ t, x) + N * M := by
  have hi : ∑ x ∈ s ∩ t, x ≤ ∑ x ∈ t, x :=
    sum_le_sum_of_subset inter_subset_right
  have hd : ∑ x ∈ s \ t, x ≤ (s \ t).card * M := by
    calc
      _ ≤ ∑ _x ∈ s \ t, M := sum_le_sum (fun x hx => hm x (mem_sdiff.mp hx).1)
      _ = _ := by simp
  have he := sum_inter_add_sum_sdiff s t (fun x : ℕ => x)
  have hh := Nat.mul_le_mul_right M hc
  omega

lemma triangle_twice (n : ℕ) : 2 * (∑ k ∈ Icc 1 n, k) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      nlinarith


end A243700OccupiedMean

namespace A243700StockInvariant

open Finset A243700Local OMA.S_oeis_a243700

lemma exit_at_free_of_stock_nonempty {a : ℕ → ℕ} (ha : IsA243700 a)
    (n : ℕ) (hstock : (stock a n).Nonempty)
    (hfree : n + 1 ∉ seen a n) : a (n + 1) < n + 1 := by
  obtain ⟨t, ht⟩ := hstock
  obtain ⟨htpos, htn, htgood, htfresh⟩ := mem_stock.mp ht
  have hfree' : ∀ k, 1 ≤ k → k < n + 1 → a k ≠ n + 1 := by
    intro k hk hkn he
    exact hfree (mem_seen.mpr ⟨k, hk, by omega, he⟩)
  have htfresh' : ∀ k, 1 ≤ k → k < n + 1 → a k ≠ t := by
    intro k hk hkn he
    exact htfresh (mem_seen.mpr ⟨k, hk, by omega, he⟩)
  have hle := A243700GoodImage.le_of_fresh_good ha (by omega) hfree'
    htpos (by omega : t < n + 1) htgood htfresh'
  omega

/-- At most one past divisible index can remain unselected. -/
theorem stock_card_le_one {a : ℕ → ℕ} (ha : IsA243700 a) (n : ℕ) :
    (stock a n).card ≤ 1 := by
  classical
  induction n with
  | zero => simp [stock, seen]
  | succ n ih =>
      have hb := stock_balance ha.1.2.2.1 ha.1.2.2.2.1 ha.1.2.2.2.2 n
      by_cases he : entry a (n + 1)
      · by_cases hz : (stock a n).card = 0
        · simp only [decide_eq_true_eq, if_pos he] at hb
          omega
        · have hs : (stock a n).Nonempty := Finset.card_pos.mp (by omega)
          have hf : n + 1 ∉ seen a n := by
            intro hm
            exact he.2 (by rw [seen_succ]; exact mem_insert_of_mem hm)
          have hx := exit_at_free_of_stock_nonempty ha n hs hf
          simp only [decide_eq_true_eq, if_pos he, if_pos hx] at hb
          omega
      · simp only [decide_eq_true_eq, if_neg he] at hb
        omega

end A243700StockInvariant

namespace A243700BadCountBound

open Finset A243700Local OMA.S_oeis_a243700

def badIndices (a : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun i => ¬ i ∣ psum a i)

def badCount (a : ℕ → ℕ) (n : ℕ) : ℕ := (badIndices a n).card

lemma missing_card_le_badCount_add_one {a : ℕ → ℕ} (ha : IsA243700 a)
    (j n : ℕ) (hjn : j ≤ n) :
    (Icc 1 j \ seen a j).card ≤ badCount a n + 1 := by
  classical
  have hsub : Icc 1 j \ seen a j ⊆ stock a j ∪ badIndices a n := by
    intro v hv
    obtain ⟨hvr, hvm⟩ := mem_sdiff.mp hv
    obtain ⟨hvpos, hvj⟩ := mem_Icc.mp hvr
    by_cases hg : good a v
    · exact mem_union_left _ (mem_stock.mpr ⟨hvpos, hvj, hg, hvm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hvpos, hvj.trans hjn⟩, hg⟩)
  have h₁ := card_le_card hsub
  have h₂ := card_union_le (stock a j) (badIndices a n)
  have h₃ := A243700StockInvariant.stock_card_le_one ha j
  change (Icc 1 j \ seen a j).card ≤ (badIndices a n).card + 1
  omega

lemma extras_card_le_badCount_add_one {a : ℕ → ℕ} (ha : IsA243700 a)
    (j n : ℕ) (hjn : j ≤ n) :
    (seen a j \ Icc 1 j).card ≤ badCount a n + 1 := by
  have hinj : Set.InjOn a (Icc 1 j : Finset ℕ) := by
    intro i hi k hk he
    exact ha.1.2.2.2.1 i k (mem_Icc.mp hi).1 (mem_Icc.mp hk).1 he
  have hcard : (seen a j).card = (Icc 1 j).card := card_image_of_injOn hinj
  rw [card_sdiff_comm hcard]
  exact missing_card_le_badCount_add_one ha j n hjn

lemma term_le_badCount {a : ℕ → ℕ} (ha : IsA243700 a)
    (i n : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
    a i ≤ (badCount a n + 3) * i := by
  classical
  by_cases hi1 : i = 1
  · subst i
    rw [ha.1.2.1]
    omega
  have hb : a i ≤ (badCount a n + 1 + 2) * i := by
    apply A243700Greedy.le_of_seen_above_card ha i (badCount a n + 1) (by omega)
    have hsub : (seen a (i - 1)).filter (fun v => i < v) ⊆
        seen a (i - 1) \ Icc 1 (i - 1) := by
      intro v hv
      obtain ⟨hseen, hlarge⟩ := mem_filter.mp hv
      refine mem_sdiff.mpr ⟨hseen, ?_⟩
      intro hsmall
      have := (mem_Icc.mp hsmall).2
      omega
    exact (card_le_card hsub).trans
      (extras_card_le_badCount_add_one ha (i - 1) n (by omega))
  simpa only [Nat.add_assoc] using hb

/-- A uniform quadratic-prefix bound in terms of the number of bad indices. -/
theorem sum_upper_on_prefix {a : ℕ → ℕ} (ha : IsA243700 a)
    (n j : ℕ) (hjn : j ≤ n) :
    psum a j ≤ j * (j + 1) / 2 + (badCount a n + 1) * (badCount a n + 3) * j := by
  classical
  have hinj : Set.InjOn a (Icc 1 j : Finset ℕ) := by
    intro i hi k hk he
    exact ha.1.2.2.2.1 i k (mem_Icc.mp hi).1 (mem_Icc.mp hk).1 he
  have hsum : (∑ v ∈ seen a j, v) = psum a j := sum_image hinj
  have hmax : ∀ v ∈ seen a j, v ≤ (badCount a n + 3) * j := by
    intro v hv
    obtain ⟨i, hi, hij, rfl⟩ := mem_seen.mp hv
    exact (term_le_badCount ha i n hi (hij.trans hjn)).trans
      (Nat.mul_le_mul_left (badCount a n + 3) hij)
  have hb := A243700OccupiedMean.sum_le_sum_add_error (seen a j) (Icc 1 j)
    (badCount a n + 1) ((badCount a n + 3) * j)
    (extras_card_le_badCount_add_one ha j n hjn) hmax
  have htri : (∑ k ∈ Icc 1 j, k) = j * (j + 1) / 2 := by
    have := A243700OccupiedMean.triangle_twice j
    omega
  simpa only [hsum, htri, Nat.mul_assoc] using hb

end A243700BadCountBound


namespace A243700ExitWindow

open Finset A243700Local OMA.S_oeis_a243700

/-- A future chosen value, once its own index has passed, is still in the stock. -/
lemma future_value_mem_stock {a : ℕ → ℕ} (ha : IsA243700 a) {n j : ℕ}
    (hn : 1 ≤ n) (hanj : a n ≤ j) (hjn : j < n) :
    a n ∈ stock a j := by
  refine mem_stock.mpr ⟨ha.1.2.2.1 n hn, hanj, ha.1.2.2.2.2 n hn, ?_⟩
  rintro hseen
  obtain ⟨k, hk, hkj, heq⟩ := mem_seen.mp hseen
  have := ha.1.2.2.2.1 k n hk hn heq
  omega

/-- Before a delayed value is chosen, every strictly intermediate index is occupied,
and the term chosen there is at least that index. -/
theorem exit_window {a : ℕ → ℕ} (ha : IsA243700 a) {n i : ℕ}
    (hn : 1 ≤ n) (hti : a n < i) (hin : i < n) :
    i ≤ a i ∧ ∃ k, 1 ≤ k ∧ k < i ∧ a k = i := by
  classical
  have htpos := ha.1.2.2.1 n hn
  have hi : 2 ≤ i := by omega
  have htstock := future_value_mem_stock ha hn (show a n ≤ i - 1 by omega)
    (show i - 1 < n by omega)
  have hlower : i ≤ a i := by
    by_contra h
    have histock := future_value_mem_stock ha (by omega : 1 ≤ i)
      (show a i ≤ i - 1 by omega) (show i - 1 < i by omega)
    have heq : a i = a n :=
      Finset.card_le_one_iff.mp (A243700StockInvariant.stock_card_le_one ha (i - 1))
        histock htstock
    have := ha.1.2.2.2.1 i n (by omega) hn heq
    omega
  refine ⟨hlower, ?_⟩
  by_contra hoccupied
  have hfree : ∀ k, 1 ≤ k → k < i → a k ≠ i := by
    intro k hk hki heq
    exact hoccupied ⟨k, hk, hki, heq⟩
  have htfresh : ∀ k, 1 ≤ k → k < i → a k ≠ a n := by
    intro k hk hki heq
    have := ha.1.2.2.2.1 k n hk hn heq
    omega
  have hle := A243700GoodImage.le_of_fresh_good ha hi hfree htpos hti
    (ha.1.2.2.2.2 n hn) htfresh
  omega

theorem exit_window_good {a : ℕ → ℕ} (ha : IsA243700 a) {n i : ℕ}
    (hn : 1 ≤ n) (hti : a n < i) (hin : i < n) :
    i ∣ ∑ k ∈ Icc 1 i, a k ∧ i ≤ a i := by
  obtain ⟨hle, k, hk, _, heq⟩ := exit_window ha hn hti hin
  refine ⟨?_, hle⟩
  simpa only [heq] using ha.1.2.2.2.2 k hk

/-- The half-open intervals belonging to distinct delayed outputs are disjoint. -/
theorem exit_intervals_disjoint {a : ℕ → ℕ} (ha : IsA243700 a) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hne : n ≠ m) :
    Disjoint (Ico (a n) n) (Ico (a m) m) := by
  classical
  apply Finset.disjoint_left.mpr
  intro j hjn hjm
  obtain ⟨hanj, hjn⟩ := Finset.mem_Ico.mp hjn
  obtain ⟨hamj, hjm⟩ := Finset.mem_Ico.mp hjm
  have hsn := future_value_mem_stock ha hn hanj hjn
  have hsm := future_value_mem_stock ha hm hamj hjm
  have heq : a n = a m :=
    Finset.card_le_one_iff.mp (A243700StockInvariant.stock_card_le_one ha j) hsn hsm
  exact hne (ha.1.2.2.2.1 n m hn hm heq)

end A243700ExitWindow

namespace A243700BadSqrt

open Finset A243700Local A243700BadCountBound OMA.S_oeis_a243700

lemma triangular_lower {a : ℕ → ℕ} (ha : IsA243700 a) (n : ℕ) :
    n * (n + 1) ≤ 2 * psum a n := by
  classical
  let V := seen a n
  let T := Icc 1 n
  have hi : Set.InjOn a (Icc 1 n : Finset ℕ) := by
    intro i hi j hj he
    exact ha.1.2.2.2.1 i j (mem_Icc.mp hi).1 (mem_Icc.mp hj).1 he
  have hc : V.card = T.card := card_image_of_injOn hi
  have hsum : (∑ v ∈ V, v) = psum a n := sum_image hi
  have hdiff : (T \ V).card = (V \ T).card := card_sdiff_comm hc.symm
  have hmissing : ∑ v ∈ T \ V, v ≤ (T \ V).card * n := by
    calc
      _ ≤ ∑ _v ∈ T \ V, n := sum_le_sum (by
        intro v hv
        exact (mem_Icc.mp (mem_sdiff.mp hv).1).2)
      _ = _ := by simp
  have hextra : (V \ T).card * n ≤ ∑ v ∈ V \ T, v := by
    calc
      _ = ∑ _v ∈ V \ T, n := by simp
      _ ≤ _ := sum_le_sum (by
        intro v hv
        obtain ⟨hvV, hvT⟩ := mem_sdiff.mp hv
        obtain ⟨k, hk, _, rfl⟩ := mem_seen.mp hvV
        have hp := ha.1.2.2.1 k hk
        by_contra h
        exact hvT (mem_Icc.mpr ⟨hp, by omega⟩))
  have h₁ := sum_inter_add_sum_sdiff T V (fun x : ℕ => x)
  have h₂ := sum_inter_add_sum_sdiff V T (fun x : ℕ => x)
  rw [inter_comm V T] at h₂
  have htri := A243700OccupiedMean.triangle_twice n
  change 2 * (∑ k ∈ T, k) = n * (n + 1) at htri
  rw [hdiff] at hmissing
  rw [← hsum, ← htri]
  omega

lemma quotient_lt_of_upper (s j N D : ℕ) (hj : 2 ≤ j) (hNj : N < j)
    (hD : 4 * D < N) (hs : s ≤ (j - 1) * j / 2 + D * (j - 1)) :
    4 * (s / (j - 1)) < 3 * j := by
  have hdiv := Nat.div_mul_le_self s (j - 1)
  have hhalf := Nat.div_mul_le_self ((j - 1) * j) 2
  have hjsub : j - 1 + 1 = j := by omega
  have hq : 2 * (s / (j - 1)) ≤ j + 2 * D := by
    by_contra h
    have hp : 1 ≤ j - 1 := by omega
    nlinarith
  omega

lemma quotient_step_down (s x j : ℕ) (hj : 2 ≤ j)
    (hq : s / (j - 1) < j) :
    s / (j - 1) ≤ (s + x) / j + 1 := by
  have hdiv := Nat.div_mul_le_self s (j - 1)
  have hmod := Nat.mod_lt (s + x) (show 0 < j by omega)
  have heq := Nat.mod_add_div (s + x) j
  have hjsub : j - 1 + 1 = j := by omega
  by_contra h
  nlinarith

lemma quotient_step_up (s x j : ℕ) (hj : 2 ≤ j)
    (hs : j - 1 ∣ s) (ht : j ∣ s + x) (hx : s / (j - 1) < x) :
    s / (j - 1) + 1 ≤ (s + x) / j := by
  have hprev := Nat.div_mul_cancel hs
  have hnext := Nat.div_mul_cancel ht
  have hjsub : j - 1 + 1 = j := by omega
  by_contra h
  nlinarith

lemma quotient_path (q : ℕ → ℕ) (E : Finset ℕ) (start len : ℕ)
    (hstep : ∀ j ∈ Icc (start + 1) (start + len),
      q (j - 1) + 1 ≤ q j + 2 * (if j ∈ E then 1 else 0)) :
    q start + len ≤ q (start + len) + 2 * E.card := by
  classical
  have hpath (k : ℕ) (hk : k ≤ len) :
      q start + k ≤ q (start + k) +
        2 * ∑ j ∈ Icc (start + 1) (start + k), if j ∈ E then 1 else 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
        have ih := ih (by omega)
        have hs := hstep (start + k + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
        have he : start + (k + 1) = start + k + 1 := by omega
        rw [he, sum_Icc_succ_top (by omega : start + 1 ≤ start + k + 1)]
        have he' : start + k + 1 - 1 = start + k := by omega
        rw [he'] at hs
        omega
  have hsum : (∑ j ∈ Icc (start + 1) (start + len), if j ∈ E then 1 else 0) ≤ E.card := by
    rw [sum_boole]
    exact card_le_card (by intro j hj; exact (mem_filter.mp hj).2)
  have := hpath len le_rfl
  omega

lemma badCount_mono (a : ℕ → ℕ) {m n : ℕ} (hmn : m ≤ n) :
    badCount a m ≤ badCount a n := by
  apply card_le_card
  intro j hj
  obtain ⟨hj, hbad⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans hmn⟩, hbad⟩

theorem small_outputs_card_le_eight {a : ℕ → ℕ} (ha : IsA243700 a)
    (N : ℕ) (hN : 1 ≤ N) :
    ((Icc N (2 * N)).filter (fun j => 4 * a j ≤ 3 * j)).card ≤ 8 := by
  classical
  let L := (Icc N (2 * N)).filter (fun j => 4 * a j ≤ 3 * j)
  let intervals := fun j => Ico (a j) j
  have hd : (L : Set ℕ).PairwiseDisjoint intervals := by
    intro i hi j hj hne
    have hiN := (mem_Icc.mp (mem_filter.mp hi).1).1
    have hjN := (mem_Icc.mp (mem_filter.mp hj).1).1
    exact A243700ExitWindow.exit_intervals_disjoint ha (by omega) (by omega) hne
  have hsub : L.biUnion intervals ⊆ Ico 0 (2 * N) := by
    intro x hx
    obtain ⟨j, hj, hx⟩ := mem_biUnion.mp hx
    have hjhi := (mem_Icc.mp (mem_filter.mp hj).1).2
    have hxhi := (mem_Ico.mp hx).2
    exact mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩
  have hcard := card_le_card hsub
  rw [card_biUnion hd] at hcard
  simp only [Nat.card_Ico, Nat.sub_zero] at hcard
  have hlen : ∀ j ∈ L, N ≤ 4 * (intervals j).card := by
    intro j hj
    obtain ⟨hj, hsmall⟩ := mem_filter.mp hj
    have hjlo := (mem_Icc.mp hj).1
    change N ≤ 4 * (Ico (a j) j).card
    rw [Nat.card_Ico]
    omega
  have hsum : L.card * N ≤ 4 * ∑ j ∈ L, (intervals j).card := by
    calc
      _ = ∑ _j ∈ L, N := by simp
      _ ≤ ∑ j ∈ L, 4 * (intervals j).card := sum_le_sum hlen
      _ = _ := by rw [mul_sum]
  change L.card ≤ 8
  simp only [intervals, Nat.card_Ico] at hsum hcard
  nlinarith

theorem dyadic_bound_of_small_outputs {a : ℕ → ℕ} (ha : IsA243700 a)
    (N : ℕ) (hN : 1 ≤ N)
    (hsmall : ((Icc N (2 * N)).filter (fun j => 4 * a j ≤ 3 * j)).card ≤ 8) :
    2 * N ≤ 8 * (badCount a (2 * N)) ^ 2 + 32 * badCount a (2 * N) + 80 := by
  classical
  let b := badCount a (2 * N)
  let D := (b + 1) * (b + 3)
  change 2 * N ≤ 8 * b ^ 2 + 32 * b + 80
  by_cases hD : 4 * D < N
  · let Q := fun j => psum a j / j
    let B := badIndices a (2 * N)
    let L := (Icc N (2 * N)).filter (fun j => 4 * a j ≤ 3 * j)
    let E := B ∪ B.image (fun j => j + 1) ∪ L
    have hcard : E.card ≤ 2 * b + 8 := by
      have h₁ := card_union_le (B ∪ B.image (fun j => j + 1)) L
      have h₂ := card_union_le B (B.image (fun j => j + 1))
      have h₃ := card_image_le (s := B) (f := fun j => j + 1)
      change L.card ≤ 8 at hsmall
      change E.card ≤ _ at h₁
      have hb : B.card = b := rfl
      omega
    have hstep : ∀ j ∈ Icc (N + 1) (N + N),
        Q (j - 1) + 1 ≤ Q j + 2 * (if j ∈ E then 1 else 0) := by
      intro j hj
      obtain ⟨hjlo, hjhi⟩ := mem_Icc.mp hj
      have hj : 2 ≤ j := by omega
      have hsum : psum a j = psum a (j - 1) + a j := by
        have he : j - 1 + 1 = j := by omega
        simpa only [he, psum] using
          (sum_Icc_succ_top (show 1 ≤ j - 1 + 1 by omega) a)
      have hu := sum_upper_on_prefix ha (2 * N) (j - 1) (by omega)
      change psum a (j - 1) ≤ (j - 1) * (j - 1 + 1) / 2 + D * (j - 1) at hu
      have he : j - 1 + 1 = j := by omega
      rw [he] at hu
      have hq := quotient_lt_of_upper (psum a (j - 1)) j N D hj (by omega) hD hu
      by_cases hjE : j ∈ E
      · simp only [if_pos hjE]
        have hh := quotient_step_down (psum a (j - 1)) (a j) j hj (by omega)
        change psum a (j - 1) / (j - 1) + 1 ≤ psum a j / j + 2
        rw [hsum]
        omega
      · simp only [if_neg hjE, mul_zero, add_zero]
        have hjgood : j ∣ psum a j := by
          by_contra h
          apply hjE
          exact mem_union_left _ (mem_union_left _
            (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, h⟩))
        have hprevgood : j - 1 ∣ psum a (j - 1) := by
          by_contra h
          apply hjE
          apply mem_union_left
          apply mem_union_right
          exact mem_image.mpr ⟨j - 1,
            mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, h⟩, he⟩
        have hjlarge : 3 * j < 4 * a j := by
          by_contra h
          apply hjE
          exact mem_union_right _ (mem_filter.mpr
            ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        have hh := quotient_step_up (psum a (j - 1)) (a j) j hj hprevgood
          (by rwa [← hsum]) (by omega)
        change psum a (j - 1) / (j - 1) + 1 ≤ psum a j / j
        rwa [hsum]
    have hp := quotient_path Q E N N hstep
    have hQend : Q (N + N) ≤ N + D := by
      have hu := sum_upper_on_prefix ha (2 * N) (2 * N) le_rfl
      change psum a (2 * N) ≤ 2 * N * (2 * N + 1) / 2 + D * (2 * N) at hu
      have hd := Nat.div_mul_le_self (psum a (2 * N)) (2 * N)
      have ht := Nat.div_mul_le_self (2 * N * (2 * N + 1)) 2
      change psum a (N + N) / (N + N) ≤ N + D
      have he : N + N = 2 * N := by omega
      rw [he]
      by_contra h
      nlinarith
    have hQstart : N ≤ 2 * Q N := by
      have hl := triangular_lower ha N
      have hm := Nat.mod_lt (psum a N) (show 0 < N by omega)
      have he := Nat.mod_add_div (psum a N) N
      change N ≤ 2 * (psum a N / N)
      by_contra h
      nlinarith
    have hNN : N ≤ 2 * D + 8 * b + 32 := by omega
    dsimp [D] at hNN
    nlinarith
  · dsimp [D] at hD
    nlinarith

theorem quadratic_bound_of_small_outputs {a : ℕ → ℕ} (ha : IsA243700 a)
    (hsmall : ∀ N, 1 ≤ N →
      ((Icc N (2 * N)).filter (fun j => 4 * a j ≤ 3 * j)).card ≤ 8)
    (n : ℕ) : n ≤ 8 * (badCount a n) ^ 2 + 32 * badCount a n + 81 := by
  by_cases hn : 1 ≤ n / 2
  · have hh := dyadic_bound_of_small_outputs ha (n / 2) hn (hsmall _ hn)
    have hm := badCount_mono a (m := 2 * (n / 2)) (n := n) (by omega)
    have hn' : n ≤ 2 * (n / 2) + 1 := by omega
    nlinarith
  · have : n ≤ 1 := by omega
    omega

theorem sqrt_bound_of_quadratic {a : ℕ → ℕ} (n : ℕ) (hn : 82 ≤ n)
    (hbound : n ≤ 8 * (badCount a n) ^ 2 + 32 * badCount a n + 81) :
    Real.sqrt (n : ℝ) / 11 ≤ (badCount a n : ℝ) := by
  have hb : 1 ≤ badCount a n := by
    by_contra h
    have hz : badCount a n = 0 := by omega
    simp only [hz, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at hbound
    omega
  have hnn : n ≤ 121 * (badCount a n) ^ 2 := by nlinarith
  have hr : (n : ℝ) ≤ 121 * (badCount a n : ℝ) ^ 2 := by exact_mod_cast hnn
  have hs := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hp := Real.sqrt_nonneg (n : ℝ)
  have hb' : (0 : ℝ) ≤ badCount a n := Nat.cast_nonneg _
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 11)).mpr
  nlinarith

theorem quadratic_bound {a : ℕ → ℕ} (ha : IsA243700 a) (n : ℕ) :
    n ≤ 8 * (badCount a n) ^ 2 + 32 * badCount a n + 81 :=
  quadratic_bound_of_small_outputs ha (small_outputs_card_le_eight ha) n

theorem sqrt_bound {a : ℕ → ℕ} (ha : IsA243700 a) (n : ℕ) (hn : 82 ≤ n) :
    Real.sqrt (n : ℝ) / 11 ≤ (badCount a n : ℝ) :=
  sqrt_bound_of_quadratic n hn (quadratic_bound ha n)

end A243700BadSqrt

#print axioms A243700BadSqrt.small_outputs_card_le_eight
#print axioms A243700BadSqrt.quadratic_bound
#print axioms A243700BadSqrt.sqrt_bound
