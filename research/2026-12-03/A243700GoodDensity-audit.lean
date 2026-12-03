import OMAReductions.R_oeis_a243700_R1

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

namespace A243700Result

open A243700Local OMA.S_oeis_a243700 Filter Finset

theorem conditional_no_adjacent {a : ℕ → ℕ} (ha : IsA243700 a)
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

theorem h2_of_h1 (h : OMA.R_oeis_a243700_R1.H1) : OMA.R_oeis_a243700_R1.H2 := by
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

end A243700Result

/-!
Private draft, 2026-12-03. No compilation or external publication in this file's
preparation. Abstract consequence of the stock potential used for A243700.
-/

namespace A243700Counting

open Filter

/-- The natural-valued potential is eventually constant. -/
lemma eventually_potential_eq
    (stock birth death : ℕ → ℕ) (bad : ℕ → Prop) [DecidablePred bad] (N : ℕ)
    (hbalance : ∀ n, N ≤ n →
      stock (n + 1) + death (n + 1) = stock n + birth (n + 1))
    (hbirth : ∀ n, N ≤ n → birth (n + 1) ≤ 1)
    (hbad : ∀ n, N ≤ n → bad (n + 1) → birth (n + 1) = 0)
    (hprev : ∀ n, N ≤ n → birth (n + 1) = 1 → death (n + 1) = 0 →
      bad n ∧ death n = 1) :
    ∀ᶠ n in atTop,
      stock (n + 1) + (if bad (n + 1) then death (n + 1) else 0) =
      stock n + (if bad n then death n else 0) := by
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
  have hanti : AntitoneOn P (Set.Ici N) := antitoneOn_nat_Ici_of_succ_le hle
  have hex : ∃ v : ℕ, ∃ n : ℕ, N ≤ n ∧ P n = v := ⟨P N, N, le_rfl, rfl⟩
  obtain ⟨k, hk, hmin⟩ := Nat.find_spec hex
  refine eventually_atTop.2 ⟨k, ?_⟩
  intro n hkn
  have hn : N ≤ n := hk.trans hkn
  have hlow : P k ≤ P (n + 1) := by
    rw [hmin]
    exact Nat.find_min' hex ⟨n + 1, by omega, rfl⟩
  have hupp : P n ≤ P k := hanti hk hn hkn
  have he : P (n + 1) = P n := by
    exact Nat.le_antisymm (hle n hn) (hupp.trans hlow)
  exact he

/-- At a bad day with a departure, equality of the stock potential forces a
good next day with one birth and no departure. -/
lemma birth_after_bad_death_of_potential_eq
    (stock birth death : ℕ → ℕ) (bad : ℕ → Prop) [DecidablePred bad] (n : ℕ)
    (hbalance : stock (n + 1) + death (n + 1) = stock n + birth (n + 1))
    (hbirth : birth (n + 1) ≤ 1)
    (hbad : bad (n + 1) → birth (n + 1) = 0)
    (hstable :
      stock (n + 1) + (if bad (n + 1) then death (n + 1) else 0) =
      stock n + (if bad n then death n else 0))
    (hn : bad n) (hd : death n = 1) :
    ¬ bad (n + 1) ∧ birth (n + 1) = 1 ∧ death (n + 1) = 0 := by
  have hnext : ¬ bad (n + 1) := by
    intro hx
    have hb0 := hbad hx
    simp only [if_pos hx, if_pos hn, hd] at hstable
    omega
  simp only [if_neg hnext, if_pos hn, hd, Nat.add_zero] at hstable
  exact ⟨hnext, by omega, by omega⟩

end A243700Counting

namespace A243700NoCollision

/-- Exclusion arithmétique locale. Les six bornes sont les versions entières
exactes de 0,77r < q < 0,81r, 0,88r < x < r et r < y < 1,10r.
Ce lemme ne fournit aucune borne asymptotique sur la suite A243700. -/
theorem no_collision (r q x y : ℕ) (hr : 2 ≤ r)
    (hdiv : r ∣ (r - 2) * q + x + y)
    (hql : 77 * r < 100 * q) (hqu : 100 * q < 81 * r)
    (hxl : 88 * r < 100 * x) (hxu : x < r)
    (hyl : r < y) (hyu : 10 * y < 11 * r) : False := by
  have hxy : 2 * q < x + y := by omega
  have hzpos : 0 < x + y - 2 * q := Nat.sub_pos_of_lt hxy
  have hzlt : x + y - 2 * q < r := by omega
  have hprod := congrArg (fun t : ℕ => t * q) (Nat.sub_add_cancel hr)
  have hsum := Nat.sub_add_cancel hxy.le
  have he : (r - 2) * q + x + y = r * q + (x + y - 2 * q) := by
    nlinarith
  rw [he] at hdiv
  have hzdiv : r ∣ x + y - 2 * q :=
    (Nat.dvd_add_iff_right (dvd_mul_right r q)).mpr hdiv
  exact (not_le_of_gt hzlt) (Nat.le_of_dvd hzpos hzdiv)

/-- Forme directement indexée par n : r = n + 1 et S(n-1) = (n-1)q. -/
theorem no_collision_at_index (n q x y : ℕ) (hn : 1 ≤ n)
    (hdiv : n + 1 ∣ (n - 1) * q + x + y)
    (hql : 77 * (n + 1) < 100 * q) (hqu : 100 * q < 81 * (n + 1))
    (hxl : 88 * (n + 1) < 100 * x) (hxu : x < n + 1)
    (hyl : n + 1 < y) (hyu : 10 * y < 11 * (n + 1)) : False := by
  apply no_collision (n + 1) q x y (by omega) _ hql hqu hxl hxu hyl hyu
  simpa only [show n + 1 - 2 = n - 1 by omega] using hdiv

end A243700NoCollision

/-! Private assembly body. Requires A243700Local, A243700Greedy,
A243700Result, A243700Counting and A243700NoCollision before this namespace.
No compilation has yet been performed for this draft. -/

namespace A243700H3FromPotential

open A243700Local OMA.S_oeis_a243700 Filter Finset
open scoped Topology

theorem eventually_entry_after_bad_death {a : ℕ → ℕ} (ha : IsA243700 a)
    {N : ℕ} (hN : 2 ≤ N) (upper : ∀ n ≥ N, psum a n < (n+1)*n) :
    ∀ᶠ n in atTop, ¬ good a n → a n < n →
      entry a (n+1) ∧ n+1 < a (n+1) := by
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
  have balance (n : ℕ) :
      (stock a (n+1)).card + death (n+1) = (stock a n).card + birth (n+1) := by
    simpa [birth, death] using stock_balance pos inj valgood n
  have birth_le (n : ℕ) : birth n ≤ 1 := by dsimp [birth]; split <;> omega
  have bad_birth (n : ℕ) (hb : ¬good a n) : birth n = 0 := by
    have he : ¬entry a n := fun h => hb h.1
    simp [birth, he]
  have stable := A243700Counting.eventually_potential_eq
    (fun n => (stock a n).card) birth death (fun n => ¬good a n) N
    (fun n _ => balance n) (fun n _ => birth_le (n+1))
    (fun n _ => bad_birth (n+1)) (by
      intro n hn hb hd
      have he : entry a (n+1) := by simpa [birth] using hb
      have hl : n+1 ≤ a (n+1) := by simpa [death] using hd
      have hbad : ¬good a n := fun hp =>
        prior_good_rules_out_entry pos inj first greedy (by omega) (upper n hn) hp he hl
      have hx := prev_exit valgood greedy (by omega : 2 ≤ n) hbad he.2
      exact ⟨hbad, by simp [death, hx]⟩)
  filter_upwards [stable] with n hn hbad hsmall
  have hd : death n = 1 := by simp [death, hsmall]
  obtain ⟨_, hb, hd0⟩ := A243700Counting.birth_after_bad_death_of_potential_eq
    (fun n => (stock a n).card) birth death (fun n => ¬good a n) n
    (balance n) (birth_le (n+1)) (bad_birth (n+1)) hn hbad hd
  have he : entry a (n+1) := by simpa [birth] using hb
  have hle : n+1 ≤ a (n+1) := by simpa [death] using hd0
  have hne : a (n+1) ≠ n+1 := by
    intro eq
    exact he.2 (mem_seen.mpr ⟨n+1, by omega, le_rfl, eq⟩)
  exact ⟨he, by omega⟩

theorem eventually_entry_of_h1 (h : OMA.R_oeis_a243700_R1.H1)
    (a : ℕ → ℕ) (ha : IsA243700 a) :
    ∀ᶠ n in atTop, ¬good a n → a n<n → entry a (n+1) ∧ n+1<a (n+1) := by
  have hc : Real.sqrt 3 / 6 + 1 / 2 < 1 := by
    have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    nlinarith
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((h a ha).eventually_lt_const hc)
  have bounds (n : ℕ) (hn : max 2 N ≤ n) : psum a n < (n+1)*n := by
    have hnn : (0:ℝ) < (n:ℝ)^2 := pow_pos (by exact_mod_cast (by omega : 0<n)) 2
    have hs := (div_lt_one hnn).mp (hN n (by omega))
    have hh : psum a n < n^2 := by exact_mod_cast hs
    nlinarith
  exact eventually_entry_after_bad_death ha (Nat.le_max_left 2 N) bounds

/-- The free-index upper bound is the only input beyond H1 and H4. -/
theorem h3_of_h1_h4_and_free_upper
    (hmean : OMA.R_oeis_a243700_R1.H1) (hbound : OMA.R_oeis_a243700_R1.H4)
    (hfree : ∀ a : ℕ → ℕ, IsA243700 a → ∀ ε : ℝ, 0<ε →
      ∀ᶠ n in atTop, (∀ k, 1≤k → k<n → a k≠n) → (a n:ℝ)/n<1+ε) :
    OMA.R_oeis_a243700_R1.H3 := by
  classical
  intro a ha ε hε
  have vg : ∀ k ≥ 1, good a (a k) := ha.1.2.2.2.2
  have bad_free (n : ℕ) (hn : ¬good a n) : ∀ k, 1≤k → k<n → a k≠n := by
    intro k hk _ eq
    exact hn (eq ▸ vg k hk)
  let c : ℝ := Real.sqrt 3/6+1/2
  have hc : (77/100:ℝ)<c ∧ c<(81/100:ℝ) := by
    have hsq := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    have hnn := Real.sqrt_nonneg (3:ℝ)
    dsimp [c]
    constructor <;> nlinarith
  have hqlim : Tendsto
      (fun n : ℕ => ((psum a (n-1):ℝ)/((n-1:ℕ):ℝ))/((n+1:ℕ):ℝ))
      atTop (𝓝 c) := by
    have hh := (OMA.R_oeis_a243700_R1.shiftedMean (hmean a ha) 2).comp
      (tendsto_add_atTop_nat 1)
    convert hh using 1
    funext n
    simp only [Function.comp_apply, show n+1-2=n-1 by omega, div_div]
    rfl
  have hlo := hqlim.eventually_const_lt hc.1
  have hhi := hqlim.eventually_lt_const hc.2
  have hnextfree := (tendsto_add_atTop_nat 1).eventually (hfree a ha (1/10) (by norm_num))
  have hpair := (tendsto_add_atTop_nat 1).eventually (A243700Result.h2_of_h1 hmean a ha)
  have lower_bad : ∀ᶠ n in atTop, ¬good a n → n≤a n := by
    filter_upwards [eventually_entry_of_h1 hmean a ha, hbound a ha,
      hlo, hhi, hnextfree, hpair, eventually_ge_atTop (50:ℕ)]
      with n he hb hql hqu hnext hp hn hbad
    by_contra! hsmall
    obtain ⟨hentry, hlarge⟩ := he hbad hsmall
    have hp' : good a n ∨ good a (n-1) := by
      simpa only [good, psum, show n+1-1=n by omega, show n+1-2=n-1 by omega] using hp
    obtain ⟨q,hq⟩ := hp'.resolve_left hbad
    have hn0 : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
    have hr0 : (0:ℝ)<((n+1:ℕ):ℝ) := by positivity
    have hm0 : ((n-1:ℕ):ℝ)≠0 := by exact_mod_cast (by omega : n-1≠0)
    have hqreal : ((psum a (n-1):ℝ)/((n-1:ℕ):ℝ))/((n+1:ℕ):ℝ)
        = (q:ℝ)/((n+1:ℕ):ℝ) := by
      rw [hq, Nat.cast_mul, mul_div_cancel_left₀ _ hm0]
    rw [hqreal] at hql hqu
    have eql : 77*(n+1)<100*q := by
      have hh := (lt_div_iff₀ hr0).mp hql
      exact_mod_cast (show (77:ℝ)*((n+1:ℕ):ℝ)<100*(q:ℝ) by nlinarith)
    have equ : 100*q<81*(n+1) := by
      have hh := (div_lt_iff₀ hr0).mp hqu
      exact_mod_cast (show (100:ℝ)*(q:ℝ)<81*((n+1:ℕ):ℝ) by nlinarith)
    have exl : 88*(n+1)<100*a n := by
      have hh := (le_div_iff₀ hn0).mp hb.1
      have hnr : (50:ℝ)≤n := by exact_mod_cast hn
      exact_mod_cast (show (88:ℝ)*((n+1:ℕ):ℝ)<100*(a n:ℝ) by
        push_cast
        nlinarith)
    have hnf : ∀ k, 1≤k → k<n+1 → a k≠n+1 := by
      intro k hk hkn eq
      exact hentry.2 (mem_seen.mpr ⟨k,hk,by omega,eq⟩)
    have eyl : 10*a (n+1)<11*(n+1) := by
      have hh := (div_lt_iff₀ hr0).mp (hnext hnf)
      exact_mod_cast (show (10:ℝ)*(a (n+1):ℝ)<11*((n+1:ℕ):ℝ) by nlinarith)
    have hs1 : psum a n = psum a (n-1)+a n := by
      have hh : psum a ((n-1)+1) = psum a (n-1)+a ((n-1)+1) :=
        sum_Icc_succ_top (by omega) _
      simpa only [show n-1+1=n by omega] using hh
    have hs2 : psum a (n+1) = psum a n+a (n+1) := sum_Icc_succ_top (by omega) _
    have hdiv : n+1 ∣ (n-1)*q+a n+a (n+1) := by
      have hh := hentry.1
      change n+1 ∣ psum a (n+1) at hh
      simpa only [hs2,hs1,hq] using hh
    exact A243700NoCollision.no_collision_at_index n q (a n) (a (n+1))
      (by omega) hdiv eql equ exl (by omega) hlarge eyl
  filter_upwards [lower_bad, hfree a ha ε hε, eventually_ge_atTop (1:ℕ)]
    with n hl hu hn hb
  have hratio : (1:ℝ)≤(a n:ℝ)/n := by
    apply (le_div_iff₀ (by exact_mod_cast (by omega : 0<n))).mpr
    simpa using (show (n:ℝ)≤a n by exact_mod_cast hl hb)
  have hupper := hu (bad_free n hb)
  rw [abs_lt]
  constructor <;> linarith

end A243700H3FromPotential

namespace A243700GoodRuns

/-- A real endpoint estimate for an integer quotient that increases by at least
one at every step of a good interval. This is a private draft, not Lean-checked. -/
lemma length_le_twenty_eta
    (q : ℕ → ℕ) {u v : ℕ} (huv : u ≤ v) {c eta : ℝ}
    (hc : c ≤ 4 / 5) (heta : eta ≤ 1 / 20)
    (hstep : ∀ j, u ≤ j → j < v → q j + 1 ≤ q (j + 1))
    (hlower : (c - eta) * u ≤ (q u : ℝ))
    (hupper : (q v : ℝ) ≤ (c + eta) * v) :
    (v : ℝ) - u ≤ 20 * eta * u := by
  have hlin : ∀ k, u ≤ k → k ≤ v → q u + (k - u) ≤ q k := by
    intro k huk
    induction k, huk using Nat.le_induction with
    | base => simp
    | succ k huk ih =>
        intro hkv
        have hprev := ih (by omega)
        have hnext := hstep k huk (by omega)
        omega
  have hcount : (q u : ℝ) + ((v - u : ℕ) : ℝ) ≤ q v := by
    exact_mod_cast hlin v huv le_rfl
  rw [Nat.cast_sub huv] at hcount
  have hnonneg : (0 : ℝ) ≤ (v : ℝ) - u := sub_nonneg.mpr (by exact_mod_cast huv)
  have hcoeff : (1 / 10 : ℝ) ≤ 1 - c - eta := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcoeff hnonneg
  nlinarith

/-- The coarse lower bound forces a strict increase of consecutive integral
quotients. The recurrence and every inequality are stated over the reals. -/
lemma quotient_increases {j a r s : ℕ} (hj : 0 < j)
    (hlower : (9 / 10 : ℝ) * j ≤ a)
    (hprev : (r : ℝ) ≤ (17 / 20 : ℝ) * ((j : ℝ) - 1))
    (hrec : (a : ℝ) + ((j : ℝ) - 1) * r = (j : ℝ) * s) :
    r + 1 ≤ s := by
  by_contra h
  have hs : s ≤ r := by omega
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hsr : (s : ℝ) ≤ r := by exact_mod_cast hs
  have hmul := mul_le_mul_of_nonneg_left hsr hjr.le
  nlinarith

end A243700GoodRuns
namespace A243700FreeUpper

open OMA.S_oeis_a243700 Filter Finset
open scoped Topology

theorem free_eventually_upper {a : ℕ → ℕ} (ha : IsA243700 a)
    (hmean : Tendsto
      (fun n : ℕ => ((∑ k ∈ Icc 1 n, a k : ℕ) : ℝ) / (n : ℝ)^2)
      atTop (𝓝 (1 / 2 + Real.sqrt 3 / 6)))
    (hlower : ∀ᶠ n : ℕ in atTop, (9 / 10 : ℝ) ≤ (a n : ℝ) / n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop,
      (∀ k : ℕ, 1 ≤ k → k < i → a k ≠ i) →
      (a i : ℝ) / i < 1 + ε := by
  classical
  intro ε hε
  let S (n : ℕ) : ℕ := ∑ k ∈ Icc 1 n, a k
  let q (n : ℕ) : ℕ := S n / n
  let c : ℝ := 1 / 2 + Real.sqrt 3 / 6
  let eta : ℝ := min (1 / 20) (ε / 160)
  have heta : 0 < eta := lt_min (by norm_num) (by positivity)
  have heta₁ : eta ≤ 1 / 20 := min_le_left _ _
  have heta₂ : eta ≤ ε / 160 := min_le_right _ _
  have hc : c ≤ 4 / 5 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hn := Real.sqrt_nonneg (3 : ℝ)
    dsimp [c]
    nlinarith
  have hlim : Tendsto (fun n : ℕ => (S n : ℝ) / (n : ℝ)^2) atTop (𝓝 c) := hmean
  have hclose : ∀ᶠ n : ℕ in atTop, |(S n : ℝ) / (n : ℝ)^2 - c| < eta := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hlim) eta heta
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hclose.and hlower)
  have quotient_bounds {n : ℕ} (hn : N ≤ n) (hnpos : 0 < n) (hg : n ∣ S n) :
      (c - eta) * n ≤ (q n : ℝ) ∧ (q n : ℝ) ≤ (c + eta) * n := by
    have hnreal : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hnorm : (q n : ℝ) / n = (S n : ℝ) / (n : ℝ)^2 := by
      dsimp [q]
      rw [Nat.cast_div_charZero hg, div_div, pow_two]
    have habs := abs_lt.mp (hN n hn).1
    constructor
    · apply le_of_lt
      apply (lt_div_iff₀ hnreal).mp
      rw [hnorm]
      linarith
    · apply le_of_lt
      apply (div_lt_iff₀ hnreal).mp
      rw [hnorm]
      linarith
  have step {j : ℕ} (hj : N ≤ j) (hjpos : 0 < j)
      (hg : j ∣ S j) (hg' : j + 1 ∣ S (j + 1)) : q j + 1 ≤ q (j + 1) := by
    have he₀ : j * q j = S j := Nat.mul_div_cancel' hg
    have he₁ : (j + 1) * q (j + 1) = S (j + 1) := Nat.mul_div_cancel' hg'
    have hs : S (j + 1) = S j + a (j + 1) := by
      exact sum_Icc_succ_top (by omega) _
    have he : a (j + 1) + j * q j = (j + 1) * q (j + 1) := by omega
    apply A243700GoodRuns.quotient_increases (j := j + 1) (a := a (j + 1)) (by omega)
    · exact (le_div_iff₀ (by positivity : (0 : ℝ) < (j + 1 : ℕ))).mp
        (hN (j + 1) (by omega)).2
    · have hq := (quotient_bounds hj hjpos hg).2
      have hmul := mul_le_mul_of_nonneg_right
        (show c + eta ≤ (17 / 20 : ℝ) by linarith) (Nat.cast_nonneg (α := ℝ) j)
      push_cast
      linarith
    · have heR : (a (j + 1) : ℝ) + (j : ℝ) * (q j : ℝ) =
          ((j : ℝ) + 1) * (q (j + 1) : ℝ) := by exact_mod_cast he
      simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using heR
  obtain ⟨K, hK⟩ := exists_nat_gt (8 / ε)
  refine eventually_atTop.2 ⟨max 2 (max N K), ?_⟩
  intro i hi hfree
  have hi₂ : 2 ≤ i := le_trans (le_max_left _ _) hi
  have hiN : N ≤ i := by omega
  have hiK : K ≤ i := by omega
  have hip : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi₂
  have hsize : (8 : ℝ) ≤ ε * i := by
    have hiK' : (K : ℝ) ≤ i := by exact_mod_cast hiK
    have hquot : 8 / ε ≤ (i : ℝ) := hK.le.trans hiK'
    have hmul := (div_le_iff₀ hε).mp hquot
    nlinarith
  apply (div_lt_iff₀ hip).2
  let x := a i
  by_cases hsmall : x ≤ i + 1
  · have hx : (a i : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast hsmall
    nlinarith
  have hxlarge : i + 2 ≤ x := by omega
  have allgood {t : ℕ} (hit : i < t) (htx : t < x) : t ∣ S t := by
    by_contra hbad
    have htfree : ∀ k : ℕ, 1 ≤ k → k < i → a k ≠ t := by
      intro k hk _ heq
      have hv := ha.1.2.2.2.2 k hk
      exact hbad (heq ▸ hv)
    have hle := A243700Greedy.le_of_fresh_large ha hi₂ hfree hit htfree
    dsimp [x] at htx
    omega
  have hgu : i + 1 ∣ S (i + 1) := allgood (by omega) (by omega)
  have hgv : x - 1 ∣ S (x - 1) := allgood (by omega) (by omega)
  have hrun := A243700GoodRuns.length_le_twenty_eta q
    (u := i + 1) (v := x - 1) (by omega) hc heta₁
    (fun j hju hjv => step (by omega) (by omega)
      (allgood (by omega) (by omega)) (allgood (by omega) (by omega)))
    (quotient_bounds (by omega) (by omega) hgu).1
    (quotient_bounds (by omega) (by omega) hgv).2
  rw [Nat.cast_sub (by omega : 1 ≤ x)] at hrun
  push_cast at hrun
  have hmul := mul_le_mul_of_nonneg_right
    (show 20 * eta ≤ ε / 8 by linarith) (show (0 : ℝ) ≤ (i : ℝ) + 1 by positivity)
  have hpos := mul_nonneg hε.le (show (0 : ℝ) ≤ (i : ℝ) - 1 by linarith)
  change (x : ℝ) < (1 + ε) * i
  nlinarith

end A243700FreeUpper

namespace A243700H1H4

open Filter

theorem h3_of_h1_h4 (h1 : OMA.R_oeis_a243700_R1.H1)
    (h4 : OMA.R_oeis_a243700_R1.H4) : OMA.R_oeis_a243700_R1.H3 := by
  apply A243700H3FromPotential.h3_of_h1_h4_and_free_upper h1 h4
  intro a ha
  apply A243700FreeUpper.free_eventually_upper ha
  · simpa only [add_comm] using h1 a ha
  · exact (h4 a ha).mono (fun _ hn => hn.1)

/-- A conditional reduction with only the quadratic mean and the coarse bounds.
It does not prove either remaining hypothesis. -/
theorem main : OMA.R_oeis_a243700_R1.H1 → OMA.R_oeis_a243700_R1.H4 →
    type_of% @OMA.S_oeis_a243700.main := by
  intro h1 h4
  exact OMA.R_oeis_a243700_R1.main h1 (A243700Result.h2_of_h1 h1)
    (h3_of_h1_h4 h1 h4) h4

end A243700H1H4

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


namespace A243700LowerFromWindows

open Filter Finset
open scoped Topology

/-- Endpoint control for an integer quotient increasing on a good interval. -/
private lemma run_bound (q : ℕ → ℕ) {u v : ℕ} (huv : u ≤ v)
    {c eta : ℝ} (hc : c ≤ 4 / 5) (heta : eta ≤ 1 / 20)
    (hstep : ∀ j, u ≤ j → j < v → q j + 1 ≤ q (j + 1))
    (hlower : (c - eta) * u ≤ (q u : ℝ))
    (hupper : (q v : ℝ) ≤ (c + eta) * v) :
    (v : ℝ) - u ≤ 20 * eta * u := by
  have hlin : ∀ k, u ≤ k → k ≤ v → q u + (k - u) ≤ q k := by
    intro k huk
    induction k, huk using Nat.le_induction with
    | base => simp
    | succ k huk ih =>
        intro hkv
        have hprev := ih (by omega)
        have hnext := hstep k huk (by omega)
        omega
  have hcount : (q u : ℝ) + ((v - u : ℕ) : ℝ) ≤ q v := by
    exact_mod_cast hlin v huv le_rfl
  rw [Nat.cast_sub huv] at hcount
  have hnonneg : (0 : ℝ) ≤ (v : ℝ) - u := sub_nonneg.mpr (by exact_mod_cast huv)
  have hcoeff : (1 / 10 : ℝ) ≤ 1 - c - eta := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcoeff hnonneg
  nlinarith

/-- A mean below `4/5` and good exit windows imply the asymptotic lower bound
at every index. The window assumptions are purely local; no global H4 bound
is assumed. The prefix values must be injective only on positive indices. -/
theorem eventually_lower_of_exit_windows {a : ℕ → ℕ}
    (hinj : ∀ i j, 1 ≤ i → 1 ≤ j → a i = a j → i = j)
    (c : ℝ) (hc : c ≤ 4 / 5)
    (hmean : Tendsto (fun n : ℕ =>
      ((∑ k ∈ Icc 1 n, a k : ℕ) : ℝ) / (n : ℝ)^2) atTop (𝓝 c))
    (hwindow : ∀ n : ℕ, 1 ≤ n → ∀ j : ℕ, a n < j → j < n →
      j ∣ ∑ k ∈ Icc 1 j, a k ∧ j ≤ a j) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      1 - ε < (a n : ℝ) / n := by
  classical
  intro ε hε
  let S (n : ℕ) : ℕ := ∑ k ∈ Icc 1 n, a k
  let q (n : ℕ) : ℕ := S n / n
  let eta : ℝ := min (1 / 20) (ε / 40)
  have heta : 0 < eta := lt_min (by norm_num) (by positivity)
  have heta₁ : eta ≤ 1 / 20 := min_le_left _ _
  have heta₂ : eta ≤ ε / 40 := min_le_right _ _
  have hclose : ∀ᶠ n : ℕ in atTop, |(S n : ℝ) / (n : ℝ)^2 - c| < eta := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hmean) eta heta
  obtain ⟨N, hN⟩ := eventually_atTop.1 hclose
  have quotient_bounds {j : ℕ} (hjN : N ≤ j) (hj : 0 < j) (hg : j ∣ S j) :
      (c - eta) * j ≤ (q j : ℝ) ∧ (q j : ℝ) ≤ (c + eta) * j := by
    have hjr : (0 : ℝ) < j := by exact_mod_cast hj
    have he : (q j : ℝ) / j = (S j : ℝ) / (j : ℝ)^2 := by
      dsimp [q]
      rw [Nat.cast_div_charZero hg, div_div, pow_two]
    have hh := abs_lt.mp (hN j hjN)
    constructor
    · apply le_of_lt
      apply (lt_div_iff₀ hjr).mp
      rw [he]
      linarith
    · apply le_of_lt
      apply (div_lt_iff₀ hjr).mp
      rw [he]
      linarith
  have hi : Function.Injective (fun n : ℕ => a (n + 1)) := by
    intro i j he
    have hh := hinj (i + 1) (j + 1) (by omega) (by omega) he
    omega
  obtain ⟨L, hL⟩ := eventually_atTop.1
    (hi.nat_tendsto_atTop.eventually (eventually_ge_atTop (max N 1)))
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / ε)
  refine eventually_atTop.2 ⟨max (L + 1) (max K 1), ?_⟩
  intro n hn
  have hnp : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hnp
  have hat : max N 1 ≤ a n := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hL (n - 1) (by omega)
  have hlarge : (4 : ℝ) < ε * n := by
    have hnK : (K : ℝ) ≤ n := by exact_mod_cast (show K ≤ n by omega)
    have hh := (div_lt_iff₀ hε).mp (hK.trans_le hnK)
    nlinarith
  apply (lt_div_iff₀ hnr).2
  by_cases hshort : n ≤ a n + 2
  · have hh : (n : ℝ) ≤ (a n : ℝ) + 2 := by exact_mod_cast hshort
    nlinarith
  have htpos : 0 < a n := by omega
  have step {j : ℕ} (htj : a n < j) (hjn : j + 1 < n) : q j + 1 ≤ q (j + 1) := by
    obtain ⟨hg, _⟩ := hwindow n (by omega) j htj (by omega)
    obtain ⟨hg', halower⟩ := hwindow n (by omega) (j + 1) (by omega) hjn
    have he₀ : j * q j = S j := Nat.mul_div_cancel' hg
    have he₁ : (j + 1) * q (j + 1) = S (j + 1) := Nat.mul_div_cancel' hg'
    have hs : S (j + 1) = S j + a (j + 1) := sum_Icc_succ_top (by omega) _
    have hq := (quotient_bounds (by omega) (by omega) hg).2
    have hqj : q j < j := by
      have hmul := mul_lt_mul_of_pos_right
        (show c + eta < 1 by linarith) (show (0 : ℝ) < j by exact_mod_cast (show 0 < j by omega))
      simp only [one_mul] at hmul
      exact_mod_cast hq.trans_lt hmul
    by_contra h
    have hsmall : q (j + 1) ≤ q j := by omega
    have hmul := Nat.mul_le_mul_left (j + 1) hsmall
    nlinarith only [hmul, he₀, he₁, hs, halower, hqj]
  have hgu := (hwindow n (by omega) (a n + 1) (by omega) (by omega)).1
  have hgv := (hwindow n (by omega) (n - 1) (by omega) (by omega)).1
  have hrun := run_bound q (u := a n + 1) (v := n - 1) (by omega) hc heta₁
    (fun j hju hjv => step (by omega) (by omega))
    (quotient_bounds (by omega) (by omega) hgu).1
    (quotient_bounds (by omega) (by omega) hgv).2
  rw [Nat.cast_sub (by omega : 1 ≤ n)] at hrun
  push_cast at hrun
  have hmul := mul_le_mul_of_nonneg_right
    (show 20 * eta ≤ ε / 2 by linarith) (show (0 : ℝ) ≤ (a n : ℝ) + 1 by positivity)
  have hatn : (a n : ℝ) + 1 ≤ n := by exact_mod_cast (show a n + 1 ≤ n by omega)
  have hscale := mul_le_mul_of_nonneg_left hatn (show 0 ≤ ε / 2 by positivity)
  nlinarith

end A243700LowerFromWindows
namespace A243700LowerFromMean

open OMA.S_oeis_a243700 Filter
open scoped Topology

theorem lower_of_mean (h1 : OMA.R_oeis_a243700_R1.H1)
    {a : ℕ → ℕ} (ha : IsA243700 a) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      1 - ε < (a n : ℝ) / n := by
  apply A243700LowerFromWindows.eventually_lower_of_exit_windows
    ha.1.2.2.2.1 (1 / 2 + Real.sqrt 3 / 6)
  · have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hp := Real.sqrt_nonneg (3 : ℝ)
    nlinarith
  · simpa only [add_comm] using h1 a ha
  · intro n hn j htj hjn
    exact A243700ExitWindow.exit_window_good ha hn htj hjn

theorem coarse_lower_of_mean (h1 : OMA.R_oeis_a243700_R1.H1)
    {a : ℕ → ℕ} (ha : IsA243700 a) :
    ∀ᶠ n : ℕ in atTop, (9 / 10 : ℝ) ≤ (a n : ℝ) / n := by
  filter_upwards [lower_of_mean h1 ha (1 / 10) (by norm_num)] with n hn
  linarith

end A243700LowerFromMean



namespace A243700FreeUnboundedMean

open OMA.S_oeis_a243700 Filter Finset
open scoped Topology

/-- Any mean limit strictly below one forces arbitrarily late indices that
have not been chosen before their own rank. No coarse bound is required. -/
theorem free_unbounded_of_mean (a : ℕ → ℕ) (ha : IsA243700 a)
    (c : ℝ) (hc : c < 1)
    (hmean : Tendsto (fun n : ℕ =>
      ((∑ k ∈ Icc 1 n, a k : ℕ) : ℝ) / (n : ℝ)^2) atTop (𝓝 c)) :
    ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧
      ∀ k : ℕ, 1 ≤ k → k < n → a k ≠ n := by
  classical
  by_contra! h
  obtain ⟨N, hN⟩ := h
  have inj := ha.1.2.2.2.1
  have valgood := ha.1.2.2.2.2
  let S (n : ℕ) : ℕ := ∑ k ∈ Icc 1 n, a k
  let q (n : ℕ) : ℕ := S n / n
  have hg (n : ℕ) (hn : N ≤ n) : n ∣ S n := by
    obtain ⟨k, hk, _, heq⟩ := hN n hn
    exact heq ▸ valgood k hk
  have hinj : Function.Injective (fun n : ℕ => a (n + 1)) := by
    intro i j heq
    have hh := inj (i + 1) (j + 1) (by omega) (by omega) heq
    omega
  obtain ⟨L, hL⟩ := eventually_atTop.1
    (hinj.nat_tendsto_atTop.eventually (eventually_ge_atTop N))
  have hlarge (n : ℕ) (hn : L ≤ n) : n + 1 < a (n + 1) := by
    obtain ⟨k, hk, hka, heq⟩ := hN (a (n + 1)) (hL n hn)
    have hh := inj k (n + 1) hk (by omega) heq
    omega
  let theta : ℝ := (1 + c) / 2
  have hct : c < theta := by dsimp [theta]; linarith
  have ht : theta < 1 := by dsimp [theta]; linarith
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hmean.eventually_lt_const hct)
  let K := max 1 (max N (max M L))
  have qbound (n : ℕ) (hn : K ≤ n) : (q n : ℝ) < theta * n := by
    have hnpos : 0 < n := by dsimp [K] at hn; omega
    have hnreal : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hgood := hg n (by dsimp [K] at hn; omega)
    have hnorm : (q n : ℝ) / n = (S n : ℝ) / (n : ℝ)^2 := by
      dsimp [q]
      rw [Nat.cast_div_charZero hgood, div_div, pow_two]
    have hh : (q n : ℝ) / n < theta := by
      rw [hnorm]
      exact hM n (by dsimp [K] at hn; omega)
    exact (div_lt_iff₀ hnreal).mp hh
  have step (n : ℕ) (hn : K ≤ n) : q n + 1 ≤ q (n + 1) := by
    have hb := qbound n hn
    have hqn : q n < n := by
      have hh := mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg (α := ℝ) n)
      simp only [one_mul] at hh
      exact_mod_cast hb.trans_le hh
    have hlarge' := hlarge n (by dsimp [K] at hn; omega)
    have he₀ : n * q n = S n := Nat.mul_div_cancel' (hg n (by dsimp [K] at hn; omega))
    have he₁ : (n + 1) * q (n + 1) = S (n + 1) :=
      Nat.mul_div_cancel' (hg (n + 1) (by dsimp [K] at hn; omega))
    have hs : S (n + 1) = S n + a (n + 1) := sum_Icc_succ_top (by omega) _
    by_contra! hsmall
    have hsmall' : q (n + 1) ≤ q n := by omega
    have hmul := Nat.mul_le_mul_left (n + 1) hsmall'
    nlinarith only [hmul, he₀, he₁, hs, hlarge', hqn]
  have growth : ∀ n : ℕ, K ≤ n → n ≤ q n + K := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => omega
    | succ n hn ih =>
        have hh := step n hn
        omega
  obtain ⟨J, hJ⟩ := exists_nat_gt ((K : ℝ) / (1 - theta))
  let n := max K J
  have hnK : K ≤ n := le_max_left _ _
  have hnJ : (J : ℝ) ≤ n := by exact_mod_cast (le_max_right K J)
  have hbig := (div_lt_iff₀ (by linarith : 0 < 1 - theta)).mp (hJ.trans_le hnJ)
  have hgrowth : (n : ℝ) ≤ (q n : ℝ) + K := by exact_mod_cast growth n hnK
  have hbound := qbound n hnK
  nlinarith

end A243700FreeUnboundedMean

namespace A243700StrictAbove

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


end A243700StrictAbove

namespace A243700StrictAbove

open A243700Local A243700H3FromPotential OMA.S_oeis_a243700 Filter Finset
open scoped Topology

/-- Isolated from the previously checked potential argument, with the now-proved
lower bound supplied from H1. No upper bound is assumed. -/
theorem eventually_bad_lower (hmean : OMA.R_oeis_a243700_R1.H1)
    {a : ℕ → ℕ} (ha : IsA243700 a) :
    ∀ᶠ n in atTop, ¬ good a n → n ≤ a n := by
  classical
  have hfree (b : ℕ → ℕ) (hb : IsA243700 b) :=
    A243700FreeUpper.free_eventually_upper hb (by simpa only [add_comm] using hmean b hb)
      (A243700LowerFromMean.coarse_lower_of_mean hmean hb)
  have vg : ∀ k ≥ 1, good a (a k) := ha.1.2.2.2.2
  have bad_free (n : ℕ) (hn : ¬good a n) : ∀ k, 1≤k → k<n → a k≠n := by
    intro k hk _ eq
    exact hn (eq ▸ vg k hk)
  let c : ℝ := Real.sqrt 3/6+1/2
  have hc : (77/100:ℝ)<c ∧ c<(81/100:ℝ) := by
    have hsq := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    have hnn := Real.sqrt_nonneg (3:ℝ)
    dsimp [c]
    constructor <;> nlinarith
  have hqlim : Tendsto
      (fun n : ℕ => ((psum a (n-1):ℝ)/((n-1:ℕ):ℝ))/((n+1:ℕ):ℝ))
      atTop (𝓝 c) := by
    have hh := (OMA.R_oeis_a243700_R1.shiftedMean (hmean a ha) 2).comp
      (tendsto_add_atTop_nat 1)
    convert hh using 1
    funext n
    simp only [Function.comp_apply, show n+1-2=n-1 by omega, div_div]
    rfl
  have hlo := hqlim.eventually_const_lt hc.1
  have hhi := hqlim.eventually_lt_const hc.2
  have hnextfree := (tendsto_add_atTop_nat 1).eventually (hfree a ha (1/10) (by norm_num))
  have hpair := (tendsto_add_atTop_nat 1).eventually (A243700Result.h2_of_h1 hmean a ha)
  have lower_bad : ∀ᶠ n in atTop, ¬good a n → n≤a n := by
    filter_upwards [eventually_entry_of_h1 hmean a ha, A243700LowerFromMean.coarse_lower_of_mean hmean ha,
      hlo, hhi, hnextfree, hpair, eventually_ge_atTop (50:ℕ)]
      with n he hb hql hqu hnext hp hn hbad
    by_contra! hsmall
    obtain ⟨hentry, hlarge⟩ := he hbad hsmall
    have hp' : good a n ∨ good a (n-1) := by
      simpa only [good, psum, show n+1-1=n by omega, show n+1-2=n-1 by omega] using hp
    obtain ⟨q,hq⟩ := hp'.resolve_left hbad
    have hn0 : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
    have hr0 : (0:ℝ)<((n+1:ℕ):ℝ) := by positivity
    have hm0 : ((n-1:ℕ):ℝ)≠0 := by exact_mod_cast (by omega : n-1≠0)
    have hqreal : ((psum a (n-1):ℝ)/((n-1:ℕ):ℝ))/((n+1:ℕ):ℝ)
        = (q:ℝ)/((n+1:ℕ):ℝ) := by
      rw [hq, Nat.cast_mul, mul_div_cancel_left₀ _ hm0]
    rw [hqreal] at hql hqu
    have eql : 77*(n+1)<100*q := by
      have hh := (lt_div_iff₀ hr0).mp hql
      exact_mod_cast (show (77:ℝ)*((n+1:ℕ):ℝ)<100*(q:ℝ) by nlinarith)
    have equ : 100*q<81*(n+1) := by
      have hh := (div_lt_iff₀ hr0).mp hqu
      exact_mod_cast (show (100:ℝ)*(q:ℝ)<81*((n+1:ℕ):ℝ) by nlinarith)
    have exl : 88*(n+1)<100*a n := by
      have hh := (le_div_iff₀ hn0).mp hb
      have hnr : (50:ℝ)≤n := by exact_mod_cast hn
      exact_mod_cast (show (88:ℝ)*((n+1:ℕ):ℝ)<100*(a n:ℝ) by
        push_cast
        nlinarith)
    have hnf : ∀ k, 1≤k → k<n+1 → a k≠n+1 := by
      intro k hk hkn eq
      exact hentry.2 (mem_seen.mpr ⟨k,hk,by omega,eq⟩)
    have eyl : 10*a (n+1)<11*(n+1) := by
      have hh := (div_lt_iff₀ hr0).mp (hnext hnf)
      exact_mod_cast (show (10:ℝ)*(a (n+1):ℝ)<11*((n+1:ℕ):ℝ) by nlinarith)
    have hs1 : psum a n = psum a (n-1)+a n := by
      have hh : psum a ((n-1)+1) = psum a (n-1)+a ((n-1)+1) :=
        sum_Icc_succ_top (by omega) _
      simpa only [show n-1+1=n by omega] using hh
    have hs2 : psum a (n+1) = psum a n+a (n+1) := sum_Icc_succ_top (by omega) _
    have hdiv : n+1 ∣ (n-1)*q+a n+a (n+1) := by
      have hh := hentry.1
      change n+1 ∣ psum a (n+1) at hh
      simpa only [hs2,hs1,hq] using hh
    exact A243700NoCollision.no_collision_at_index n q (a n) (a (n+1))
      (by omega) hdiv eql equ exl (by omega) hlarge eyl
  exact lower_bad

end A243700StrictAbove

namespace A243700StrictAbove

open A243700Local OMA.S_oeis_a243700 Filter Finset
open scoped Topology

theorem diagonal_of_mean (hmean : OMA.R_oeis_a243700_R1.H1) :
    OMA.R_oeis_a243700_R1.H3 := by
  intro a ha ε hε
  have hfree := A243700FreeUpper.free_eventually_upper ha
    (by simpa only [add_comm] using hmean a ha)
    (A243700LowerFromMean.coarse_lower_of_mean hmean ha)
  filter_upwards [eventually_bad_lower hmean ha, hfree ε hε,
    eventually_ge_atTop (1 : ℕ)] with n hl hu hn hb
  have hnfree : ∀ k, 1 ≤ k → k < n → a k ≠ n := by
    intro k hk _ he
    exact hb (he ▸ ha.1.2.2.2.2 k hk)
  have hrat : (1 : ℝ) ≤ (a n : ℝ) / n := by
    apply (le_div_iff₀ (by exact_mod_cast (show 0 < n by omega))).mpr
    simpa using (show (n : ℝ) ≤ a n by exact_mod_cast hl hb)
  rw [abs_lt]
  constructor <;> linarith [hu hnfree]

private lemma one_lt_of_lattice {b x : ℝ} {z : ℤ}
    (hb0 : 0 < b) (hb : b < 9 / 10) (hx : 9 / 10 ≤ x)
    (he : x = b + z) : 1 < x := by
  have hz0 : (0 : ℝ) < z := by linarith
  have hz : (1 : ℤ) ≤ z := by exact_mod_cast hz0
  have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz
  linarith

/-- At good indices the two possible integer residues are separated from one.
The quotient identities are credited to @perturbedmuffin's original R1. -/
theorem eventually_good_strict (hmean : OMA.R_oeis_a243700_R1.H1)
    {a : ℕ → ℕ} (ha : IsA243700 a) :
    ∀ᶠ n in atTop, good a n → n < a n := by
  let S (n : ℕ) : ℕ := ∑ k ∈ Icc 1 n, a k
  let c : ℝ := Real.sqrt 3 / 6 + 1 / 2
  have hc : (77 / 100 : ℝ) < c ∧ c < (81 / 100 : ℝ) := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hn := Real.sqrt_nonneg (3 : ℝ)
    dsimp [c]
    constructor <;> nlinarith
  have e₁ : ∀ᶠ n : ℕ in atTop,
      |(S (n - 1) : ℝ) / ((n - 1 : ℕ) : ℝ) / n - c| < 1 / 100 := by
    have ht := OMA.R_oeis_a243700_R1.shiftedMean
      (S := fun n => (S n : ℝ)) (c := c) (hmean a ha) 1
    simpa only [Real.dist_eq, div_div] using
      (Metric.tendsto_nhds.mp ht) (1 / 100) (by norm_num)
  have e₂ : ∀ᶠ n : ℕ in atTop,
      |(S (n - 2) : ℝ) / ((n - 2 : ℕ) : ℝ) / n - c| < 1 / 100 := by
    have ht := OMA.R_oeis_a243700_R1.shiftedMean
      (S := fun n => (S n : ℝ)) (c := c) (hmean a ha) 2
    simpa only [Real.dist_eq, div_div] using
      (Metric.tendsto_nhds.mp ht) (1 / 100) (by norm_num)
  have ef := OMA.R_oeis_a243700_R1.shiftedExceptionalRatios
    (Bad := fun n => ¬ n ∣ S n) (diagonal_of_mean hmean a ha) 1
    (1 / 100) (by norm_num)
  filter_upwards [A243700Result.h2_of_h1 hmean a ha,
    A243700LowerFromMean.coarse_lower_of_mean hmean ha,
    e₁, e₂, ef, eventually_gt_atTop (2 : ℕ)] with n hg hl h₁ h₂ hp hn hgood
  change (n - 1 ∣ S (n - 1)) ∨ (n - 2 ∣ S (n - 2)) at hg
  change n ∣ S n at hgood
  have hratio : (1 : ℝ) < (a n : ℝ) / n := by
    by_cases hprev : n - 1 ∣ S (n - 1)
    · obtain ⟨z, he⟩ := quotient_one a hn hgood hprev
      change (a n : ℝ) / n =
        (S (n - 1) : ℝ) / ((n - 1 : ℕ) : ℝ) / n + (z : ℝ) at he
      obtain ⟨hlo, hhi⟩ := abs_lt.mp h₁
      exact one_lt_of_lattice (by linarith [hc.1]) (by linarith [hc.2]) hl he
    · obtain ⟨z, he⟩ := quotient_two a hn hgood (hg.resolve_left hprev)
      change (a n : ℝ) / n =
        (2 * ((S (n - 2) : ℝ) / ((n - 2 : ℕ) : ℝ) / n)
          - (a (n - 1) : ℝ) / n) + (z : ℝ) at he
      obtain ⟨hlo, hhi⟩ := abs_lt.mp h₂
      obtain ⟨hplo, hphi⟩ := abs_lt.mp (hp hprev)
      exact one_lt_of_lattice (by linarith [hc.1]) (by linarith [hc.2]) hl he
  have hmul := (lt_div_iff₀ (by exact_mod_cast (show 0 < n by omega))).mp hratio
  exact_mod_cast (by simpa only [one_mul] using hmul : (n : ℝ) < a n)

theorem eventually_strict (hmean : OMA.R_oeis_a243700_R1.H1)
    {a : ℕ → ℕ} (ha : IsA243700 a) : ∀ᶠ n in atTop, n < a n := by
  filter_upwards [eventually_good_strict hmean ha,
    eventually_bad_lower hmean ha, eventually_ge_atTop (1 : ℕ)] with n hg hb hn
  by_cases hgood : good a n
  · exact hg hgood
  · have hle := hb hgood
    have hne : a n ≠ n := by
      intro he
      exact hgood (he ▸ ha.1.2.2.2.2 n hn)
    omega

/-- Once every selected value is strictly ahead of its index, every good value
that already lies below the current rank must already have been selected. -/
theorem stock_empty_of_strict_and_good_image {a : ℕ → ℕ}
    (hstrict : ∀ᶠ n in atTop, n < a n)
    (himage : ∀ t, 1 ≤ t → good a t → ∃ k, 1 ≤ k ∧ a k = t) :
    ∀ᶠ n in atTop, stock a n = ∅ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hstrict
  refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨htpos, htn, htgood, htnot⟩ := mem_stock.mp ht
  obtain ⟨k, hk, he⟩ := himage t htpos htgood
  have hkn : k ≤ n := by
    by_contra h
    have hh := hN k (by omega)
    omega
  exact htnot (mem_seen.mpr ⟨k, hk, hkn, he⟩)

theorem eventually_stock_empty (hmean : OMA.R_oeis_a243700_R1.H1)
    {a : ℕ → ℕ} (ha : IsA243700 a) : ∀ᶠ n in atTop, stock a n = ∅ := by
  apply stock_empty_of_strict_and_good_image (eventually_strict hmean ha)
  intro t ht hg
  apply A243700GoodImage.good_value_of_unbounded_free ha ?_ t ht hg
  apply A243700FreeUnboundedMean.free_unbounded_of_mean a ha
    (Real.sqrt 3 / 6 + 1 / 2) ?_ (hmean a ha)
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hp := Real.sqrt_nonneg (3 : ℝ)
  nlinarith

end A243700StrictAbove


namespace A243700GoodDensity

open A243700Local OMA.S_oeis_a243700 Filter Finset
open scoped Topology
attribute [local instance] Classical.propDecidable

/-- Under H1 the upper density of good indices is at most the mean constant.
This states an eventual bound with arbitrary error and does not assert that
the good-index density exists. -/
theorem eventually_good_count_upper (hmean : OMA.R_oeis_a243700_R1.H1)
    {a : ℕ → ℕ} (ha : IsA243700 a) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (((Icc 1 n).filter (good a)).card : ℝ) ≤
        (Real.sqrt 3 / 6 + 1 / 2 + ε) * n := by
  classical
  let c : ℝ := Real.sqrt 3 / 6 + 1 / 2
  let q (j : ℕ) : ℕ := psum a j / j
  have hc : 0 < c ∧ c < 1 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hp := Real.sqrt_nonneg (3 : ℝ)
    dsimp [c]
    constructor <;> nlinarith
  have hnorm {j : ℕ} (hg : good a j) :
      (q j : ℝ) / j = (psum a j : ℝ) / (j : ℝ)^2 := by
    dsimp [q]
    rw [Nat.cast_div_charZero hg, div_div, pow_two]
  have hsmall := (hmean a ha).eventually_lt_const hc.2
  have hclose := (hmean a ha).eventually_lt_const
    (show c < c + ε / 2 by linarith)
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((A243700StrictAbove.eventually_strict hmean ha).and (hsmall.and hclose))
  let N := max K 1
  have qlt {i : ℕ} (hi : N ≤ i) (hg : good a i) : q i < i := by
    have hip : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by dsimp [N] at hi; omega)
    have hh : (q i : ℝ) / i < 1 := by
      rw [hnorm hg]
      exact (hK i (by dsimp [N] at hi; omega)).2.1
    exact_mod_cast (by simpa only [one_mul] using (div_lt_iff₀ hip).mp hh : (q i : ℝ) < i)
  have qstrict {i j : ℕ} (hi : N ≤ i) (hij : i < j)
      (hgi : good a i) (hgj : good a j) : q i < q j := by
    have grow : ∀ l : ℕ, i ≤ l → psum a i + (l - i) * (i + 1) ≤ psum a l := by
      intro l hil
      induction l, hil using Nat.le_induction with
      | base => simp
      | succ l hil ih =>
          have hnext := (hK (l + 1) (by dsimp [N] at hi; omega)).1
          have hs : psum a (l + 1) = psum a l + a (l + 1) :=
            sum_Icc_succ_top (by dsimp [N] at hi; omega) _
          rw [show l + 1 - i = (l - i) + 1 by omega, Nat.add_mul]
          nlinarith
    have hsum := grow j hij.le
    have hei : i * q i = psum a i := Nat.mul_div_cancel' hgi
    have hej : j * q j = psum a j := Nat.mul_div_cancel' hgj
    have hqi := qlt hi hgi
    have hdiff : j - i + i = j := Nat.sub_add_cancel hij.le
    by_contra h
    have hq : q j ≤ q i := by omega
    have hm := Nat.mul_le_mul_left j hq
    have hp : 0 < j - i := Nat.sub_pos_of_lt hij
    have hb : i * q i + (j - i) * (i + 1) ≤ j * q i := by
      nlinarith [hsum]
    have he : j * q i = i * q i + (j - i) * q i := by
      calc
        j * q i = (j - i + i) * q i := congrArg (fun t => t * q i) hdiff.symm
        _ = i * q i + (j - i) * q i := by ring
    have hprod := Nat.mul_lt_mul_of_pos_left (show q i < i + 1 by omega) hp
    omega
  have qb {n i : ℕ} (hi : N ≤ i) (hin : i ≤ n) (hg : good a i) :
      (q i : ℝ) ≤ (c + ε / 2) * n := by
    have hip : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by dsimp [N] at hi; omega)
    have hh : (q i : ℝ) / i < c + ε / 2 := by
      rw [hnorm hg]
      exact (hK i (by dsimp [N] at hi; omega)).2.2
    have him : (i : ℝ) ≤ n := by exact_mod_cast hin
    exact ((div_lt_iff₀ hip).mp hh).le.trans
      (mul_le_mul_of_nonneg_left him (by linarith [hc.1]))
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * ((N : ℝ) + 1) / ε)
  refine eventually_atTop.2 ⟨max N M, ?_⟩
  intro n hn
  let A := (Icc 1 n).filter (fun i => N ≤ i ∧ good a i)
  let bound := ⌊(c + ε / 2) * n⌋₊
  have hcard : A.card ≤ bound + 1 := by
    have hh : A.card ≤ (range (bound + 1)).card :=
      card_le_card_of_injOn q (by
        intro i hi
        obtain ⟨hiI, hiN, hg⟩ := mem_filter.mp hi
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (qb hiN (mem_Icc.mp hiI).2 hg))))
        (by
          intro i hi j hj he
          obtain ⟨_, hiN, hgi⟩ := mem_filter.mp hi
          obtain ⟨_, hjN, hgj⟩ := mem_filter.mp hj
          rcases lt_trichotomy i j with hij | hij | hij
          · exact False.elim ((qstrict hiN hij hgi hgj).ne he)
          · exact hij
          · exact False.elim ((qstrict hjN hij hgj hgi).ne he.symm))
    simpa only [card_range] using hh
  have hcover : (Icc 1 n).filter (good a) ⊆ range N ∪ A := by
    intro i hi
    obtain ⟨hiI, hg⟩ := mem_filter.mp hi
    by_cases h : i < N
    · exact mem_union_left _ (mem_range.mpr h)
    · exact mem_union_right _ (mem_filter.mpr ⟨hiI, by omega, hg⟩)
  have htotal : ((Icc 1 n).filter (good a)).card ≤ N + bound + 1 := by
    have hh := (card_le_card hcover).trans (card_union_le _ _)
    simp only [card_range] at hh
    omega
  have htotalR : (((Icc 1 n).filter (good a)).card : ℝ) ≤ N + bound + 1 := by
    exact_mod_cast htotal
  have hfloor : (bound : ℝ) ≤ (c + ε / 2) * n := Nat.floor_le (by positivity)
  have hMn : (M : ℝ) ≤ n := by exact_mod_cast (show M ≤ n by omega)
  have hsize := (div_lt_iff₀ hε).mp (hM.trans_le hMn)
  change (((Icc 1 n).filter (good a)).card : ℝ) ≤ (c + ε) * n
  nlinarith

/-- Thus bad indices have lower density at least `1-c`, without assuming a
density limit. -/
theorem eventually_bad_count_lower (hmean : OMA.R_oeis_a243700_R1.H1)
    {a : ℕ → ℕ} (ha : IsA243700 a) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (1 / 2 - Real.sqrt 3 / 6 - ε) * n ≤
        (((Icc 1 n).filter (fun i => ¬ good a i)).card : ℝ) := by
  classical
  filter_upwards [eventually_good_count_upper hmean ha ε hε] with n hn
  have hh := card_filter_add_card_filter_not (s := Icc 1 n) (good a)
  have hsum : ((Icc 1 n).filter (good a)).card +
      ((Icc 1 n).filter (fun i => ¬ good a i)).card = n := by
    simpa using hh
  have hsumR : (((Icc 1 n).filter (good a)).card : ℝ) +
      (((Icc 1 n).filter (fun i => ¬ good a i)).card : ℝ) = n := by exact_mod_cast hsum
  linarith

end A243700GoodDensity

#print axioms A243700GoodDensity.eventually_good_count_upper
#print axioms A243700GoodDensity.eventually_bad_count_lower
