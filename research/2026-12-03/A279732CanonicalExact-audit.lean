import OMAReductions.R_oeis_a279732_R1

/- Private development of the deterministic triangular mechanism from
   minimumnz's reduction of OEIS A279732. This does not prove infinitely many zeros. -/

namespace A279732Canonical

def tri (n : ℕ) : ℕ := n * (n + 1) / 2

lemma two_tri (n : ℕ) : 2 * tri n = n * (n + 1) := by
  have h : 2 ∣ n * (n + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self n)
  exact Nat.mul_div_cancel' h

@[simp] lemma tri_zero : tri 0 = 0 := by norm_num [tri]

lemma tri_succ (n : ℕ) : tri (n + 1) = tri n + n + 1 := by
  have h := two_tri n
  have h' := two_tri (n + 1)
  nlinarith

lemma le_tri (n : ℕ) : n ≤ tri n := by
  have h := two_tri n
  nlinarith [Nat.mul_self_le_mul_self (show 1 ≤ n + 1 by omega)]

lemma tri_strictMono : StrictMono tri := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [tri_succ]
  omega

def rank (x : ℕ) : ℕ := Nat.findGreatest (fun b => tri b ≤ x) x
def rem (x : ℕ) : ℕ := x - tri (rank x)

lemma rank_tri_le (x : ℕ) : tri (rank x) ≤ x := by
  exact Nat.findGreatest_spec (P := fun b => tri b ≤ x) (m := 0)
    (Nat.zero_le x) (by simp)

lemma lt_tri_rank_succ (x : ℕ) : x < tri (rank x + 1) := by
  by_contra h
  have ht : tri (rank x + 1) ≤ x := by omega
  have hb : rank x + 1 ≤ x := (le_tri _).trans ht
  have := Nat.findGreatest_is_greatest (P := fun b => tri b ≤ x)
    (n := x) (k := rank x + 1) (by unfold rank; omega) hb
  exact this ht

lemma decomp (x : ℕ) : x = tri (rank x) + rem x ∧ rem x ≤ rank x := by
  have h := rank_tri_le x
  have h' := lt_tri_rank_succ x
  rw [tri_succ] at h'
  unfold rem
  omega

lemma rank_eq {x b u : ℕ} (hx : x = tri b + u) (hu : u ≤ b) : rank x = b := by
  have hd := decomp x
  rcases lt_trichotomy (rank x) b with h | h | h
  · have hh := tri_strictMono.monotone (show rank x + 1 ≤ b by omega)
    rw [tri_succ] at hh
    omega
  · exact h
  · have hh := tri_strictMono.monotone (show b + 1 ≤ rank x by omega)
    rw [tri_succ] at hh
    omega

lemma rem_eq {x b u : ℕ} (hx : x = tri b + u) (hu : u ≤ b) : rem x = u := by
  rw [rem, rank_eq hx hu, hx]
  omega

@[simp] lemma rank_zero : rank 0 = 0 := rank_eq (b := 0) (u := 0) (by simp) (by omega)
@[simp] lemma rem_zero : rem 0 = 0 := by simp [rem]

lemma rank_pos {x : ℕ} (hx : 0 < x) : 0 < rank x := by
  have h := lt_tri_rank_succ x
  by_contra hn
  have hz : rank x = 0 := by omega
  simp [hz, tri] at h
  omega

lemma rem_lt {x : ℕ} (hx : 0 < x) : rem x < x := by
  have hd := decomp x
  have hp := rank_pos hx
  have hle := le_tri (rank x)
  omega

def cost : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | x + 1 =>
      let b := rank (x + 1)
      let q := cost (rem (x + 1))
      (b + q.1, b + q.2 + q.1)
termination_by x => x
decreasing_by exact rem_lt (by omega)

def A (x : ℕ) : ℕ := (cost x).1
def C (x : ℕ) : ℕ := (cost x).2

@[simp] lemma A_zero : A 0 = 0 := by simp [A, cost]
@[simp] lemma C_zero : C 0 = 0 := by simp [C, cost]

lemma cost_step {x : ℕ} (hx : 0 < x) :
    A x = rank x + A (rem x) ∧ C x = rank x + C (rem x) + A (rem x) := by
  cases x with
  | zero => omega
  | succ x => simp [A, C, cost]

lemma cost_tri (b u : ℕ) (hb : 0 < b) (hu : u ≤ b) :
    A (tri b + u) = b + A u ∧ C (tri b + u) = b + C u + A u := by
  have hp : 0 < tri b + u := by have := le_tri b; omega
  simpa only [rank_eq (x := tri b + u) rfl hu, rem_eq (x := tri b + u) rfl hu]
    using cost_step hp

lemma cost_linear (x : ℕ) : A x ≤ x ∧ C x ≤ 2 * x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
      by_cases hx : x = 0
      · subst x; simp
      have hp : 0 < x := by omega
      have hs := cost_step hp
      have hd := decomp x
      have hi := ih (rem x) (rem_lt hp)
      have hb := rank_pos hp
      have ht := two_tri (rank x)
      constructor
      · have := le_tri (rank x)
        omega
      · have hbb : rank x ≤ (rank x)^2 := Nat.le_self_pow (by omega) _
        nlinarith

lemma cost_square (x : ℕ) : C x ^ 2 ≤ 32 * x := by
  by_cases hx : x = 0
  · subst x; simp
  have hp : 0 < x := by omega
  have hs := cost_step hp
  have hd := decomp x
  have hi := cost_linear (rem x)
  have ht := two_tri (rank x)
  have hC : C x ≤ 4 * rank x := by omega
  have hsq := Nat.mul_self_le_mul_self hC
  nlinarith

lemma cost_unique (AA CC : ℕ → ℕ) (hA : AA 0 = 0) (hC : CC 0 = 0)
    (hs : ∀ b u : ℕ, 0 < b → u ≤ b →
      AA (tri b + u) = b + AA u ∧ CC (tri b + u) = b + CC u + AA u) :
    AA = A ∧ CC = C := by
  have hh : ∀ x, AA x = A x ∧ CC x = C x := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
        by_cases hx : x = 0
        · subst x; simp [hA, hC]
        have hp : 0 < x := by omega
        have hd := decomp x
        have hz := hs (rank x) (rem x) (rank_pos hp) hd.2
        rw [← hd.1] at hz
        have hi := ih (rem x) (rem_lt hp)
        have hc := cost_step hp
        omega
  exact ⟨funext (fun x => (hh x).1), funext (fun x => (hh x).2)⟩

def r : ℕ → ℕ
  | 0 => 0
  | j + 1 => rem (j + 1 - C (r j))

lemma twice_le_tri_add_one (u : ℕ) : 2 * u ≤ tri u + 1 := by
  have ht := two_tri u
  rcases u with _ | _ | u
  · simp
  · norm_num [tri]
  · nlinarith

lemma remainder_budget (j : ℕ) : tri (r j) ≤ j := by
  induction j with
  | zero => simp [r]
  | succ j ih =>
      have hc := (cost_linear (r j)).2
      have ht := twice_le_tri_add_one (r j)
      have hb : C (r j) ≤ j + 1 := by omega
      have hd := decomp (j + 1 - C (r j))
      have hm := tri_strictMono.monotone hd.2
      change tri (rem (j + 1 - C (r j))) ≤ j + 1
      omega

lemma recurrence (j : ℕ) : ∃ h : ℕ,
    j + 1 = tri h + C (r j) + r (j + 1) ∧ r (j + 1) ≤ h := by
  have ht := remainder_budget j
  have h2 := twice_le_tri_add_one (r j)
  have hc := (cost_linear (r j)).2
  have hb : C (r j) ≤ j + 1 := by omega
  have hd := decomp (j + 1 - C (r j))
  refine ⟨rank (j + 1 - C (r j)), ?_, ?_⟩
  · change j + 1 = tri (rank (j + 1 - C (r j))) + C (r j) +
      rem (j + 1 - C (r j))
    omega
  · exact hd.2

lemma remainder_square (j : ℕ) : r j ^ 2 ≤ 2 * j := by
  have ht := remainder_budget j
  have he := two_tri (r j)
  nlinarith

lemma recurrence_unique (rr : ℕ → ℕ) (hr : rr 0 = 0)
    (hs : ∀ j, ∃ h, j + 1 = tri h + C (rr j) + rr (j + 1) ∧ rr (j + 1) ≤ h) :
    rr = r := by
  funext j
  induction j with
  | zero => simpa [r] using hr
  | succ j ih =>
      obtain ⟨h, he, hb⟩ := hs j
      rw [ih] at he
      have hx : j + 1 - C (r j) = tri h + rr (j + 1) := by omega
      exact (rem_eq hx hb).symm

def Zeros : Prop := ∀ N : ℕ, ∃ j : ℕ, N < j ∧ r j = 0

def Mechanism : Prop := ∃ AA CC rr : ℕ → ℕ,
    AA 0 = 0 ∧ CC 0 = 0 ∧ rr 0 = 0 ∧
    (∀ b u : ℕ, 0 < b → u ≤ b →
      AA (tri b + u) = b + AA u ∧ CC (tri b + u) = b + CC u + AA u) ∧
    (∀ j, ∃ h, j + 1 = tri h + CC (rr j) + rr (j + 1) ∧ rr (j + 1) ≤ h) ∧
    ∀ N, ∃ j, N < j ∧ rr j = 0

theorem mechanism_iff_zeros : Mechanism ↔ Zeros := by
  constructor
  · rintro ⟨AA, CC, rr, hA, hC, hr, hc, hs, hz⟩
    obtain ⟨rfl, rfl⟩ := cost_unique AA CC hA hC hc
    have he := recurrence_unique rr hr hs
    simpa [Zeros, he] using hz
  · intro hz
    exact ⟨A, C, r, A_zero, C_zero, rfl, cost_tri, recurrence, hz⟩

end A279732Canonical


namespace A279732Canonical

/-- The actual registered H2 is equivalent to the single canonical recurrence conjecture. -/
theorem h2_iff_zeros : OMA.R_oeis_a279732_R1.H2 ↔ Zeros := by
  change Mechanism ↔ Zeros
  exact mechanism_iff_zeros

theorem h2_of_zeros (hz : Zeros) : OMA.R_oeis_a279732_R1.H2 :=
  h2_iff_zeros.mpr hz

/-- All functions satisfying the recurrence clauses agree with the canonical mechanism. -/
theorem unique_mechanism (AA CC rr : ℕ → ℕ)
    (hA : AA 0 = 0) (hC : CC 0 = 0) (hr : rr 0 = 0)
    (hc : ∀ b u : ℕ, 0 < b → u ≤ b →
      AA (tri b + u) = b + AA u ∧ CC (tri b + u) = b + CC u + AA u)
    (hs : ∀ j, ∃ h, j + 1 = tri h + CC (rr j) + rr (j + 1) ∧ rr (j + 1) ≤ h) :
    AA = A ∧ CC = C ∧ rr = r := by
  obtain ⟨rfl, rfl⟩ := cost_unique AA CC hA hC hc
  exact ⟨rfl, rfl, recurrence_unique rr hr hs⟩

end A279732Canonical

#print axioms A279732Canonical.h2_iff_zeros
#print axioms A279732Canonical.unique_mechanism
#print axioms A279732Canonical.cost_square
#print axioms A279732Canonical.remainder_square
