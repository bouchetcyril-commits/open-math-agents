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


namespace A279732Forcing

/-- Every finite path below `K` reaches the level without overshooting it.
The next state would be `K + h - F (x h)`, so the last inequality is the
barrier excluding a strict overshoot. -/
def Forces (F : ℕ → ℕ) (K : ℕ) : Prop :=
  ∀ (h : ℕ) (x : ℕ → ℕ),
    (∀ i ≤ h, x i < K) →
    (∀ i < h, x (i + 1) + F (x i) = K + i) →
    h ≤ F (x h)

/-- A shifted terminal interval transports the first-crossing barrier. -/
theorem transport {F G : ℕ → ℕ} {T K B E M : ℕ}
    (hB : 0 < B) (hmargin : M + E + 1 ≤ K)
    (hbound : ∀ x < T + K, F x ≤ B + M)
    (hlower : ∀ x < T + K, T + K ≤ x + B + M → B ≤ F x + E)
    (hblock : ∀ w < K, F (T + w) = B + G w)
    (hforce : Forces G K) : Forces F (T + K) := by
  intro h x hx hrec
  by_cases hh0 : h = 0
  · omega
  have hl : ∀ i, 1 ≤ i → i ≤ h → T + K + i - 1 ≤ x i + B + M := by
    intro i hi hih
    have he := hrec (i - 1) (by omega)
    have hb := hbound (x (i - 1)) (hx _ (by omega))
    have hi' : i - 1 + 1 = i := by omega
    rw [hi'] at he
    omega
  by_cases hh : h < B
  · have hlh := hl h (by omega) le_rfl
    have hw := hlower (x h) (hx h le_rfl) (by omega)
    by_contra hn
    have hTx : T ≤ x h := by omega
    have he := hblock (x h - T) (by have := hx h le_rfl; omega)
    have hs : T + (x h - T) = x h := by omega
    rw [hs] at he
    omega
  · have hBh : B ≤ h := by omega
    let w : ℕ → ℕ := fun i => x (B + i) - T
    have hwlow : ∀ i ≤ h - B, T ≤ x (B + i) := by
      intro i hi
      have he := hl (B + i) (by omega) (by omega)
      omega
    have hwlt : ∀ i ≤ h - B, w i < K := by
      intro i hi
      have he := hx (B + i) (by omega)
      dsimp [w]
      omega
    have hwF : ∀ i ≤ h - B, F (x (B + i)) = B + G (w i) := by
      intro i hi
      have he := hblock (w i) (hwlt i hi)
      have hs : T + w i = x (B + i) := by
        have := hwlow i hi
        dsimp [w]
        omega
      rwa [hs] at he
    have hwrec : ∀ i < h - B, w (i + 1) + G (w i) = K + i := by
      intro i hi
      have he := hrec (B + i) (by omega)
      have hf := hwF i (by omega)
      have hs := hwlow (i + 1) (by omega)
      have hi' : B + i + 1 = B + (i + 1) := by omega
      rw [hi', hf] at he
      dsimp [w] at *
      omega
    have hc := hforce (h - B) w hwlt hwrec
    have hf := hwF (h - B) le_rfl
    have hs : B + (h - B) = h := by omega
    rw [hs] at hf
    omega

end A279732Forcing


namespace A279732Forcing

open A279732Canonical

def F (d x : ℕ) : ℕ := C x + d * A x

lemma F_zero (d : ℕ) : F d 0 = 0 := by simp [F]

lemma F_decomp (d x : ℕ) :
    F d x = (d + 1) * rank x + F (d + 1) (rem x) := by
  by_cases hx : x = 0
  · subst x; simp [F]
  have hs := cost_step (show 0 < x by omega)
  simp only [F]
  rw [hs.1, hs.2]
  ring

lemma F_tri (d b u : ℕ) (hu : u ≤ b) :
    F d (tri b + u) = (d + 1) * b + F (d + 1) u := by
  rw [F_decomp, rank_eq rfl hu, rem_eq rfl hu]

lemma rank_le_F (d x : ℕ) : (d + 1) * rank x ≤ F d x := by
  rw [F_decomp]
  omega

lemma rank_le_of_le_block {x K : ℕ} (hx : x ≤ tri K + K) : rank x ≤ K := by
  by_contra hn
  have ht := tri_strictMono.monotone (show K + 1 ≤ rank x by omega)
  have hd := rank_tri_le x
  rw [tri_succ] at ht
  omega

lemma le_rank_of_tri_le {b x : ℕ} (hx : tri b ≤ x) : b ≤ rank x := by
  by_contra hn
  have ht := tri_strictMono.monotone (show rank x + 1 ≤ b by omega)
  have hd := lt_tri_rank_succ x
  omega

lemma F_bound_block {d K M : ℕ}
    (hmax : ∀ u ≤ K, F (d + 1) u ≤ M) :
    ∀ x ≤ tri K + K, F d x ≤ (d + 1) * K + M := by
  intro x hx
  have hr := rank_le_of_le_block hx
  have hd := decomp x
  have hm := hmax (rem x) (hd.2.trans hr)
  have hp := Nat.mul_le_mul_left (d + 1) hr
  rw [F_decomp]
  omega

theorem weighted_transport {d K M : ℕ}
    (hmargin : M + (d + 1) * (d + 2) + 1 ≤ K)
    (hmax : ∀ u ≤ K, F (d + 1) u ≤ M)
    (hforce : Forces (F (d + 1)) K) :
    Forces (F d) (tri K + K) := by
  have hK : 0 < K := by omega
  have hdK : d + 2 ≤ K := by nlinarith
  apply transport (B := (d + 1) * K) (E := (d + 1) * (d + 2))
    (M := M) (by positivity) hmargin
  · intro x hx
    exact F_bound_block hmax x (by omega)
  · intro x hx hl
    let b := K - d - 2
    have hb : b + d + 2 = K := by dsimp [b]; omega
    have htK := two_tri K
    have htb := two_tri b
    have htri : tri b ≤ x := by nlinarith
    have hr := le_rank_of_tri_le htri
    have hf := rank_le_F d x
    have hm := Nat.mul_le_mul_left (d + 1) hr
    nlinarith
  · intro w hw
    exact F_tri d K w (by omega)
  · exact hforce

/-- A finite forcing seed with enough margin for its next triangular lift. -/
def Seed (d K : ℕ) : Prop :=
  (∀ x ≤ K, F d x + d * (d + 1) + 1 ≤ K) ∧ Forces (F d) K

lemma seed_pos {d K : ℕ} (h : Seed d K) : 0 < K := by
  have := h.1 0 (Nat.zero_le K)
  omega

def liftIndex (K : ℕ) : ℕ := tri K + K

theorem seed_lift {d K : ℕ} (h : Seed (d + 1) K) :
    Seed d (liftIndex K) := by
  have hseed : ∀ x ≤ K, F (d + 1) x + (d + 1) * (d + 2) + 1 ≤ K := by
    intro x hx
    simpa [Nat.add_assoc] using h.1 x hx
  let M := K - ((d + 1) * (d + 2) + 1)
  have hmargin : M + (d + 1) * (d + 2) + 1 ≤ K := by
    have := hseed 0 (Nat.zero_le K)
    dsimp [M]
    omega
  have hmax : ∀ x ≤ K, F (d + 1) x ≤ M := by
    intro x hx
    have := hseed x hx
    dsimp [M]
    omega
  constructor
  · intro x hx
    have hb := F_bound_block hmax x hx
    have ht := two_tri K
    have hK : 2 * d + 2 ≤ K := by nlinarith
    have hsq := Nat.mul_le_mul_left K hK
    dsimp [liftIndex] at *
    nlinarith
  · exact weighted_transport hmargin hmax h.2

end A279732Forcing

namespace A279732Forcing

open A279732Canonical

lemma canonical_step {j : ℕ} (hj : 0 < j) :
    r j = rem (j - C (r (j - 1))) := by
  cases j with
  | zero => omega
  | succ j => simp [r]

lemma canonical_le_of_lt_tri_succ {j K : ℕ} (hj : j < tri (K + 1)) :
    r j ≤ K := by
  have hb := remainder_budget j
  by_contra hn
  have hm := tri_strictMono.monotone (show K + 1 ≤ r j by omega)
  omega

lemma canonical_lt_of_lt_tri {j K : ℕ} (hj : j < tri K) : r j < K := by
  have hb := remainder_budget j
  by_contra hn
  have hm := tri_strictMono.monotone (show K ≤ r j by omega)
  omega

theorem canonical_zero_of_forcing {K : ℕ} (hK : 0 < K)
    (hmax : ∀ x ≤ K, C x < K) (hf : Forces C K) :
    ∃ j, tri K ≤ j ∧ j < tri (K + 1) ∧ r j = 0 := by
  have hTK : 0 < tri K := (Nat.zero_lt_of_lt hK).trans_le (le_tri K)
  let x : ℕ → ℕ := fun i => r (tri K + i - 1)
  have hxl : ∀ i ≤ K, x i ≤ K := by
    intro i hi
    apply canonical_le_of_lt_tri_succ
    rw [tri_succ]
    omega
  have hex : ∃ h, C (x h) ≤ h := ⟨K, (hmax _ (hxl K le_rfl)).le⟩
  let h := Nat.find hex
  have hhit : C (x h) ≤ h := Nat.find_spec hex
  have hhK : h ≤ K := Nat.find_min' hex ((hmax _ (hxl K le_rfl)).le)
  have hpre : ∀ i < h, i < C (x i) := by
    intro i hi
    have := Nat.find_min hex hi
    omega
  have hstep : ∀ i ≤ K, r (tri K + i) = rem (tri K + i - C (x i)) := by
    intro i hi
    exact canonical_step (by omega)
  have hrec : ∀ i < h, x (i + 1) + C (x i) = K + i := by
    intro i hi
    have hc := hmax (x i) (hxl i (by omega))
    have hp := hpre i hi
    have ht := tri_succ (K - 1)
    have hk' : K - 1 + 1 = K := by omega
    rw [hk'] at ht
    have he : tri K + i - C (x i) = tri (K - 1) + (K + i - C (x i)) := by
      omega
    have hu : K + i - C (x i) ≤ K - 1 := by omega
    have hr := rem_eq he hu
    have hs := hstep i (by omega)
    rw [hr] at hs
    change r (tri K + i) + C (x i) = K + i
    rw [hs]
    omega
  have hxlt : ∀ i ≤ h, x i < K := by
    intro i hi
    by_cases hz : i = 0
    · subst i
      exact canonical_lt_of_lt_tri (by omega)
    · have he := hrec (i - 1) (by omega)
      have hp := hpre (i - 1) (by omega)
      have hi' : i - 1 + 1 = i := by omega
      rw [hi'] at he
      omega
  have hbarrier := hf h x hxlt hrec
  have hcost : C (x h) = h := by omega
  refine ⟨tri K + h, by omega, ?_, ?_⟩
  · rw [tri_succ]
    omega
  · rw [hstep h hhK, hcost]
    exact rem_eq (b := K) (u := 0) (by omega) (Nat.zero_le K)

theorem canonical_zero_of_seed {K : ℕ} (h : Seed 0 K) :
    ∃ j, tri K ≤ j ∧ j < tri (K + 1) ∧ r j = 0 := by
  apply canonical_zero_of_forcing (seed_pos h)
  · intro x hx
    have := h.1 x hx
    simpa [F] using this
  · simpa only [Forces, F, Nat.zero_mul, Nat.add_zero] using h.2

def liftMany : ℕ → ℕ → ℕ
  | 0, K => K
  | n + 1, K => liftMany n (liftIndex K)

theorem seed_lift_many (n d K : ℕ) (h : Seed (d + n) K) :
    Seed d (liftMany n K) := by
  induction n generalizing d K with
  | zero => simpa [liftMany] using h
  | succ n ih =>
      have hs : Seed ((d + n) + 1) K := by
        simpa [Nat.add_assoc] using h
      exact ih d (liftIndex K) (seed_lift hs)

lemma liftMany_ge (n K : ℕ) (hK : 0 < K) : K + n ≤ liftMany n K := by
  induction n generalizing K with
  | zero => simp [liftMany]
  | succ n ih =>
      have hg : K + 1 ≤ liftIndex K := by
        have := le_tri K
        dsimp [liftIndex]
        omega
      have hh := ih (liftIndex K) (by omega)
      change K + (n + 1) ≤ liftMany n (liftIndex K)
      omega

/-- A single remaining arithmetic assertion: forcing seeds at unbounded weights. -/
def UnboundedSeeds : Prop := ∀ N : ℕ, ∃ d K : ℕ, N < d ∧ Seed d K

theorem zeros_of_unbounded_seeds (h : UnboundedSeeds) : Zeros := by
  intro N
  obtain ⟨d, K, hd, hs⟩ := h N
  have hl : Seed 0 (liftMany d K) := by
    apply seed_lift_many d 0 K
    simpa using hs
  obtain ⟨j, hj, _, hz⟩ := canonical_zero_of_seed hl
  have hg := liftMany_ge d K (seed_pos hs)
  have ht := le_tri (liftMany d K)
  exact ⟨j, by omega, hz⟩

theorem h2_of_unbounded_seeds (h : UnboundedSeeds) : OMA.R_oeis_a279732_R1.H2 :=
  h2_of_zeros (zeros_of_unbounded_seeds h)

end A279732Forcing


namespace A279732Forcing

open A279732Canonical

/-- A square-root evaluator for the canonical triangular rank. -/
def fastRank (x : ℕ) : ℕ := (Nat.sqrt (8 * x + 1) - 1) / 2

theorem fastRank_eq (x : ℕ) : fastRank x = rank x := by
  have hlo : 2 * rank x + 1 ≤ Nat.sqrt (8 * x + 1) := by
    apply Nat.le_sqrt'.mpr
    have ht := two_tri (rank x)
    have hx := rank_tri_le x
    nlinarith
  have hhi : Nat.sqrt (8 * x + 1) < 2 * rank x + 3 := by
    apply Nat.sqrt_lt'.mpr
    have ht := two_tri (rank x + 1)
    have hx := lt_tri_rank_succ x
    nlinarith
  unfold fastRank
  omega

/-- Fuel only controls structural recursion; the value becomes zero much sooner. -/
def fastCost : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 0)
  | _ + 1, 0 => (0, 0)
  | f + 1, x + 1 =>
      let b := fastRank (x + 1)
      let z := fastCost f (x + 1 - tri b)
      (b + z.1, b + z.2 + z.1)

theorem fastCost_eq (f x : ℕ) (hx : x ≤ f) :
    fastCost f x = (A x, C x) := by
  induction f generalizing x with
  | zero =>
      have : x = 0 := by omega
      simp [this, fastCost]
  | succ f ih =>
      cases x with
      | zero => simp [fastCost]
      | succ x =>
          have hr : rem (x + 1) ≤ f := by
            have := rem_lt (x := x + 1) (by omega)
            omega
          have hv := ih (rem (x + 1)) hr
          have hs := cost_step (x := x + 1) (by omega)
          have hv' : fastCost f (x + 1 - tri (rank (x + 1))) =
              (A (rem (x + 1)), C (rem (x + 1))) := hv
          simp only [fastCost, fastRank_eq, hv']
          exact Prod.ext hs.1.symm hs.2.symm

def fastF (d x : ℕ) : ℕ :=
  let z := fastCost x x
  z.2 + d * z.1

theorem fastF_eq (d : ℕ) : fastF d = F d := by
  funext x
  simp only [fastF, fastCost_eq x x le_rfl, F]

end A279732Forcing

namespace A279732Forcing

def traceCheck (F : ℕ → ℕ) (K : ℕ) : ℕ → List ℕ → List (List ℕ) → Bool
  | _, S, [] => S.isEmpty
  | h, S, T :: ts =>
      S.all (fun x => decide (h ≤ F x ∧ (h = F x ∨ K + h - F x ∈ T))) &&
        traceCheck F K (h + 1) T ts

theorem traceCheck_sound {F : ℕ → ℕ} {K : ℕ} (ts : List (List ℕ))
    (h : ℕ) (S : List ℕ) (hv : traceCheck F K h S ts = true)
    (n : ℕ) (x : ℕ → ℕ) (hx0 : x 0 ∈ S)
    (hx : ∀ i ≤ n, x i < K)
    (hrec : ∀ i < n, x (i + 1) + F (x i) = K + h + i) :
    h + n ≤ F (x n) := by
  induction ts generalizing h S n x with
  | nil =>
      cases S with
      | nil => simp at hx0
      | cons a S => simp [traceCheck] at hv
  | cons T ts ih =>
      simp only [traceCheck, Bool.and_eq_true] at hv
      have hh := hv
      have he : h ≤ F (x 0) ∧ (h = F (x 0) ∨ K + h - F (x 0) ∈ T) :=
        of_decide_eq_true (List.all_eq_true.mp hh.1 (x 0) hx0)
      cases n with
      | zero => simpa using he.1
      | succ n =>
          have hr0 : x 1 + F (x 0) = K + h := by
            simpa using hrec 0 (by omega)
          have hx1 := hx 1 (by omega)
          have hm : x 1 ∈ T := by
            rcases he.2 with heq | hm
            · omega
            · have hs : K + h - F (x 0) = x 1 := by omega
              rwa [hs] at hm
          have htail := ih (h + 1) T hh.2 n (fun i => x (i + 1)) hm
            (by intro i hi; exact hx (i + 1) (by omega))
            (by
              intro i hi
              have he := hrec (i + 1) (by omega)
              omega)
          simpa only [Nat.add_assoc, Nat.add_comm 1 n] using htail

theorem forcing_of_trace {F : ℕ → ℕ} {K : ℕ} {ts : List (List ℕ)}
    (hv : traceCheck F K 0 (List.range K) ts = true) : Forces F K := by
  intro n x hx hrec
  have hm : x 0 ∈ List.range K := List.mem_range.mpr (hx 0 (Nat.zero_le n))
  have hh := traceCheck_sound ts 0 (List.range K) hv n x hm hx (by simpa using hrec)
  simpa using hh

theorem seed_of_trace {d K : ℕ} {ts : List (List ℕ)}
    (hbound : (List.range (K + 1)).all
      (fun x => decide (F d x + d * (d + 1) + 1 ≤ K)) = true)
    (hv : traceCheck (F d) K 0 (List.range K) ts = true) : Seed d K := by
  constructor
  · intro x hx
    exact of_decide_eq_true (List.all_eq_true.mp hbound x (List.mem_range.mpr (by omega)))
  · exact forcing_of_trace hv

end A279732Forcing

namespace A279732Forcing

open A279732Canonical

private theorem all_append_true
    {p : ℕ → Bool} {xs ys : List ℕ} (hx : xs.all p = true) (hy : ys.all p = true) :
    (xs ++ ys).all p = true := by
  rw [List.all_append, hx, hy]
  rfl

private def s0 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] ++ [25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49] ++ [50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] ++ [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99] ++ [100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124] ++ [125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] ++ [150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174] ++ [175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199] ++ [200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224] ++ [225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249] ++ [250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274] ++ [275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299] ++ [300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324] ++ [325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349] ++ [350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374] ++ [375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399] ++ [400,401,402,403,404,405,406,407,408,409,410,411,412,413,414,415,416,417,418,419,420,421,422,423,424] ++ [425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,449] ++ [450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474] ++ [475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499] ++ [500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524] ++ [525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,549] ++ [550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574] ++ [575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599] ++ [600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624] ++ [625,626,627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649] ++ [650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674] ++ [675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699] ++ [700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724] ++ [725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749] ++ [750,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,774] ++ [775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,798,799] ++ [800,801,802,803,804,805,806,807,808,809,810,811,812,813,814,815,816,817,818,819,820,821,822,823,824] ++ [825,826,827,828,829,830,831,832,833,834,835,836,837,838,839,840,841,842,843,844,845,846,847,848,849] ++ [850,851,852,853,854,855,856,857,858,859,860,861,862,863,864,865,866,867,868,869,870,871,872,873,874] ++ [875,876,877,878,879,880,881,882,883,884,885,886,887]

private def s1 : List ℕ := [207,208,209,210,220,221,222,224,225,226,233,234,235,237,238,239,240,241,246,247,248,250,251,252,253] ++ [254,255,256,259,260,261,263,264,265,266,267,268,269,270,271,272,273,274,276,277,278,279,280,281,282] ++ [283,284,285,286,287,289,290,291,292,293,294,295,296,297,298,299,300,302,303,304,305,306,307,308,309] ++ [310,311,312,313,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335] ++ [336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360] ++ [361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385] ++ [386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,410] ++ [411,412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435] ++ [436,437,438,439,440,441,442,443,444,445,446,447,448,449,450,451,452,453,454,455,456,457,458,459,460] ++ [461,462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485] ++ [486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510] ++ [511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535] ++ [536,537,539,540,541,542,543,544,545,546,547,548,549,550,552,553,554,555,556,557,558,559,560,561,562] ++ [563,565,566,567,568,569,570,571,572,573,574,575,576,578,580,581,582,583,584,585,586,587,588,589,591] ++ [593,594,595,596,597,598,599,600,601,602,604,606,607,608,609,610,611,612,613,614,615,619,620,621,622] ++ [623,624,625,626,627,628,632,633,634,635,636,637,638,639,640,641,645,646,647,648,649,650,651,652,653] ++ [654,659,660,661,662,663,664,665,666,667,672,673,674,675,676,677,678,679,680,685,686,688,689,690,691] ++ [692,693,698,699,701,702,703,704,705,706,711,712,714,715,716,717,718,719,725,727,728,729,730,731,732] ++ [738,740,741,742,743,744,745,751,754,755,756,757,758,764,767,768,769,770,771,780,781,782,783,784,793] ++ [794,795,796,797,807,808,809,810,820,821,822,823,833,835,836,848,849,861,862,875]

private def s2 : List ℕ := [248,249,253,254,256,260,261,262,266,269,271,273,274,275,277,278,279,280,281,282,283,284,286,288,290] ++ [291,292,293,294,295,296,297,299,300,301,303,305,306,307,309,310,312,313,314,316,317,318,319,320,321] ++ [322,323,325,326,327,329,330,331,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349] ++ [350,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375] ++ [376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,394,395,396,397,398,399,400,401] ++ [402,403,404,405,406,407,408,409,410,411,412,413,414,415,416,417,418,419,421,422,423,424,425,426,427] ++ [428,429,430,431,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,449,450,451,452,453] ++ [454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,477,478] ++ [479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503] ++ [504,505,506,507,508,509,510,511,512,515,516,517,518,519,520,521,522,523,524,525,526,527,530,531,532] ++ [533,534,535,536,537,538,541,542,543,544,546,547,548,549,550,551,558,559,560,561,562,564,573,574,575] ++ [576,577,587,588,589,590,603,629]

private def s3 : List ℕ := [305,314,330,332,340,341,345,346,348,353,354,357,358,359,363,366,367,370,371,372,373,374,375,376,380] ++ [383,384,385,386,387,388,389,390,391,392,393,396,397,398,399,400,401,402,403,404,405,406,409,410,411] ++ [412,413,414,415,416,417,418,419,422,423,424,425,426,427,428,429,430,431,432,433,435,436,437,438,439] ++ [440,441,442,443,444,445,446,447,449,450,451,452,453,454,455,456,457,458,459,461,462,463,464,465,466] ++ [467,468,469,470,471,472,473,475,476,477,478,479,480,481,482,483,484,485,486,487,489,490,491,492,493] ++ [494,495,496,497,498,499,500,504,505,506,507,509,510,511,512,513,516,517,518,519,520,521,522,523,524] ++ [525,526,531,532,534,535,536,538,539,547,548,549,550,551,562,563,564,565,576,577,578,590,604]

private def s4 : List ℕ := [341,342,349,354,355,358,359,360,361,367,368,371,372,373,374,375,376,377,380,381,385,386,387,388,389] ++ [390,391,392,393,394,397,398,399,400,401,402,403,404,407,410,411,412,413,414,415,416,417,418,419,420] ++ [423,424,425,426,427,428,429,430,431,432,433,434,437,438,439,440,441,442,443,444,445,447,448,451,453] ++ [454,455,456,457,458,459,460,466,467,468,469,470,471,472,473,474,477,480,481,482,483,484,485,486,487] ++ [488,496,498,499,500,501,507,509,511,514,520,524,525,527]

private def s5 : List ℕ := [361,369,375,376,381,382,385,386,387,389,391,394,395,398,399,400,401,402,403,407,408,411,412,413,414] ++ [415,416,417,418,419,421,424,425,426,427,428,429,430,431,432,439,440,441,442,443,444,445,446,453,454] ++ [455,456,457,458,459,460,461,466,468,469,470,471,472,473,474,481,482,484,485,486,487,488,489,497,498] ++ [511,512,513,514,526]

private def s6 : List ℕ := [361,369,370,382,383,386,387,388,389,390,396,399,400,401,402,404,405,409,412,413,414,415,416,417,418] ++ [419,420,425,427,428,429,430,431,432,441,442,443,444,445,446,455,456,457,458,459,460,461,469,470,471] ++ [472,473,474,475,476,485,487,489,499,500,514,515]

private def s7 : List ℕ := [370,371,375,383,384,387,390,391,396,400,402,403,405,414,415,416,418,428,429,431,432,433,440,443,444] ++ [445,446,447,448,456,457,458,459,460,461,462,463,470,471,472,473,474,475,484,487,488,500,502]

private def s8 : List ℕ := [371,384,388,389,390,401,402,403,404,406,414,415,416,419,420,424,430,431,432,433,434,441,443,444,445] ++ [446,447,448,449,450,457,458,459,462,463,472,475,485,502]

private def s9 : List ℕ := [373,385,390,398,402,403,404,405,415,417,418,420,421,425,430,431,432,433,434,446,447,448,449,450,451] ++ [458,459,460,463,474,476,477,489,503,532]

private def s10 : List ℕ := [386,390,393,399,403,404,405,406,413,416,417,418,419,420,422,431,432,433,434,435,436,437,438,446,449] ++ [450,459,460,461,462,463,489]

private def s11 : List ℕ := [374,387,391,392,394,400,404,405,407,417,418,419,423,432,436,447,448,449,450,451,460,463,474,477,478] ++ [492,493,507,521,534]

private def s12 : List ℕ := [366,380,388,392,401,411,419,420,422,423,424,425,434,435,436,437,441,446,448,449,452,462,463,464,476] ++ [508,521]

private def s13 : List ℕ := [367,394,410,420,421,422,425,434,435,436,437,438,439,447,450,451,452,477,481,492,493,494,509,520,523]

private def s14 : List ℕ := [369,382,384,398,412,413,421,423,424,426,435,437,439,452,454,465,467,478,481,494,495,496,510,524]

private def s15 : List ℕ := [383,397,399,401,405,409,418,424,426,427,437,438,464,468,481,482,483,496,499,508,509,512,525]

private def s16 : List ℕ := [387,406,412,413,414,415,423,428,436,437,439,452,455,468,472,485,493,497,498,500,511]

private def s17 : List ℕ := [381,394,416,426,431,439,441,457,458,467,468,472,481,483,484,486,487,498,513,540]

private def s18 : List ℕ := [399,401,402,408,411,413,415,416,429,430,431,458,469,473,485,486,487,526]

private def s19 : List ℕ := [374,383,412,414,417,427,428,432,440,441,443,470,471,473,483,485,486,513]

private def s20 : List ℕ := [384,396,403,417,433,444,454,457,458,459,470,471,472,475,488,497,501]

private def s21 : List ℕ := [403,415,416,417,427,432,446,457,459,461,462,473,476,491,515]

private def s22 : List ℕ := [372,385,390,398,403,418,428,433,446,448,461,473,474,489]

private def s23 : List ℕ := [386,406,417,426,429,447,448,459,462,472,488,502]

private def s24 : List ℕ := [405,406,414,420,432,447,448,464,466,476,487,547]

private def s25 : List ℕ := [380,401,422,423,432,446,448,449,451,475,508,548]

private def s26 : List ℕ := [364,402,423,434,447,448,450,451,464,465,467,533]

private def s27 : List ℕ := [424,439,449,450,451,452,467,490,495,524]

private def s28 : List ℕ := [395,396,414,436,437,451,453,468,495,496]

private def s29 : List ℕ := [397,439,454,464,465,479,498,510,513,525]

private def s30 : List ℕ := [401,412,413,424,425,427,450,485,497,527]

private def s31 : List ℕ := [387,395,438,452,454,470,471,497,501,512]

private def s32 : List ℕ := [426,431,441,457,467,470,487,496,502,514]

private def s33 : List ℕ := [417,423,426,431,444,471,475,501,517]

private def s34 : List ℕ := [424,427,434,456,459,472,475,486,489]

private def s35 : List ℕ := [418,431,448,458,460,461,474,475,476]

private def s36 : List ℕ := [399,416,429,431,460,461,462,472,477]

private def s37 : List ℕ := [400,417,418,430,445,447,477,489,504]

private def s38 : List ℕ := [421,447,448,449,461,474,475,490,492]

private def s39 : List ℕ := [402,406,407,447,462,463,464,480,492]

private def s40 : List ℕ := [408,421,437,452,462,463,467,549,563]

private def s41 : List ℕ := [422,428,450,453,470,494,509,522,535]

private def s42 : List ℕ := [379,426,440,452,456,466,480,482]

private def s43 : List ℕ := [433,439,452,469,470,494,526,565]

private def s44 : List ℕ := [399,428,438,453,459,482,498,511]

private def s45 : List ℕ := [441,455,459,469,497,500,527]

private def s46 : List ℕ := [402,423,442,487,500,514,516]

private def s47 : List ℕ := [398,431,445,469,488,500]

private def s48 : List ℕ := [430,441,451,489,502]

private def s49 : List ℕ := [432,458,474,491,517]

private def s50 : List ℕ := [400,426,445,450,475]

private def s51 : List ℕ := [441,488,491,492,505]

private def s52 : List ℕ := [402,420,434,464,520]

private def s53 : List ℕ := [423,450,474,475,478]

private def s54 : List ℕ := [465,476,479,494,495]

private def s55 : List ℕ := [423,439,450,481,552]

private def s56 : List ℕ := [413,468,478,496,523]

private def s57 : List ℕ := [412,468,523,526,541]

private def s58 : List ℕ := [413,443,527,539]

private def s59 : List ℕ := [415,459,496,525]

private def s60 : List ℕ := [431,456,511,544]

private def s61 : List ℕ := [447,454,475,487]

private def s62 : List ℕ := [456,460,485,503]

private def s63 : List ℕ := [427,443,489,490]

private def s64 : List ℕ := [431,447,501,503]

private def s65 : List ℕ := [458,488,490,492]

private def s66 : List ℕ := [433,434,448,461]

private def s67 : List ℕ := [430,461,491,492]

private def s68 : List ℕ := [418,431,436,477]

private def s69 : List ℕ := [462,479,505,565]

private def s70 : List ℕ := [451,465,482,485]

private def s71 : List ℕ := [435,467,496,568]

private def s72 : List ℕ := [473,540,556,582]

private def s73 : List ℕ := [446,447,457,497]

private def s74 : List ℕ := [485,497,513,544]

private def s75 : List ℕ := [439,458,461,545]

private def s76 : List ℕ := [439,446,471,543]

private def s77 : List ℕ := [478,516,532,544]

private def s78 : List ℕ := [429,464,489,506]

private def s79 : List ℕ := [462,476,487,507]

private def s80 : List ℕ := [461,478,493,506]

private def s81 : List ℕ := [444,480,492,509]

private def s82 : List ℕ := [450,480,509,520]

private def s83 : List ℕ := [453,481,510,523]

private def s84 : List ℕ := [439,466,494,496]

private def s85 : List ℕ := [469,552,568,569]

private def s86 : List ℕ := [443,471,487,540]

private def s87 : List ℕ := [471,485,524,542]

private def s88 : List ℕ := [452,457,474,543]

private def s89 : List ℕ := [490,498,500,514]

private def s90 : List ℕ := [457,474,531,545]

private def s91 : List ℕ := [461,502,516,534]

private def s92 : List ℕ := [443,455,521,534]

private def s93 : List ℕ := [447,470,522,530]

private def s94 : List ℕ := [431,517,532,536]

private def s95 : List ℕ := [488,493,495,523]

private def s96 : List ℕ := [451,464,478,495]

private def s97 : List ℕ := [465,494,508,522]

private def s98 : List ℕ := [435,482,495,595]

private def s99 : List ℕ := [467,495,544,609]

private def s100 : List ℕ := [443,468,486,568]

private def s101 : List ℕ := [502,514,538,570]

private def s102 : List ℕ := [486,488,517,544]

private def s103 : List ℕ := [485,489,503,516]

private def s104 : List ℕ := [455,468,487,531]

private def s105 : List ℕ := [482,503,548,574]

private def s106 : List ℕ := [444,478,502,533]

private def s107 : List ℕ := [518,519,545,549]

private def s108 : List ℕ := [477,478,493,495]

private def s109 : List ℕ := [477,508,519,520]

private def s110 : List ℕ := [479,480,507,520]

private def s111 : List ℕ := [481,506,524,538]

private def s112 : List ℕ := [498,524,527,540]

private def s113 : List ℕ := [469,497,499,568]

private def s114 : List ℕ := [515,568,570,584]

private def s115 : List ℕ := [458,483,501,516]

private def s116 : List ℕ := [467,511,513,541]

private def s117 : List ℕ := [500,502,531,585]

private def s118 : List ℕ := [462,559,560,561]

private def s119 : List ℕ := [446,462,500,577]

private def s120 : List ℕ := [493,501,559,561]

private def s121 : List ℕ := [464,520,546,579]

private def s122 : List ℕ := [480,492,493,519]

private def s123 : List ℕ := [491,492,522,550]

private def s124 : List ℕ := [461,474,492,496]

private def s125 : List ℕ := [488,493,550,609]

private def s126 : List ℕ := [469,498,508,525]

private def s127 : List ℕ := [498,524,581,582]

private def s128 : List ℕ := [453,502,514,583]

private def s129 : List ℕ := [488,513,539,571]

private def s130 : List ℕ := [512,513,530,532]

private def s131 : List ℕ := [514,530,559,573]

private def s132 : List ℕ := [475,503,516,574]

private def s133 : List ℕ := [484,505,560,574]

private def s134 : List ℕ := [461,506,515,546]

private def s135 : List ℕ := [498,503,506,563]

private def s136 : List ℕ := [563,564,565,591]

private def s137 : List ℕ := [466,552,566,567]

private def s138 : List ℕ := [495,537,554,621]

private def s139 : List ℕ := [437,463,507,538]

private def s140 : List ℕ := [552,553,555,621]

private def s141 : List ℕ := [439,482,483,498]

private def s142 : List ℕ := [538,539,597,609]

private def s143 : List ℕ := [486,543,558,559]

private def s144 : List ℕ := [486,487,545,557]

private def s145 : List ℕ := [503,515,543,558]

private def s146 : List ℕ := [488,514,547,573]

private def s147 : List ℕ := [502,518,529,531]

private def s148 : List ℕ := [533,590,591,605]

private def s149 : List ℕ := [478,494,538,561]

private def s150 : List ℕ := [534,561,565,608]

private def s151 : List ℕ := [510,566,580,609]

private def s152 : List ℕ := [494,495,534,551]

private def s153 : List ℕ := [509,521,537,582]

private def s154 : List ℕ := [508,528,552,553]

private def s155 : List ℕ := [496,512,552,626]

private def s156 : List ℕ := [473,513,555,640]

private def s157 : List ℕ := [499,533,540,581]

private def s158 : List ℕ := [483,542,570,614]

private def s159 : List ℕ := [488,528,545,556]

private def s160 : List ℕ := [530,533,542,631]

private def s161 : List ℕ := [530,573,579,603]

private def s162 : List ℕ := [520,533,534,604]

private def s163 : List ℕ := [533,536,575,592]

private def s164 : List ℕ := [494,520,562,576]

private def s165 : List ℕ := [535,549,553,609]

private def s166 : List ℕ := [507,509,553,580]

private def s167 : List ℕ := [508,509,565,580]

private def s168 : List ℕ := [510,565,566,583]

private def s169 : List ℕ := [528,551,568,584]

private def s170 : List ℕ := [513,526,571,641]

private def s171 : List ℕ := [526,532,554,573]

private def s172 : List ℕ := [496,527,543,600]

private def s173 : List ℕ := [529,559,574,657]

private def s174 : List ℕ := [477,517,546,631]

private def s175 : List ℕ := [546,575,585,593]

private def s176 : List ℕ := [490,520,532,547]

private def s177 : List ℕ := [532,544,547,605]

private def s178 : List ℕ := [533,564,567,606]

private def s179 : List ℕ := [553,591,595,609]

private def s180 : List ℕ := [509,521,523,625]

private def s181 : List ℕ := [497,535,536,579]

private def s182 : List ℕ := [540,580,596,652]

private def s183 : List ℕ := [516,525,567,614]

private def s184 : List ℕ := [513,535,555,600]

private def s185 : List ℕ := [527,568,571,599]

private def s186 : List ℕ := [542,587,588]

private def s187 : List ℕ := [498,516,556]

private def s188 : List ℕ := [539,561,643]

private def s189 : List ℕ := [535,589,647]

private def s190 : List ℕ := [521,550,604]

private def s191 : List ℕ := [545,563,564]

private def s192 : List ℕ := [562,621,622]

private def s193 : List ℕ := [491,509,637]

private def s194 : List ℕ := [544,569,592]

private def s195 : List ℕ := [525,580,581]

private def s196 : List ℕ := [521,538,567]

private def s197 : List ℕ := [551,612,613]

private def s198 : List ℕ := [542,543,554]

private def s199 : List ℕ := [523,568,600]

private def s200 : List ℕ := [555,586,601]

private def s201 : List ℕ := [529,543,604]

private def s202 : List ℕ := [575,603,659]

private def s203 : List ℕ := [522,559,575]

private def s204 : List ℕ := [541,547,560]

private def s205 : List ℕ := [532,560,590]

private def s206 : List ℕ := [533,551,634]

private def s207 : List ℕ := [563,596,619]

private def s208 : List ℕ := [539,637,639]

private def s209 : List ℕ := [569,584,609]

private def s210 : List ℕ := [553,595]

private def s211 : List ℕ := [552,656]

private def s212 : List ℕ := [497,569]

private def s213 : List ℕ := [598,683]

private def s214 : List ℕ := [532,631]

private def s215 : List ℕ := [633,643]

private def s216 : List ℕ := [562,620]

private def s217 : List ℕ := [532,661]

private def s218 : List ℕ := [522,646]

private def s219 : List ℕ := [556,566]

private def s220 : List ℕ := [593,619]

private def s221 : List ℕ := [535,552]

private def s222 : List ℕ := [579,636]

private def s223 : List ℕ := [581,613]

private def s224 : List ℕ := [549,569]

private def s225 : List ℕ := [610,612]

private def s226 : List ℕ := [570,601]

private def s227 : List ℕ := [613,630]

private def s228 : List ℕ := [573,660]

private def s229 : List ℕ := [532,600]

private def s230 : List ℕ := [616,658]

private def s231 : List ℕ := [565,592]

private def s232 : List ℕ := [562,647]

private def s233 : List ℕ := [564,677]

private def s234 : List ℕ := [582,664]

private def s235 : List ℕ := [524,609]

private def s236 : List ℕ := [579,622]

private def s237 : List ℕ := [553,595]

private def s238 : List ℕ := [579,683]

private def s239 : List ℕ := [557,597]

private def s240 : List ℕ := [598,656]

private def s241 : List ℕ := [526,658]

private def s242 : List ℕ := [576,597]

private def s243 : List ℕ := [631,659]

private def s244 : List ℕ := [563,662]

private def s245 : List ℕ := [533,674]

private def s246 : List ℕ := [592,658]

private def s247 : List ℕ := [577,581]

private def s248 : List ℕ := [573,621]

private def s249 : List ℕ := [547,620]

private def s250 : List ℕ := [565,605]

private def s251 : List ℕ := [640,666]

private def s252 : List ℕ := [628,671]

private def s253 : List ℕ := [537,613]

private def s254 : List ℕ := [599,653]

private def s255 : List ℕ := [572,657]

private def s256 : List ℕ := [559,643]

private def s257 : List ℕ := [600,603]

private def s258 : List ℕ := [630,644]

private def s259 : List ℕ := [589,691]

private def s260 : List ℕ := [549,620]

private def s261 : List ℕ := [576,648]

private def s262 : List ℕ := [594,650]

private def s263 : List ℕ := [560,562]

private def s264 : List ℕ := [591,708]

private def s265 : List ℕ := [594,612]

private def s266 : List ℕ := [563,610]

private def s267 : List ℕ := [642,696]

private def s268 : List ℕ := [558,613]

private def s269 : List ℕ := [611,614]

private def s270 : List ℕ := [599,630]

private def s271 : List ℕ := [673,703]

private def s272 : List ℕ := [634,678]

private def s273 : List ℕ := [605,662]

private def s274 : List ℕ := [562,663]

private def s275 : List ℕ := [546,719]

private def s276 : List ℕ := [597,647]

private def s277 : List ℕ := [608,693]

private def s278 : List ℕ := [568,637]

private def s279 : List ℕ := [654,680]

private def s280 : List ℕ := [597,598]

private def s281 : List ℕ := [697,698]

private def s282 : List ℕ := [557,573]

private def s283 : List ℕ := [641,654]

private def s284 : List ℕ := [602,645]

private def s285 : List ℕ := [647,673]

private def s286 : List ℕ := [617,648]

private def s287 : List ℕ := [619,633]

private def s288 : List ℕ := [619,692]

private def s289 : List ℕ := [561,620]

private def s290 : List ℕ := [605,748]

private def s291 : List ℕ := [627,680]

private def s292 : List ℕ := [593,609]

private def s293 : List ℕ := [607,636]

private def s294 : List ℕ := [652,684]

private def s295 : List ℕ := [614,628]

private def s296 : List ℕ := [580,625]

private def s297 : List ℕ := [613,639]

private def s298 : List ℕ := [643,658]

private def s299 : List ℕ := [633,645]

private def s300 : List ℕ := [662,704]

private def s301 : List ℕ := [589,693]

private def s302 : List ℕ := [592,662]

private def s303 : List ℕ := [591,633]

private def s304 : List ℕ := [633,708]

private def s305 : List ℕ := [652,709]

private def s306 : List ℕ := [639,670]

private def s307 : List ℕ := [667,683]

private def s308 : List ℕ := [626,713]

private def s309 : List ℕ := [626,659]

private def s310 : List ℕ := [627,629]

private def s311 : List ℕ := [612,613]

private def s312 : List ℕ := [656,657]

private def s313 : List ℕ := [598,616]

private def s314 : List ℕ := [675,731]

private def s315 : List ℕ := [623,662]

private def s316 : List ℕ := [604,663]

private def s317 : List ℕ := [588,690]

private def s318 : List ℕ := [623,647]

private def s319 : List ℕ := [650,666]

private def s320 : List ℕ := [619,739]

private def s321 : List ℕ := [615,652]

private def s322 : List ℕ := [634,655]

private def s323 : List ℕ := [625,712]

private def s324 : List ℕ := [640,658]

private def s325 : List ℕ := [659,701]

private def s326 : List ℕ := [586,645]

private def s327 : List ℕ := [655,689]

private def s328 : List ℕ := [630,632]

private def s329 : List ℕ := [732,761]

private def s330 : List ℕ := [590,623]

private def s331 : List ℕ := [676,678]

private def s332 : List ℕ := [664,695]

private def s333 : List ℕ := [622,639]

private def s334 : List ℕ := [650,694]

private def s335 : List ℕ := [634,656]

private def s336 : List ℕ := [621,725]

private def s337 : List ℕ := [635,644]

private def s338 : List ℕ := [668,711]

private def s339 : List ℕ := [672,729]

private def s340 : List ℕ := [599,717]

private def s341 : List ℕ := [645,743]

private def s342 : List ℕ := [704,706]

private def s343 : List ℕ := [721,735]

private def s344 : List ℕ := [606,650]

private def s345 : List ℕ := [644,719]

private def s346 : List ℕ := [667,676]

private def s347 : List ℕ := [710,752]

private def s348 : List ℕ := [670,697]

private def s349 : List ℕ := [640,725]

private def s350 : List ℕ := [657,726]

private def s351 : List ℕ := [642,654]

private def s352 : List ℕ := [670,697]

private def s353 : List ℕ := [644,729]

private def s354 : List ℕ := [613,684]

private def s355 : List ℕ := [674,700]

private def s356 : List ℕ := [632,702]

private def s357 : List ℕ := [664,760]

private def s358 : List ℕ := [635,647]

private def s359 : List ℕ := [690,732]

private def s360 : List ℕ := [653,665]

private def s361 : List ℕ := [634,678]

private def s362 : List ℕ := [694,751]

private def s363 : List ℕ := [684,700]

private def s364 : List ℕ := [640,683]

private def s365 : List ℕ := [683,741]

private def s366 : List ℕ := [684,759]

private def s367 : List ℕ := [660,686]

private def s368 : List ℕ := [654,671]

private def s369 : List ℕ := [687,729]

private def s370 : List ℕ := [629,705]

private def s371 : List ℕ := [673,748]

private def s372 : List ℕ := [708,734]

private def s373 : List ℕ := [651,720]

private def s374 : List ℕ := [679,722]

private def s375 : List ℕ := [665,708]

private def s376 : List ℕ := [649,723]

private def s377 : List ℕ := [650,693]

private def s378 : List ℕ := [668,677]

private def s379 : List ℕ := [727,769]

private def s380 : List ℕ := [672,675]

private def s381 : List ℕ := [728,758]

private def s382 : List ℕ := [658,674]

private def s383 : List ℕ := [717,729]

private def s384 : List ℕ := [643,688]

private def s385 : List ℕ := [705,731]

private def s386 : List ℕ := [694,763]

private def s387 : List ℕ := [681,708]

private def s388 : List ℕ := [735,737]

private def s389 : List ℕ := [651,652]

private def s390 : List ℕ := [723,738]

private def s391 : List ℕ := [638,664]

private def s392 : List ℕ := [681,751]

private def s393 : List ℕ := [730,742]

private def s394 : List ℕ := [671,773]

private def s395 : List ℕ := [644,755]

private def s396 : List ℕ := [687,726]

private def s397 : List ℕ := [688,732]

private def s398 : List ℕ := [691,718]

private def s399 : List ℕ := [688,735]

private def s400 : List ℕ := [662,720]

private def s401 : List ℕ := [689,706]

private def s402 : List ℕ := [706,780]

private def s403 : List ℕ := [781,783]

private def s404 : List ℕ := [756,770]

private def s405 : List ℕ := [685,728]

private def s406 : List ℕ := [682,709]

private def s407 : List ℕ := [741,771]

private def s408 : List ℕ := [672,801]

private def s409 : List ℕ := [705,786]

private def s410 : List ℕ := [748,787]

private def s411 : List ℕ := [734,747]

private def s412 : List ℕ := [690,763]

private def s413 : List ℕ := [707,718]

private def s414 : List ℕ := [750,777]

private def s415 : List ℕ := [696,736]

private def s416 : List ℕ := [661,706]

private def s417 : List ℕ := [721,795]

private def s418 : List ℕ := [724,728]

private def s419 : List ℕ := [695,741]

private def s420 : List ℕ := [726,813]

private def s421 : List ℕ := [640,712]

private def s422 : List ℕ := [756,798]

private def s423 : List ℕ := [703,746]

private def s424 : List ℕ := [758,830]

private def s425 : List ℕ := [717,736]

private def s426 : List ℕ := [671,730]

private def s427 : List ℕ := [704,787]

private def s428 : List ℕ := [751,820]

private def s429 : List ℕ := [766,796]

private def s430 : List ℕ := [693,725]

private def s431 : List ℕ := [721,738]

private def s432 : List ℕ := [679,738]

private def s433 : List ℕ := [680,766]

private def s434 : List ℕ := [697,751]

private def s435 : List ℕ := [726,772]

private def s436 : List ℕ := [701,727]

private def s437 : List ℕ := [697,729]

private def s438 : List ℕ := [697,729]

private def s439 : List ℕ := [698,730]

private def s440 : List ℕ := [715,717]

private def s441 : List ℕ := [745,760]

private def s442 : List ℕ := [719,792]

private def s443 : List ℕ := [736,764]

private def s444 : List ℕ := [689,722]

private def s445 : List ℕ := [735,749]

private def s446 : List ℕ := [708,766]

private def s447 : List ℕ := [710,794]

private def s448 : List ℕ := [726,797]

private def s449 : List ℕ := [728,740]

private def s450 : List ℕ := [726,729]

private def s451 : List ℕ := [710,742]

private def s452 : List ℕ := [801,831]

private def s453 : List ℕ := [749]

private def s454 : List ℕ := [774]

private def s455 : List ℕ := [687]

private def s456 : List ℕ := [791]

private def s457 : List ℕ := [766]

private def s458 : List ℕ := [721]

private def s459 : List ℕ := [765]

private def s460 : List ℕ := [739]

private def s461 : List ℕ := [755]

private def s462 : List ℕ := [753]

private def s463 : List ℕ := [769]

private def s464 : List ℕ := [759]

private def s465 : List ℕ := [758]

private def s466 : List ℕ := [758]

private def s467 : List ℕ := [759]

private def s468 : List ℕ := [761]

private def s469 : List ℕ := [729]

private def s470 : List ℕ := [729]

private def s471 : List ℕ := [730]

private def s472 : List ℕ := [749]

private def s473 : List ℕ := [793]

private def s474 : List ℕ := [768]

private def s475 : List ℕ := [739]

private def s476 : List ℕ := [770]

private def s477 : List ℕ := [757]

private def s478 : List ℕ := [786]

private def s479 : List ℕ := [817]

private def s480 : List ℕ := [733]

private def s481 : List ℕ := [758]

private def s482 : List ℕ := [774]

private def s483 : List ℕ := [715]

private def s484 : List ℕ := [803]

private def s485 : List ℕ := [750]

private def s486 : List ℕ := [807]

private def s487 : List ℕ := [738]

private def s488 : List ℕ := [735]

private def s489 : List ℕ := [751]

private def s490 : List ℕ := [827]

private def s491 : List ℕ := [801]

private def s492 : List ℕ := [788]

private def s493 : List ℕ := [800]

private def s494 : List ℕ := [741]

private def s495 : List ℕ := []

private theorem s0_range : s0 = List.range 888 := by decide +kernel

private def boundValues : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] ++ [25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49] ++ [50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] ++ [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99] ++ [100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124] ++ [125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] ++ [150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174] ++ [175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199] ++ [200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224] ++ [225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249] ++ [250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274] ++ [275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299] ++ [300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324] ++ [325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349] ++ [350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374] ++ [375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399] ++ [400,401,402,403,404,405,406,407,408,409,410,411,412,413,414,415,416,417,418,419,420,421,422,423,424] ++ [425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,449] ++ [450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474] ++ [475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499] ++ [500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524] ++ [525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,549] ++ [550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574] ++ [575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599] ++ [600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624] ++ [625,626,627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649] ++ [650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674] ++ [675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699] ++ [700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724] ++ [725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749] ++ [750,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,774] ++ [775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,798,799] ++ [800,801,802,803,804,805,806,807,808,809,810,811,812,813,814,815,816,817,818,819,820,821,822,823,824] ++ [825,826,827,828,829,830,831,832,833,834,835,836,837,838,839,840,841,842,843,844,845,846,847,848,849] ++ [850,851,852,853,854,855,856,857,858,859,860,861,862,863,864,865,866,867,868,869,870,871,872,873,874] ++ [875,876,877,878,879,880,881,882,883,884,885,886,887,888]

private theorem boundValues_range : boundValues = List.range (888+1) := by decide +kernel

private def b0 : PLift (([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b1 : PLift (([25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b2 : PLift (([50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b3 : PLift (([75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b4 : PLift (([100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b5 : PLift (([125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b6 : PLift (([150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b7 : PLift (([175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b8 : PLift (([200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b9 : PLift (([225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b10 : PLift (([250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b11 : PLift (([275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b12 : PLift (([300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b13 : PLift (([325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b14 : PLift (([350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b15 : PLift (([375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b16 : PLift (([400,401,402,403,404,405,406,407,408,409,410,411,412,413,414,415,416,417,418,419,420,421,422,423,424] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b17 : PLift (([425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,449] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b18 : PLift (([450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b19 : PLift (([475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b20 : PLift (([500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b21 : PLift (([525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,549] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b22 : PLift (([550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b23 : PLift (([575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b24 : PLift (([600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b25 : PLift (([625,626,627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b26 : PLift (([650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b27 : PLift (([675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b28 : PLift (([700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b29 : PLift (([725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b30 : PLift (([750,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,774] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b31 : PLift (([775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,798,799] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b32 : PLift (([800,801,802,803,804,805,806,807,808,809,810,811,812,813,814,815,816,817,818,819,820,821,822,823,824] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b33 : PLift (([825,826,827,828,829,830,831,832,833,834,835,836,837,838,839,840,841,842,843,844,845,846,847,848,849] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b34 : PLift (([850,851,852,853,854,855,856,857,858,859,860,861,862,863,864,865,866,867,868,869,870,871,872,873,874] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def b35 : PLift (([875,876,877,878,879,880,881,882,883,884,885,886,887,888] : List ℕ).all (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by decide +kernel⟩

private def checkedBound : PLift ((List.range (888+1)).all
    (fun x => decide (fastF 12 x + 12*(12+1)+1 ≤ 888)) = true) := ⟨by
  rw [← boundValues_range]
  exact (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true b0.down b1.down) b2.down) b3.down) b4.down) b5.down) b6.down) b7.down) b8.down) b9.down) b10.down) b11.down) b12.down) b13.down) b14.down) b15.down) b16.down) b17.down) b18.down) b19.down) b20.down) b21.down) b22.down) b23.down) b24.down) b25.down) b26.down) b27.down) b28.down) b29.down) b30.down) b31.down) b32.down) b33.down) b34.down) b35.down)⟩

private def e0_0 : PLift (([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_1 : PLift (([25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_2 : PLift (([50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_3 : PLift (([75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_4 : PLift (([100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_5 : PLift (([125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_6 : PLift (([150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_7 : PLift (([175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_8 : PLift (([200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_9 : PLift (([225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_10 : PLift (([250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_11 : PLift (([275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_12 : PLift (([300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_13 : PLift (([325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_14 : PLift (([350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_15 : PLift (([375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_16 : PLift (([400,401,402,403,404,405,406,407,408,409,410,411,412,413,414,415,416,417,418,419,420,421,422,423,424] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_17 : PLift (([425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,449] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_18 : PLift (([450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_19 : PLift (([475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_20 : PLift (([500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_21 : PLift (([525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,549] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_22 : PLift (([550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_23 : PLift (([575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_24 : PLift (([600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_25 : PLift (([625,626,627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_26 : PLift (([650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_27 : PLift (([675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_28 : PLift (([700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_29 : PLift (([725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_30 : PLift (([750,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,774] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_31 : PLift (([775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,798,799] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_32 : PLift (([800,801,802,803,804,805,806,807,808,809,810,811,812,813,814,815,816,817,818,819,820,821,822,823,824] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_33 : PLift (([825,826,827,828,829,830,831,832,833,834,835,836,837,838,839,840,841,842,843,844,845,846,847,848,849] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_34 : PLift (([850,851,852,853,854,855,856,857,858,859,860,861,862,863,864,865,866,867,868,869,870,871,872,873,874] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0_35 : PLift (([875,876,877,878,879,880,881,882,883,884,885,886,887] : List ℕ).all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by decide +kernel⟩

private def e0 : PLift (s0.all (fun x => decide (0 ≤ fastF 12 x ∧ (0 = fastF 12 x ∨ 888+0-fastF 12 x ∈ s1))) = true) := ⟨by
  exact (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true e0_0.down e0_1.down) e0_2.down) e0_3.down) e0_4.down) e0_5.down) e0_6.down) e0_7.down) e0_8.down) e0_9.down) e0_10.down) e0_11.down) e0_12.down) e0_13.down) e0_14.down) e0_15.down) e0_16.down) e0_17.down) e0_18.down) e0_19.down) e0_20.down) e0_21.down) e0_22.down) e0_23.down) e0_24.down) e0_25.down) e0_26.down) e0_27.down) e0_28.down) e0_29.down) e0_30.down) e0_31.down) e0_32.down) e0_33.down) e0_34.down) e0_35.down)⟩

private def e1_0 : PLift (([207,208,209,210,220,221,222,224,225,226,233,234,235,237,238,239,240,241,246,247,248,250,251,252,253] : List ℕ).all (fun x => decide (1 ≤ fastF 12 x ∧ (1 = fastF 12 x ∨ 888+1-fastF 12 x ∈ s2))) = true) := ⟨by decide +kernel⟩

private def e1_1 : PLift (([254,255,256,259,260,261,263,264,265,266,267,268,269,270,271,272,273,274,276,277,278,279,280,281,282] : List ℕ).all (fun x => decide (1 ≤ fastF 12 x ∧ (1 = fastF 12 x ∨ 888+1-fastF 12 x ∈ s2))) = true) := ⟨by decide +kernel⟩

private def e1_2 : PLift (([283,284,285,286,287,289,290,291,292,293,294,295,296,297,298,299,300,302,303,304,305,306,307,308,309] : List ℕ).all (fun x => decide (1 ≤ fastF 12 x ∧ (1 = fastF 12 x ∨ 888+1-fastF 12 x ∈ s2))) = true) := ⟨by decide +kernel⟩

private def e1_3 : PLift (([310,311,312,313,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335] : List ℕ).all (fun x => decide (1 ≤ fastF 12 x ∧ (1 = fastF 12 x ∨ 888+1-fastF 12 x ∈ s2))) = true) := ⟨by decide +kernel⟩

private def e1_4 : PLift (([336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360] : List ℕ).all (fun x => decide (1 ≤ fastF 12 x ∧ (1 = fastF 12 x ∨ 888+1-fastF 12 x ∈ s2))) = true) := ⟨by decide +kernel⟩

private def e1_5 : PLift (([361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385] : List ℕ).all (fun x => decide (1 ≤ fastF 12 x ∧ (1 = fastF 12 x ∨ 888+1-fastF 12 x ∈ s2))) = true) := ⟨by decide +kernel⟩

private def e1_6 : PLift (([386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,410] : List ℕ).all (fun x => decide (1 ≤ fastF 12 x ∧ (1 = fastF 12 x ∨ 888+1-fastF 12 x ∈ s2))) = true) := ⟨by decide +kernel⟩

private def e1_7 : PLift (([411,412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435] : List ℕ).all (fun x => decide (1 ≤ fastF 12 x ∧ (1 = fastF 12 x ∨ 888+1-fastF 12 x ∈ s2))) = true) := ⟨by decide +kernel⟩

private def e1_8 : PLift (([436,437,438,439,440,441,442,443,444,445,446,447,448,449,450,451,452,453,454,455,456,457,458,459,460] : List ℕ).all (fun x => decide (1 ≤ fastF 12 x ∧ (1 = fastF 12 x ∨ 888+1-fastF 12 x ∈ s2))) = true) := ⟨by decide +kernel⟩

private def e1_9 : PLift (([461,462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485] : List ℕ).all (fun x => decide (1 ≤ fastF 12 x ∧ (1 = fastF 12 x ∨ 888+1-fastF 12 x ∈ s2))) = true) := ⟨by decide +kernel⟩

private def e1_10 : PLift (([486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510] : List ℕ).all (fun x => decide (1 ≤ fastF 12 x ∧ (1 = fastF 12 x ∨ 888+1-fastF 12 x ∈ s2))) = true) := ⟨by decide +kernel⟩

private def e1_11 : PLift (([511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535] : List ℕ).all (fun x => decide (1 ≤ fastF 12 x ∧ (1 = fastF 12 x ∨ 888+1-fastF 12 x ∈ s2))) = true) := ⟨by decide +kernel⟩

private def e1_12 : PLift (([536,537,539,540,541,542,543,544,545,546,547,548,549,550,552,553,554,555,556,557,558,559,560,561,562] : List ℕ).all (fun x => decide (1 ≤ fastF 12 x ∧ (1 = fastF 12 x ∨ 888+1-fastF 12 x ∈ s2))) = true) := ⟨by decide +kernel⟩

private def e1_13 : PLift (([563,565,566,567,568,569,570,571,572,573,574,575,576,578,580,581,582,583,584,585,586,587,588,589,591] : List ℕ).all (fun x => decide (1 ≤ fastF 12 x ∧ (1 = fastF 12 x ∨ 888+1-fastF 12 x ∈ s2))) = true) := ⟨by decide +kernel⟩

private def e1_14 : PLift (([593,594,595,596,597,598,599,600,601,602,604,606,607,608,609,610,611,612,613,614,615,619,620,621,622] : List ℕ).all (fun x => decide (1 ≤ fastF 12 x ∧ (1 = fastF 12 x ∨ 888+1-fastF 12 x ∈ s2))) = true) := ⟨by decide +kernel⟩

private def e1_15 : PLift (([623,624,625,626,627,628,632,633,634,635,636,637,638,639,640,641,645,646,647,648,649,650,651,652,653] : List ℕ).all (fun x => decide (1 ≤ fastF 12 x ∧ (1 = fastF 12 x ∨ 888+1-fastF 12 x ∈ s2))) = true) := ⟨by decide +kernel⟩

private def e1_16 : PLift (([654,659,660,661,662,663,664,665,666,667,672,673,674,675,676,677,678,679,680,685,686,688,689,690,691] : List ℕ).all (fun x => decide (1 ≤ fastF 12 x ∧ (1 = fastF 12 x ∨ 888+1-fastF 12 x ∈ s2))) = true) := ⟨by decide +kernel⟩

private def e1_17 : PLift (([692,693,698,699,701,702,703,704,705,706,711,712,714,715,716,717,718,719,725,727,728,729,730,731,732] : List ℕ).all (fun x => decide (1 ≤ fastF 12 x ∧ (1 = fastF 12 x ∨ 888+1-fastF 12 x ∈ s2))) = true) := ⟨by decide +kernel⟩

private def e1_18 : PLift (([738,740,741,742,743,744,745,751,754,755,756,757,758,764,767,768,769,770,771,780,781,782,783,784,793] : List ℕ).all (fun x => decide (1 ≤ fastF 12 x ∧ (1 = fastF 12 x ∨ 888+1-fastF 12 x ∈ s2))) = true) := ⟨by decide +kernel⟩

private def e1_19 : PLift (([794,795,796,797,807,808,809,810,820,821,822,823,833,835,836,848,849,861,862,875] : List ℕ).all (fun x => decide (1 ≤ fastF 12 x ∧ (1 = fastF 12 x ∨ 888+1-fastF 12 x ∈ s2))) = true) := ⟨by decide +kernel⟩

private def e1 : PLift (s1.all (fun x => decide (1 ≤ fastF 12 x ∧ (1 = fastF 12 x ∨ 888+1-fastF 12 x ∈ s2))) = true) := ⟨by
  exact (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true e1_0.down e1_1.down) e1_2.down) e1_3.down) e1_4.down) e1_5.down) e1_6.down) e1_7.down) e1_8.down) e1_9.down) e1_10.down) e1_11.down) e1_12.down) e1_13.down) e1_14.down) e1_15.down) e1_16.down) e1_17.down) e1_18.down) e1_19.down)⟩

private def e2_0 : PLift (([248,249,253,254,256,260,261,262,266,269,271,273,274,275,277,278,279,280,281,282,283,284,286,288,290] : List ℕ).all (fun x => decide (2 ≤ fastF 12 x ∧ (2 = fastF 12 x ∨ 888+2-fastF 12 x ∈ s3))) = true) := ⟨by decide +kernel⟩

private def e2_1 : PLift (([291,292,293,294,295,296,297,299,300,301,303,305,306,307,309,310,312,313,314,316,317,318,319,320,321] : List ℕ).all (fun x => decide (2 ≤ fastF 12 x ∧ (2 = fastF 12 x ∨ 888+2-fastF 12 x ∈ s3))) = true) := ⟨by decide +kernel⟩

private def e2_2 : PLift (([322,323,325,326,327,329,330,331,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349] : List ℕ).all (fun x => decide (2 ≤ fastF 12 x ∧ (2 = fastF 12 x ∨ 888+2-fastF 12 x ∈ s3))) = true) := ⟨by decide +kernel⟩

private def e2_3 : PLift (([350,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375] : List ℕ).all (fun x => decide (2 ≤ fastF 12 x ∧ (2 = fastF 12 x ∨ 888+2-fastF 12 x ∈ s3))) = true) := ⟨by decide +kernel⟩

private def e2_4 : PLift (([376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,394,395,396,397,398,399,400,401] : List ℕ).all (fun x => decide (2 ≤ fastF 12 x ∧ (2 = fastF 12 x ∨ 888+2-fastF 12 x ∈ s3))) = true) := ⟨by decide +kernel⟩

private def e2_5 : PLift (([402,403,404,405,406,407,408,409,410,411,412,413,414,415,416,417,418,419,421,422,423,424,425,426,427] : List ℕ).all (fun x => decide (2 ≤ fastF 12 x ∧ (2 = fastF 12 x ∨ 888+2-fastF 12 x ∈ s3))) = true) := ⟨by decide +kernel⟩

private def e2_6 : PLift (([428,429,430,431,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,449,450,451,452,453] : List ℕ).all (fun x => decide (2 ≤ fastF 12 x ∧ (2 = fastF 12 x ∨ 888+2-fastF 12 x ∈ s3))) = true) := ⟨by decide +kernel⟩

private def e2_7 : PLift (([454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,477,478] : List ℕ).all (fun x => decide (2 ≤ fastF 12 x ∧ (2 = fastF 12 x ∨ 888+2-fastF 12 x ∈ s3))) = true) := ⟨by decide +kernel⟩

private def e2_8 : PLift (([479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503] : List ℕ).all (fun x => decide (2 ≤ fastF 12 x ∧ (2 = fastF 12 x ∨ 888+2-fastF 12 x ∈ s3))) = true) := ⟨by decide +kernel⟩

private def e2_9 : PLift (([504,505,506,507,508,509,510,511,512,515,516,517,518,519,520,521,522,523,524,525,526,527,530,531,532] : List ℕ).all (fun x => decide (2 ≤ fastF 12 x ∧ (2 = fastF 12 x ∨ 888+2-fastF 12 x ∈ s3))) = true) := ⟨by decide +kernel⟩

private def e2_10 : PLift (([533,534,535,536,537,538,541,542,543,544,546,547,548,549,550,551,558,559,560,561,562,564,573,574,575] : List ℕ).all (fun x => decide (2 ≤ fastF 12 x ∧ (2 = fastF 12 x ∨ 888+2-fastF 12 x ∈ s3))) = true) := ⟨by decide +kernel⟩

private def e2_11 : PLift (([576,577,587,588,589,590,603,629] : List ℕ).all (fun x => decide (2 ≤ fastF 12 x ∧ (2 = fastF 12 x ∨ 888+2-fastF 12 x ∈ s3))) = true) := ⟨by decide +kernel⟩

private def e2 : PLift (s2.all (fun x => decide (2 ≤ fastF 12 x ∧ (2 = fastF 12 x ∨ 888+2-fastF 12 x ∈ s3))) = true) := ⟨by
  exact (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true e2_0.down e2_1.down) e2_2.down) e2_3.down) e2_4.down) e2_5.down) e2_6.down) e2_7.down) e2_8.down) e2_9.down) e2_10.down) e2_11.down)⟩

private def e3_0 : PLift (([305,314,330,332,340,341,345,346,348,353,354,357,358,359,363,366,367,370,371,372,373,374,375,376,380] : List ℕ).all (fun x => decide (3 ≤ fastF 12 x ∧ (3 = fastF 12 x ∨ 888+3-fastF 12 x ∈ s4))) = true) := ⟨by decide +kernel⟩

private def e3_1 : PLift (([383,384,385,386,387,388,389,390,391,392,393,396,397,398,399,400,401,402,403,404,405,406,409,410,411] : List ℕ).all (fun x => decide (3 ≤ fastF 12 x ∧ (3 = fastF 12 x ∨ 888+3-fastF 12 x ∈ s4))) = true) := ⟨by decide +kernel⟩

private def e3_2 : PLift (([412,413,414,415,416,417,418,419,422,423,424,425,426,427,428,429,430,431,432,433,435,436,437,438,439] : List ℕ).all (fun x => decide (3 ≤ fastF 12 x ∧ (3 = fastF 12 x ∨ 888+3-fastF 12 x ∈ s4))) = true) := ⟨by decide +kernel⟩

private def e3_3 : PLift (([440,441,442,443,444,445,446,447,449,450,451,452,453,454,455,456,457,458,459,461,462,463,464,465,466] : List ℕ).all (fun x => decide (3 ≤ fastF 12 x ∧ (3 = fastF 12 x ∨ 888+3-fastF 12 x ∈ s4))) = true) := ⟨by decide +kernel⟩

private def e3_4 : PLift (([467,468,469,470,471,472,473,475,476,477,478,479,480,481,482,483,484,485,486,487,489,490,491,492,493] : List ℕ).all (fun x => decide (3 ≤ fastF 12 x ∧ (3 = fastF 12 x ∨ 888+3-fastF 12 x ∈ s4))) = true) := ⟨by decide +kernel⟩

private def e3_5 : PLift (([494,495,496,497,498,499,500,504,505,506,507,509,510,511,512,513,516,517,518,519,520,521,522,523,524] : List ℕ).all (fun x => decide (3 ≤ fastF 12 x ∧ (3 = fastF 12 x ∨ 888+3-fastF 12 x ∈ s4))) = true) := ⟨by decide +kernel⟩

private def e3_6 : PLift (([525,526,531,532,534,535,536,538,539,547,548,549,550,551,562,563,564,565,576,577,578,590,604] : List ℕ).all (fun x => decide (3 ≤ fastF 12 x ∧ (3 = fastF 12 x ∨ 888+3-fastF 12 x ∈ s4))) = true) := ⟨by decide +kernel⟩

private def e3 : PLift (s3.all (fun x => decide (3 ≤ fastF 12 x ∧ (3 = fastF 12 x ∨ 888+3-fastF 12 x ∈ s4))) = true) := ⟨by
  exact (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true (all_append_true e3_0.down e3_1.down) e3_2.down) e3_3.down) e3_4.down) e3_5.down) e3_6.down)⟩

private def e4_0 : PLift (([341,342,349,354,355,358,359,360,361,367,368,371,372,373,374,375,376,377,380,381,385,386,387,388,389] : List ℕ).all (fun x => decide (4 ≤ fastF 12 x ∧ (4 = fastF 12 x ∨ 888+4-fastF 12 x ∈ s5))) = true) := ⟨by decide +kernel⟩

private def e4_1 : PLift (([390,391,392,393,394,397,398,399,400,401,402,403,404,407,410,411,412,413,414,415,416,417,418,419,420] : List ℕ).all (fun x => decide (4 ≤ fastF 12 x ∧ (4 = fastF 12 x ∨ 888+4-fastF 12 x ∈ s5))) = true) := ⟨by decide +kernel⟩

private def e4_2 : PLift (([423,424,425,426,427,428,429,430,431,432,433,434,437,438,439,440,441,442,443,444,445,447,448,451,453] : List ℕ).all (fun x => decide (4 ≤ fastF 12 x ∧ (4 = fastF 12 x ∨ 888+4-fastF 12 x ∈ s5))) = true) := ⟨by decide +kernel⟩

private def e4_3 : PLift (([454,455,456,457,458,459,460,466,467,468,469,470,471,472,473,474,477,480,481,482,483,484,485,486,487] : List ℕ).all (fun x => decide (4 ≤ fastF 12 x ∧ (4 = fastF 12 x ∨ 888+4-fastF 12 x ∈ s5))) = true) := ⟨by decide +kernel⟩

private def e4_4 : PLift (([488,496,498,499,500,501,507,509,511,514,520,524,525,527] : List ℕ).all (fun x => decide (4 ≤ fastF 12 x ∧ (4 = fastF 12 x ∨ 888+4-fastF 12 x ∈ s5))) = true) := ⟨by decide +kernel⟩

private def e4 : PLift (s4.all (fun x => decide (4 ≤ fastF 12 x ∧ (4 = fastF 12 x ∨ 888+4-fastF 12 x ∈ s5))) = true) := ⟨by
  exact (all_append_true (all_append_true (all_append_true (all_append_true e4_0.down e4_1.down) e4_2.down) e4_3.down) e4_4.down)⟩

private def e5_0 : PLift (([361,369,375,376,381,382,385,386,387,389,391,394,395,398,399,400,401,402,403,407,408,411,412,413,414] : List ℕ).all (fun x => decide (5 ≤ fastF 12 x ∧ (5 = fastF 12 x ∨ 888+5-fastF 12 x ∈ s6))) = true) := ⟨by decide +kernel⟩

private def e5_1 : PLift (([415,416,417,418,419,421,424,425,426,427,428,429,430,431,432,439,440,441,442,443,444,445,446,453,454] : List ℕ).all (fun x => decide (5 ≤ fastF 12 x ∧ (5 = fastF 12 x ∨ 888+5-fastF 12 x ∈ s6))) = true) := ⟨by decide +kernel⟩

private def e5_2 : PLift (([455,456,457,458,459,460,461,466,468,469,470,471,472,473,474,481,482,484,485,486,487,488,489,497,498] : List ℕ).all (fun x => decide (5 ≤ fastF 12 x ∧ (5 = fastF 12 x ∨ 888+5-fastF 12 x ∈ s6))) = true) := ⟨by decide +kernel⟩

private def e5_3 : PLift (([511,512,513,514,526] : List ℕ).all (fun x => decide (5 ≤ fastF 12 x ∧ (5 = fastF 12 x ∨ 888+5-fastF 12 x ∈ s6))) = true) := ⟨by decide +kernel⟩

private def e5 : PLift (s5.all (fun x => decide (5 ≤ fastF 12 x ∧ (5 = fastF 12 x ∨ 888+5-fastF 12 x ∈ s6))) = true) := ⟨by
  exact (all_append_true (all_append_true (all_append_true e5_0.down e5_1.down) e5_2.down) e5_3.down)⟩

private def e6_0 : PLift (([361,369,370,382,383,386,387,388,389,390,396,399,400,401,402,404,405,409,412,413,414,415,416,417,418] : List ℕ).all (fun x => decide (6 ≤ fastF 12 x ∧ (6 = fastF 12 x ∨ 888+6-fastF 12 x ∈ s7))) = true) := ⟨by decide +kernel⟩

private def e6_1 : PLift (([419,420,425,427,428,429,430,431,432,441,442,443,444,445,446,455,456,457,458,459,460,461,469,470,471] : List ℕ).all (fun x => decide (6 ≤ fastF 12 x ∧ (6 = fastF 12 x ∨ 888+6-fastF 12 x ∈ s7))) = true) := ⟨by decide +kernel⟩

private def e6_2 : PLift (([472,473,474,475,476,485,487,489,499,500,514,515] : List ℕ).all (fun x => decide (6 ≤ fastF 12 x ∧ (6 = fastF 12 x ∨ 888+6-fastF 12 x ∈ s7))) = true) := ⟨by decide +kernel⟩

private def e6 : PLift (s6.all (fun x => decide (6 ≤ fastF 12 x ∧ (6 = fastF 12 x ∨ 888+6-fastF 12 x ∈ s7))) = true) := ⟨by
  exact (all_append_true (all_append_true e6_0.down e6_1.down) e6_2.down)⟩

private def e7_0 : PLift (([370,371,375,383,384,387,390,391,396,400,402,403,405,414,415,416,418,428,429,431,432,433,440,443,444] : List ℕ).all (fun x => decide (7 ≤ fastF 12 x ∧ (7 = fastF 12 x ∨ 888+7-fastF 12 x ∈ s8))) = true) := ⟨by decide +kernel⟩

private def e7_1 : PLift (([445,446,447,448,456,457,458,459,460,461,462,463,470,471,472,473,474,475,484,487,488,500,502] : List ℕ).all (fun x => decide (7 ≤ fastF 12 x ∧ (7 = fastF 12 x ∨ 888+7-fastF 12 x ∈ s8))) = true) := ⟨by decide +kernel⟩

private def e7 : PLift (s7.all (fun x => decide (7 ≤ fastF 12 x ∧ (7 = fastF 12 x ∨ 888+7-fastF 12 x ∈ s8))) = true) := ⟨by
  exact (all_append_true e7_0.down e7_1.down)⟩

private def e8_0 : PLift (([371,384,388,389,390,401,402,403,404,406,414,415,416,419,420,424,430,431,432,433,434,441,443,444,445] : List ℕ).all (fun x => decide (8 ≤ fastF 12 x ∧ (8 = fastF 12 x ∨ 888+8-fastF 12 x ∈ s9))) = true) := ⟨by decide +kernel⟩

private def e8_1 : PLift (([446,447,448,449,450,457,458,459,462,463,472,475,485,502] : List ℕ).all (fun x => decide (8 ≤ fastF 12 x ∧ (8 = fastF 12 x ∨ 888+8-fastF 12 x ∈ s9))) = true) := ⟨by decide +kernel⟩

private def e8 : PLift (s8.all (fun x => decide (8 ≤ fastF 12 x ∧ (8 = fastF 12 x ∨ 888+8-fastF 12 x ∈ s9))) = true) := ⟨by
  exact (all_append_true e8_0.down e8_1.down)⟩

private def e9_0 : PLift (([373,385,390,398,402,403,404,405,415,417,418,420,421,425,430,431,432,433,434,446,447,448,449,450,451] : List ℕ).all (fun x => decide (9 ≤ fastF 12 x ∧ (9 = fastF 12 x ∨ 888+9-fastF 12 x ∈ s10))) = true) := ⟨by decide +kernel⟩

private def e9_1 : PLift (([458,459,460,463,474,476,477,489,503,532] : List ℕ).all (fun x => decide (9 ≤ fastF 12 x ∧ (9 = fastF 12 x ∨ 888+9-fastF 12 x ∈ s10))) = true) := ⟨by decide +kernel⟩

private def e9 : PLift (s9.all (fun x => decide (9 ≤ fastF 12 x ∧ (9 = fastF 12 x ∨ 888+9-fastF 12 x ∈ s10))) = true) := ⟨by
  exact (all_append_true e9_0.down e9_1.down)⟩

private def e10_0 : PLift (([386,390,393,399,403,404,405,406,413,416,417,418,419,420,422,431,432,433,434,435,436,437,438,446,449] : List ℕ).all (fun x => decide (10 ≤ fastF 12 x ∧ (10 = fastF 12 x ∨ 888+10-fastF 12 x ∈ s11))) = true) := ⟨by decide +kernel⟩

private def e10_1 : PLift (([450,459,460,461,462,463,489] : List ℕ).all (fun x => decide (10 ≤ fastF 12 x ∧ (10 = fastF 12 x ∨ 888+10-fastF 12 x ∈ s11))) = true) := ⟨by decide +kernel⟩

private def e10 : PLift (s10.all (fun x => decide (10 ≤ fastF 12 x ∧ (10 = fastF 12 x ∨ 888+10-fastF 12 x ∈ s11))) = true) := ⟨by
  exact (all_append_true e10_0.down e10_1.down)⟩

private def e11_0 : PLift (([374,387,391,392,394,400,404,405,407,417,418,419,423,432,436,447,448,449,450,451,460,463,474,477,478] : List ℕ).all (fun x => decide (11 ≤ fastF 12 x ∧ (11 = fastF 12 x ∨ 888+11-fastF 12 x ∈ s12))) = true) := ⟨by decide +kernel⟩

private def e11_1 : PLift (([492,493,507,521,534] : List ℕ).all (fun x => decide (11 ≤ fastF 12 x ∧ (11 = fastF 12 x ∨ 888+11-fastF 12 x ∈ s12))) = true) := ⟨by decide +kernel⟩

private def e11 : PLift (s11.all (fun x => decide (11 ≤ fastF 12 x ∧ (11 = fastF 12 x ∨ 888+11-fastF 12 x ∈ s12))) = true) := ⟨by
  exact (all_append_true e11_0.down e11_1.down)⟩

private def e12_0 : PLift (([366,380,388,392,401,411,419,420,422,423,424,425,434,435,436,437,441,446,448,449,452,462,463,464,476] : List ℕ).all (fun x => decide (12 ≤ fastF 12 x ∧ (12 = fastF 12 x ∨ 888+12-fastF 12 x ∈ s13))) = true) := ⟨by decide +kernel⟩

private def e12_1 : PLift (([508,521] : List ℕ).all (fun x => decide (12 ≤ fastF 12 x ∧ (12 = fastF 12 x ∨ 888+12-fastF 12 x ∈ s13))) = true) := ⟨by decide +kernel⟩

private def e12 : PLift (s12.all (fun x => decide (12 ≤ fastF 12 x ∧ (12 = fastF 12 x ∨ 888+12-fastF 12 x ∈ s13))) = true) := ⟨by
  exact (all_append_true e12_0.down e12_1.down)⟩

private def e13_0 : PLift (([367,394,410,420,421,422,425,434,435,436,437,438,439,447,450,451,452,477,481,492,493,494,509,520,523] : List ℕ).all (fun x => decide (13 ≤ fastF 12 x ∧ (13 = fastF 12 x ∨ 888+13-fastF 12 x ∈ s14))) = true) := ⟨by decide +kernel⟩

private def e13 : PLift (s13.all (fun x => decide (13 ≤ fastF 12 x ∧ (13 = fastF 12 x ∨ 888+13-fastF 12 x ∈ s14))) = true) := e13_0

private def e14_0 : PLift (([369,382,384,398,412,413,421,423,424,426,435,437,439,452,454,465,467,478,481,494,495,496,510,524] : List ℕ).all (fun x => decide (14 ≤ fastF 12 x ∧ (14 = fastF 12 x ∨ 888+14-fastF 12 x ∈ s15))) = true) := ⟨by decide +kernel⟩

private def e14 : PLift (s14.all (fun x => decide (14 ≤ fastF 12 x ∧ (14 = fastF 12 x ∨ 888+14-fastF 12 x ∈ s15))) = true) := e14_0

private def e15_0 : PLift (([383,397,399,401,405,409,418,424,426,427,437,438,464,468,481,482,483,496,499,508,509,512,525] : List ℕ).all (fun x => decide (15 ≤ fastF 12 x ∧ (15 = fastF 12 x ∨ 888+15-fastF 12 x ∈ s16))) = true) := ⟨by decide +kernel⟩

private def e15 : PLift (s15.all (fun x => decide (15 ≤ fastF 12 x ∧ (15 = fastF 12 x ∨ 888+15-fastF 12 x ∈ s16))) = true) := e15_0

private def e16_0 : PLift (([387,406,412,413,414,415,423,428,436,437,439,452,455,468,472,485,493,497,498,500,511] : List ℕ).all (fun x => decide (16 ≤ fastF 12 x ∧ (16 = fastF 12 x ∨ 888+16-fastF 12 x ∈ s17))) = true) := ⟨by decide +kernel⟩

private def e16 : PLift (s16.all (fun x => decide (16 ≤ fastF 12 x ∧ (16 = fastF 12 x ∨ 888+16-fastF 12 x ∈ s17))) = true) := e16_0

private def e17_0 : PLift (([381,394,416,426,431,439,441,457,458,467,468,472,481,483,484,486,487,498,513,540] : List ℕ).all (fun x => decide (17 ≤ fastF 12 x ∧ (17 = fastF 12 x ∨ 888+17-fastF 12 x ∈ s18))) = true) := ⟨by decide +kernel⟩

private def e17 : PLift (s17.all (fun x => decide (17 ≤ fastF 12 x ∧ (17 = fastF 12 x ∨ 888+17-fastF 12 x ∈ s18))) = true) := e17_0

private def e18_0 : PLift (([399,401,402,408,411,413,415,416,429,430,431,458,469,473,485,486,487,526] : List ℕ).all (fun x => decide (18 ≤ fastF 12 x ∧ (18 = fastF 12 x ∨ 888+18-fastF 12 x ∈ s19))) = true) := ⟨by decide +kernel⟩

private def e18 : PLift (s18.all (fun x => decide (18 ≤ fastF 12 x ∧ (18 = fastF 12 x ∨ 888+18-fastF 12 x ∈ s19))) = true) := e18_0

private def e19_0 : PLift (([374,383,412,414,417,427,428,432,440,441,443,470,471,473,483,485,486,513] : List ℕ).all (fun x => decide (19 ≤ fastF 12 x ∧ (19 = fastF 12 x ∨ 888+19-fastF 12 x ∈ s20))) = true) := ⟨by decide +kernel⟩

private def e19 : PLift (s19.all (fun x => decide (19 ≤ fastF 12 x ∧ (19 = fastF 12 x ∨ 888+19-fastF 12 x ∈ s20))) = true) := e19_0

private def e20_0 : PLift (([384,396,403,417,433,444,454,457,458,459,470,471,472,475,488,497,501] : List ℕ).all (fun x => decide (20 ≤ fastF 12 x ∧ (20 = fastF 12 x ∨ 888+20-fastF 12 x ∈ s21))) = true) := ⟨by decide +kernel⟩

private def e20 : PLift (s20.all (fun x => decide (20 ≤ fastF 12 x ∧ (20 = fastF 12 x ∨ 888+20-fastF 12 x ∈ s21))) = true) := e20_0

private def e21_0 : PLift (([403,415,416,417,427,432,446,457,459,461,462,473,476,491,515] : List ℕ).all (fun x => decide (21 ≤ fastF 12 x ∧ (21 = fastF 12 x ∨ 888+21-fastF 12 x ∈ s22))) = true) := ⟨by decide +kernel⟩

private def e21 : PLift (s21.all (fun x => decide (21 ≤ fastF 12 x ∧ (21 = fastF 12 x ∨ 888+21-fastF 12 x ∈ s22))) = true) := e21_0

private def e22_0 : PLift (([372,385,390,398,403,418,428,433,446,448,461,473,474,489] : List ℕ).all (fun x => decide (22 ≤ fastF 12 x ∧ (22 = fastF 12 x ∨ 888+22-fastF 12 x ∈ s23))) = true) := ⟨by decide +kernel⟩

private def e22 : PLift (s22.all (fun x => decide (22 ≤ fastF 12 x ∧ (22 = fastF 12 x ∨ 888+22-fastF 12 x ∈ s23))) = true) := e22_0

private def e23_0 : PLift (([386,406,417,426,429,447,448,459,462,472,488,502] : List ℕ).all (fun x => decide (23 ≤ fastF 12 x ∧ (23 = fastF 12 x ∨ 888+23-fastF 12 x ∈ s24))) = true) := ⟨by decide +kernel⟩

private def e23 : PLift (s23.all (fun x => decide (23 ≤ fastF 12 x ∧ (23 = fastF 12 x ∨ 888+23-fastF 12 x ∈ s24))) = true) := e23_0

private def e24_0 : PLift (([405,406,414,420,432,447,448,464,466,476,487,547] : List ℕ).all (fun x => decide (24 ≤ fastF 12 x ∧ (24 = fastF 12 x ∨ 888+24-fastF 12 x ∈ s25))) = true) := ⟨by decide +kernel⟩

private def e24 : PLift (s24.all (fun x => decide (24 ≤ fastF 12 x ∧ (24 = fastF 12 x ∨ 888+24-fastF 12 x ∈ s25))) = true) := e24_0

private def e25_0 : PLift (([380,401,422,423,432,446,448,449,451,475,508,548] : List ℕ).all (fun x => decide (25 ≤ fastF 12 x ∧ (25 = fastF 12 x ∨ 888+25-fastF 12 x ∈ s26))) = true) := ⟨by decide +kernel⟩

private def e25 : PLift (s25.all (fun x => decide (25 ≤ fastF 12 x ∧ (25 = fastF 12 x ∨ 888+25-fastF 12 x ∈ s26))) = true) := e25_0

private def e26_0 : PLift (([364,402,423,434,447,448,450,451,464,465,467,533] : List ℕ).all (fun x => decide (26 ≤ fastF 12 x ∧ (26 = fastF 12 x ∨ 888+26-fastF 12 x ∈ s27))) = true) := ⟨by decide +kernel⟩

private def e26 : PLift (s26.all (fun x => decide (26 ≤ fastF 12 x ∧ (26 = fastF 12 x ∨ 888+26-fastF 12 x ∈ s27))) = true) := e26_0

private def e27_0 : PLift (([424,439,449,450,451,452,467,490,495,524] : List ℕ).all (fun x => decide (27 ≤ fastF 12 x ∧ (27 = fastF 12 x ∨ 888+27-fastF 12 x ∈ s28))) = true) := ⟨by decide +kernel⟩

private def e27 : PLift (s27.all (fun x => decide (27 ≤ fastF 12 x ∧ (27 = fastF 12 x ∨ 888+27-fastF 12 x ∈ s28))) = true) := e27_0

private def e28_0 : PLift (([395,396,414,436,437,451,453,468,495,496] : List ℕ).all (fun x => decide (28 ≤ fastF 12 x ∧ (28 = fastF 12 x ∨ 888+28-fastF 12 x ∈ s29))) = true) := ⟨by decide +kernel⟩

private def e28 : PLift (s28.all (fun x => decide (28 ≤ fastF 12 x ∧ (28 = fastF 12 x ∨ 888+28-fastF 12 x ∈ s29))) = true) := e28_0

private def e29_0 : PLift (([397,439,454,464,465,479,498,510,513,525] : List ℕ).all (fun x => decide (29 ≤ fastF 12 x ∧ (29 = fastF 12 x ∨ 888+29-fastF 12 x ∈ s30))) = true) := ⟨by decide +kernel⟩

private def e29 : PLift (s29.all (fun x => decide (29 ≤ fastF 12 x ∧ (29 = fastF 12 x ∨ 888+29-fastF 12 x ∈ s30))) = true) := e29_0

private def e30_0 : PLift (([401,412,413,424,425,427,450,485,497,527] : List ℕ).all (fun x => decide (30 ≤ fastF 12 x ∧ (30 = fastF 12 x ∨ 888+30-fastF 12 x ∈ s31))) = true) := ⟨by decide +kernel⟩

private def e30 : PLift (s30.all (fun x => decide (30 ≤ fastF 12 x ∧ (30 = fastF 12 x ∨ 888+30-fastF 12 x ∈ s31))) = true) := e30_0

private def e31_0 : PLift (([387,395,438,452,454,470,471,497,501,512] : List ℕ).all (fun x => decide (31 ≤ fastF 12 x ∧ (31 = fastF 12 x ∨ 888+31-fastF 12 x ∈ s32))) = true) := ⟨by decide +kernel⟩

private def e31 : PLift (s31.all (fun x => decide (31 ≤ fastF 12 x ∧ (31 = fastF 12 x ∨ 888+31-fastF 12 x ∈ s32))) = true) := e31_0

private def e32_0 : PLift (([426,431,441,457,467,470,487,496,502,514] : List ℕ).all (fun x => decide (32 ≤ fastF 12 x ∧ (32 = fastF 12 x ∨ 888+32-fastF 12 x ∈ s33))) = true) := ⟨by decide +kernel⟩

private def e32 : PLift (s32.all (fun x => decide (32 ≤ fastF 12 x ∧ (32 = fastF 12 x ∨ 888+32-fastF 12 x ∈ s33))) = true) := e32_0

private def e33_0 : PLift (([417,423,426,431,444,471,475,501,517] : List ℕ).all (fun x => decide (33 ≤ fastF 12 x ∧ (33 = fastF 12 x ∨ 888+33-fastF 12 x ∈ s34))) = true) := ⟨by decide +kernel⟩

private def e33 : PLift (s33.all (fun x => decide (33 ≤ fastF 12 x ∧ (33 = fastF 12 x ∨ 888+33-fastF 12 x ∈ s34))) = true) := e33_0

private def e34_0 : PLift (([424,427,434,456,459,472,475,486,489] : List ℕ).all (fun x => decide (34 ≤ fastF 12 x ∧ (34 = fastF 12 x ∨ 888+34-fastF 12 x ∈ s35))) = true) := ⟨by decide +kernel⟩

private def e34 : PLift (s34.all (fun x => decide (34 ≤ fastF 12 x ∧ (34 = fastF 12 x ∨ 888+34-fastF 12 x ∈ s35))) = true) := e34_0

private def e35_0 : PLift (([418,431,448,458,460,461,474,475,476] : List ℕ).all (fun x => decide (35 ≤ fastF 12 x ∧ (35 = fastF 12 x ∨ 888+35-fastF 12 x ∈ s36))) = true) := ⟨by decide +kernel⟩

private def e35 : PLift (s35.all (fun x => decide (35 ≤ fastF 12 x ∧ (35 = fastF 12 x ∨ 888+35-fastF 12 x ∈ s36))) = true) := e35_0

private def e36_0 : PLift (([399,416,429,431,460,461,462,472,477] : List ℕ).all (fun x => decide (36 ≤ fastF 12 x ∧ (36 = fastF 12 x ∨ 888+36-fastF 12 x ∈ s37))) = true) := ⟨by decide +kernel⟩

private def e36 : PLift (s36.all (fun x => decide (36 ≤ fastF 12 x ∧ (36 = fastF 12 x ∨ 888+36-fastF 12 x ∈ s37))) = true) := e36_0

private def e37_0 : PLift (([400,417,418,430,445,447,477,489,504] : List ℕ).all (fun x => decide (37 ≤ fastF 12 x ∧ (37 = fastF 12 x ∨ 888+37-fastF 12 x ∈ s38))) = true) := ⟨by decide +kernel⟩

private def e37 : PLift (s37.all (fun x => decide (37 ≤ fastF 12 x ∧ (37 = fastF 12 x ∨ 888+37-fastF 12 x ∈ s38))) = true) := e37_0

private def e38_0 : PLift (([421,447,448,449,461,474,475,490,492] : List ℕ).all (fun x => decide (38 ≤ fastF 12 x ∧ (38 = fastF 12 x ∨ 888+38-fastF 12 x ∈ s39))) = true) := ⟨by decide +kernel⟩

private def e38 : PLift (s38.all (fun x => decide (38 ≤ fastF 12 x ∧ (38 = fastF 12 x ∨ 888+38-fastF 12 x ∈ s39))) = true) := e38_0

private def e39_0 : PLift (([402,406,407,447,462,463,464,480,492] : List ℕ).all (fun x => decide (39 ≤ fastF 12 x ∧ (39 = fastF 12 x ∨ 888+39-fastF 12 x ∈ s40))) = true) := ⟨by decide +kernel⟩

private def e39 : PLift (s39.all (fun x => decide (39 ≤ fastF 12 x ∧ (39 = fastF 12 x ∨ 888+39-fastF 12 x ∈ s40))) = true) := e39_0

private def e40_0 : PLift (([408,421,437,452,462,463,467,549,563] : List ℕ).all (fun x => decide (40 ≤ fastF 12 x ∧ (40 = fastF 12 x ∨ 888+40-fastF 12 x ∈ s41))) = true) := ⟨by decide +kernel⟩

private def e40 : PLift (s40.all (fun x => decide (40 ≤ fastF 12 x ∧ (40 = fastF 12 x ∨ 888+40-fastF 12 x ∈ s41))) = true) := e40_0

private def e41_0 : PLift (([422,428,450,453,470,494,509,522,535] : List ℕ).all (fun x => decide (41 ≤ fastF 12 x ∧ (41 = fastF 12 x ∨ 888+41-fastF 12 x ∈ s42))) = true) := ⟨by decide +kernel⟩

private def e41 : PLift (s41.all (fun x => decide (41 ≤ fastF 12 x ∧ (41 = fastF 12 x ∨ 888+41-fastF 12 x ∈ s42))) = true) := e41_0

private def e42_0 : PLift (([379,426,440,452,456,466,480,482] : List ℕ).all (fun x => decide (42 ≤ fastF 12 x ∧ (42 = fastF 12 x ∨ 888+42-fastF 12 x ∈ s43))) = true) := ⟨by decide +kernel⟩

private def e42 : PLift (s42.all (fun x => decide (42 ≤ fastF 12 x ∧ (42 = fastF 12 x ∨ 888+42-fastF 12 x ∈ s43))) = true) := e42_0

private def e43_0 : PLift (([433,439,452,469,470,494,526,565] : List ℕ).all (fun x => decide (43 ≤ fastF 12 x ∧ (43 = fastF 12 x ∨ 888+43-fastF 12 x ∈ s44))) = true) := ⟨by decide +kernel⟩

private def e43 : PLift (s43.all (fun x => decide (43 ≤ fastF 12 x ∧ (43 = fastF 12 x ∨ 888+43-fastF 12 x ∈ s44))) = true) := e43_0

private def e44_0 : PLift (([399,428,438,453,459,482,498,511] : List ℕ).all (fun x => decide (44 ≤ fastF 12 x ∧ (44 = fastF 12 x ∨ 888+44-fastF 12 x ∈ s45))) = true) := ⟨by decide +kernel⟩

private def e44 : PLift (s44.all (fun x => decide (44 ≤ fastF 12 x ∧ (44 = fastF 12 x ∨ 888+44-fastF 12 x ∈ s45))) = true) := e44_0

private def e45_0 : PLift (([441,455,459,469,497,500,527] : List ℕ).all (fun x => decide (45 ≤ fastF 12 x ∧ (45 = fastF 12 x ∨ 888+45-fastF 12 x ∈ s46))) = true) := ⟨by decide +kernel⟩

private def e45 : PLift (s45.all (fun x => decide (45 ≤ fastF 12 x ∧ (45 = fastF 12 x ∨ 888+45-fastF 12 x ∈ s46))) = true) := e45_0

private def e46_0 : PLift (([402,423,442,487,500,514,516] : List ℕ).all (fun x => decide (46 ≤ fastF 12 x ∧ (46 = fastF 12 x ∨ 888+46-fastF 12 x ∈ s47))) = true) := ⟨by decide +kernel⟩

private def e46 : PLift (s46.all (fun x => decide (46 ≤ fastF 12 x ∧ (46 = fastF 12 x ∨ 888+46-fastF 12 x ∈ s47))) = true) := e46_0

private def e47_0 : PLift (([398,431,445,469,488,500] : List ℕ).all (fun x => decide (47 ≤ fastF 12 x ∧ (47 = fastF 12 x ∨ 888+47-fastF 12 x ∈ s48))) = true) := ⟨by decide +kernel⟩

private def e47 : PLift (s47.all (fun x => decide (47 ≤ fastF 12 x ∧ (47 = fastF 12 x ∨ 888+47-fastF 12 x ∈ s48))) = true) := e47_0

private def e48_0 : PLift (([430,441,451,489,502] : List ℕ).all (fun x => decide (48 ≤ fastF 12 x ∧ (48 = fastF 12 x ∨ 888+48-fastF 12 x ∈ s49))) = true) := ⟨by decide +kernel⟩

private def e48 : PLift (s48.all (fun x => decide (48 ≤ fastF 12 x ∧ (48 = fastF 12 x ∨ 888+48-fastF 12 x ∈ s49))) = true) := e48_0

private def e49_0 : PLift (([432,458,474,491,517] : List ℕ).all (fun x => decide (49 ≤ fastF 12 x ∧ (49 = fastF 12 x ∨ 888+49-fastF 12 x ∈ s50))) = true) := ⟨by decide +kernel⟩

private def e49 : PLift (s49.all (fun x => decide (49 ≤ fastF 12 x ∧ (49 = fastF 12 x ∨ 888+49-fastF 12 x ∈ s50))) = true) := e49_0

private def e50_0 : PLift (([400,426,445,450,475] : List ℕ).all (fun x => decide (50 ≤ fastF 12 x ∧ (50 = fastF 12 x ∨ 888+50-fastF 12 x ∈ s51))) = true) := ⟨by decide +kernel⟩

private def e50 : PLift (s50.all (fun x => decide (50 ≤ fastF 12 x ∧ (50 = fastF 12 x ∨ 888+50-fastF 12 x ∈ s51))) = true) := e50_0

private def e51_0 : PLift (([441,488,491,492,505] : List ℕ).all (fun x => decide (51 ≤ fastF 12 x ∧ (51 = fastF 12 x ∨ 888+51-fastF 12 x ∈ s52))) = true) := ⟨by decide +kernel⟩

private def e51 : PLift (s51.all (fun x => decide (51 ≤ fastF 12 x ∧ (51 = fastF 12 x ∨ 888+51-fastF 12 x ∈ s52))) = true) := e51_0

private def e52_0 : PLift (([402,420,434,464,520] : List ℕ).all (fun x => decide (52 ≤ fastF 12 x ∧ (52 = fastF 12 x ∨ 888+52-fastF 12 x ∈ s53))) = true) := ⟨by decide +kernel⟩

private def e52 : PLift (s52.all (fun x => decide (52 ≤ fastF 12 x ∧ (52 = fastF 12 x ∨ 888+52-fastF 12 x ∈ s53))) = true) := e52_0

private def e53_0 : PLift (([423,450,474,475,478] : List ℕ).all (fun x => decide (53 ≤ fastF 12 x ∧ (53 = fastF 12 x ∨ 888+53-fastF 12 x ∈ s54))) = true) := ⟨by decide +kernel⟩

private def e53 : PLift (s53.all (fun x => decide (53 ≤ fastF 12 x ∧ (53 = fastF 12 x ∨ 888+53-fastF 12 x ∈ s54))) = true) := e53_0

private def e54_0 : PLift (([465,476,479,494,495] : List ℕ).all (fun x => decide (54 ≤ fastF 12 x ∧ (54 = fastF 12 x ∨ 888+54-fastF 12 x ∈ s55))) = true) := ⟨by decide +kernel⟩

private def e54 : PLift (s54.all (fun x => decide (54 ≤ fastF 12 x ∧ (54 = fastF 12 x ∨ 888+54-fastF 12 x ∈ s55))) = true) := e54_0

private def e55_0 : PLift (([423,439,450,481,552] : List ℕ).all (fun x => decide (55 ≤ fastF 12 x ∧ (55 = fastF 12 x ∨ 888+55-fastF 12 x ∈ s56))) = true) := ⟨by decide +kernel⟩

private def e55 : PLift (s55.all (fun x => decide (55 ≤ fastF 12 x ∧ (55 = fastF 12 x ∨ 888+55-fastF 12 x ∈ s56))) = true) := e55_0

private def e56_0 : PLift (([413,468,478,496,523] : List ℕ).all (fun x => decide (56 ≤ fastF 12 x ∧ (56 = fastF 12 x ∨ 888+56-fastF 12 x ∈ s57))) = true) := ⟨by decide +kernel⟩

private def e56 : PLift (s56.all (fun x => decide (56 ≤ fastF 12 x ∧ (56 = fastF 12 x ∨ 888+56-fastF 12 x ∈ s57))) = true) := e56_0

private def e57_0 : PLift (([412,468,523,526,541] : List ℕ).all (fun x => decide (57 ≤ fastF 12 x ∧ (57 = fastF 12 x ∨ 888+57-fastF 12 x ∈ s58))) = true) := ⟨by decide +kernel⟩

private def e57 : PLift (s57.all (fun x => decide (57 ≤ fastF 12 x ∧ (57 = fastF 12 x ∨ 888+57-fastF 12 x ∈ s58))) = true) := e57_0

private def e58_0 : PLift (([413,443,527,539] : List ℕ).all (fun x => decide (58 ≤ fastF 12 x ∧ (58 = fastF 12 x ∨ 888+58-fastF 12 x ∈ s59))) = true) := ⟨by decide +kernel⟩

private def e58 : PLift (s58.all (fun x => decide (58 ≤ fastF 12 x ∧ (58 = fastF 12 x ∨ 888+58-fastF 12 x ∈ s59))) = true) := e58_0

private def e59_0 : PLift (([415,459,496,525] : List ℕ).all (fun x => decide (59 ≤ fastF 12 x ∧ (59 = fastF 12 x ∨ 888+59-fastF 12 x ∈ s60))) = true) := ⟨by decide +kernel⟩

private def e59 : PLift (s59.all (fun x => decide (59 ≤ fastF 12 x ∧ (59 = fastF 12 x ∨ 888+59-fastF 12 x ∈ s60))) = true) := e59_0

private def e60_0 : PLift (([431,456,511,544] : List ℕ).all (fun x => decide (60 ≤ fastF 12 x ∧ (60 = fastF 12 x ∨ 888+60-fastF 12 x ∈ s61))) = true) := ⟨by decide +kernel⟩

private def e60 : PLift (s60.all (fun x => decide (60 ≤ fastF 12 x ∧ (60 = fastF 12 x ∨ 888+60-fastF 12 x ∈ s61))) = true) := e60_0

private def e61_0 : PLift (([447,454,475,487] : List ℕ).all (fun x => decide (61 ≤ fastF 12 x ∧ (61 = fastF 12 x ∨ 888+61-fastF 12 x ∈ s62))) = true) := ⟨by decide +kernel⟩

private def e61 : PLift (s61.all (fun x => decide (61 ≤ fastF 12 x ∧ (61 = fastF 12 x ∨ 888+61-fastF 12 x ∈ s62))) = true) := e61_0

private def e62_0 : PLift (([456,460,485,503] : List ℕ).all (fun x => decide (62 ≤ fastF 12 x ∧ (62 = fastF 12 x ∨ 888+62-fastF 12 x ∈ s63))) = true) := ⟨by decide +kernel⟩

private def e62 : PLift (s62.all (fun x => decide (62 ≤ fastF 12 x ∧ (62 = fastF 12 x ∨ 888+62-fastF 12 x ∈ s63))) = true) := e62_0

private def e63_0 : PLift (([427,443,489,490] : List ℕ).all (fun x => decide (63 ≤ fastF 12 x ∧ (63 = fastF 12 x ∨ 888+63-fastF 12 x ∈ s64))) = true) := ⟨by decide +kernel⟩

private def e63 : PLift (s63.all (fun x => decide (63 ≤ fastF 12 x ∧ (63 = fastF 12 x ∨ 888+63-fastF 12 x ∈ s64))) = true) := e63_0

private def e64_0 : PLift (([431,447,501,503] : List ℕ).all (fun x => decide (64 ≤ fastF 12 x ∧ (64 = fastF 12 x ∨ 888+64-fastF 12 x ∈ s65))) = true) := ⟨by decide +kernel⟩

private def e64 : PLift (s64.all (fun x => decide (64 ≤ fastF 12 x ∧ (64 = fastF 12 x ∨ 888+64-fastF 12 x ∈ s65))) = true) := e64_0

private def e65_0 : PLift (([458,488,490,492] : List ℕ).all (fun x => decide (65 ≤ fastF 12 x ∧ (65 = fastF 12 x ∨ 888+65-fastF 12 x ∈ s66))) = true) := ⟨by decide +kernel⟩

private def e65 : PLift (s65.all (fun x => decide (65 ≤ fastF 12 x ∧ (65 = fastF 12 x ∨ 888+65-fastF 12 x ∈ s66))) = true) := e65_0

private def e66_0 : PLift (([433,434,448,461] : List ℕ).all (fun x => decide (66 ≤ fastF 12 x ∧ (66 = fastF 12 x ∨ 888+66-fastF 12 x ∈ s67))) = true) := ⟨by decide +kernel⟩

private def e66 : PLift (s66.all (fun x => decide (66 ≤ fastF 12 x ∧ (66 = fastF 12 x ∨ 888+66-fastF 12 x ∈ s67))) = true) := e66_0

private def e67_0 : PLift (([430,461,491,492] : List ℕ).all (fun x => decide (67 ≤ fastF 12 x ∧ (67 = fastF 12 x ∨ 888+67-fastF 12 x ∈ s68))) = true) := ⟨by decide +kernel⟩

private def e67 : PLift (s67.all (fun x => decide (67 ≤ fastF 12 x ∧ (67 = fastF 12 x ∨ 888+67-fastF 12 x ∈ s68))) = true) := e67_0

private def e68_0 : PLift (([418,431,436,477] : List ℕ).all (fun x => decide (68 ≤ fastF 12 x ∧ (68 = fastF 12 x ∨ 888+68-fastF 12 x ∈ s69))) = true) := ⟨by decide +kernel⟩

private def e68 : PLift (s68.all (fun x => decide (68 ≤ fastF 12 x ∧ (68 = fastF 12 x ∨ 888+68-fastF 12 x ∈ s69))) = true) := e68_0

private def e69_0 : PLift (([462,479,505,565] : List ℕ).all (fun x => decide (69 ≤ fastF 12 x ∧ (69 = fastF 12 x ∨ 888+69-fastF 12 x ∈ s70))) = true) := ⟨by decide +kernel⟩

private def e69 : PLift (s69.all (fun x => decide (69 ≤ fastF 12 x ∧ (69 = fastF 12 x ∨ 888+69-fastF 12 x ∈ s70))) = true) := e69_0

private def e70_0 : PLift (([451,465,482,485] : List ℕ).all (fun x => decide (70 ≤ fastF 12 x ∧ (70 = fastF 12 x ∨ 888+70-fastF 12 x ∈ s71))) = true) := ⟨by decide +kernel⟩

private def e70 : PLift (s70.all (fun x => decide (70 ≤ fastF 12 x ∧ (70 = fastF 12 x ∨ 888+70-fastF 12 x ∈ s71))) = true) := e70_0

private def e71_0 : PLift (([435,467,496,568] : List ℕ).all (fun x => decide (71 ≤ fastF 12 x ∧ (71 = fastF 12 x ∨ 888+71-fastF 12 x ∈ s72))) = true) := ⟨by decide +kernel⟩

private def e71 : PLift (s71.all (fun x => decide (71 ≤ fastF 12 x ∧ (71 = fastF 12 x ∨ 888+71-fastF 12 x ∈ s72))) = true) := e71_0

private def e72_0 : PLift (([473,540,556,582] : List ℕ).all (fun x => decide (72 ≤ fastF 12 x ∧ (72 = fastF 12 x ∨ 888+72-fastF 12 x ∈ s73))) = true) := ⟨by decide +kernel⟩

private def e72 : PLift (s72.all (fun x => decide (72 ≤ fastF 12 x ∧ (72 = fastF 12 x ∨ 888+72-fastF 12 x ∈ s73))) = true) := e72_0

private def e73_0 : PLift (([446,447,457,497] : List ℕ).all (fun x => decide (73 ≤ fastF 12 x ∧ (73 = fastF 12 x ∨ 888+73-fastF 12 x ∈ s74))) = true) := ⟨by decide +kernel⟩

private def e73 : PLift (s73.all (fun x => decide (73 ≤ fastF 12 x ∧ (73 = fastF 12 x ∨ 888+73-fastF 12 x ∈ s74))) = true) := e73_0

private def e74_0 : PLift (([485,497,513,544] : List ℕ).all (fun x => decide (74 ≤ fastF 12 x ∧ (74 = fastF 12 x ∨ 888+74-fastF 12 x ∈ s75))) = true) := ⟨by decide +kernel⟩

private def e74 : PLift (s74.all (fun x => decide (74 ≤ fastF 12 x ∧ (74 = fastF 12 x ∨ 888+74-fastF 12 x ∈ s75))) = true) := e74_0

private def e75_0 : PLift (([439,458,461,545] : List ℕ).all (fun x => decide (75 ≤ fastF 12 x ∧ (75 = fastF 12 x ∨ 888+75-fastF 12 x ∈ s76))) = true) := ⟨by decide +kernel⟩

private def e75 : PLift (s75.all (fun x => decide (75 ≤ fastF 12 x ∧ (75 = fastF 12 x ∨ 888+75-fastF 12 x ∈ s76))) = true) := e75_0

private def e76_0 : PLift (([439,446,471,543] : List ℕ).all (fun x => decide (76 ≤ fastF 12 x ∧ (76 = fastF 12 x ∨ 888+76-fastF 12 x ∈ s77))) = true) := ⟨by decide +kernel⟩

private def e76 : PLift (s76.all (fun x => decide (76 ≤ fastF 12 x ∧ (76 = fastF 12 x ∨ 888+76-fastF 12 x ∈ s77))) = true) := e76_0

private def e77_0 : PLift (([478,516,532,544] : List ℕ).all (fun x => decide (77 ≤ fastF 12 x ∧ (77 = fastF 12 x ∨ 888+77-fastF 12 x ∈ s78))) = true) := ⟨by decide +kernel⟩

private def e77 : PLift (s77.all (fun x => decide (77 ≤ fastF 12 x ∧ (77 = fastF 12 x ∨ 888+77-fastF 12 x ∈ s78))) = true) := e77_0

private def e78_0 : PLift (([429,464,489,506] : List ℕ).all (fun x => decide (78 ≤ fastF 12 x ∧ (78 = fastF 12 x ∨ 888+78-fastF 12 x ∈ s79))) = true) := ⟨by decide +kernel⟩

private def e78 : PLift (s78.all (fun x => decide (78 ≤ fastF 12 x ∧ (78 = fastF 12 x ∨ 888+78-fastF 12 x ∈ s79))) = true) := e78_0

private def e79_0 : PLift (([462,476,487,507] : List ℕ).all (fun x => decide (79 ≤ fastF 12 x ∧ (79 = fastF 12 x ∨ 888+79-fastF 12 x ∈ s80))) = true) := ⟨by decide +kernel⟩

private def e79 : PLift (s79.all (fun x => decide (79 ≤ fastF 12 x ∧ (79 = fastF 12 x ∨ 888+79-fastF 12 x ∈ s80))) = true) := e79_0

private def e80_0 : PLift (([461,478,493,506] : List ℕ).all (fun x => decide (80 ≤ fastF 12 x ∧ (80 = fastF 12 x ∨ 888+80-fastF 12 x ∈ s81))) = true) := ⟨by decide +kernel⟩

private def e80 : PLift (s80.all (fun x => decide (80 ≤ fastF 12 x ∧ (80 = fastF 12 x ∨ 888+80-fastF 12 x ∈ s81))) = true) := e80_0

private def e81_0 : PLift (([444,480,492,509] : List ℕ).all (fun x => decide (81 ≤ fastF 12 x ∧ (81 = fastF 12 x ∨ 888+81-fastF 12 x ∈ s82))) = true) := ⟨by decide +kernel⟩

private def e81 : PLift (s81.all (fun x => decide (81 ≤ fastF 12 x ∧ (81 = fastF 12 x ∨ 888+81-fastF 12 x ∈ s82))) = true) := e81_0

private def e82_0 : PLift (([450,480,509,520] : List ℕ).all (fun x => decide (82 ≤ fastF 12 x ∧ (82 = fastF 12 x ∨ 888+82-fastF 12 x ∈ s83))) = true) := ⟨by decide +kernel⟩

private def e82 : PLift (s82.all (fun x => decide (82 ≤ fastF 12 x ∧ (82 = fastF 12 x ∨ 888+82-fastF 12 x ∈ s83))) = true) := e82_0

private def e83_0 : PLift (([453,481,510,523] : List ℕ).all (fun x => decide (83 ≤ fastF 12 x ∧ (83 = fastF 12 x ∨ 888+83-fastF 12 x ∈ s84))) = true) := ⟨by decide +kernel⟩

private def e83 : PLift (s83.all (fun x => decide (83 ≤ fastF 12 x ∧ (83 = fastF 12 x ∨ 888+83-fastF 12 x ∈ s84))) = true) := e83_0

private def e84_0 : PLift (([439,466,494,496] : List ℕ).all (fun x => decide (84 ≤ fastF 12 x ∧ (84 = fastF 12 x ∨ 888+84-fastF 12 x ∈ s85))) = true) := ⟨by decide +kernel⟩

private def e84 : PLift (s84.all (fun x => decide (84 ≤ fastF 12 x ∧ (84 = fastF 12 x ∨ 888+84-fastF 12 x ∈ s85))) = true) := e84_0

private def e85_0 : PLift (([469,552,568,569] : List ℕ).all (fun x => decide (85 ≤ fastF 12 x ∧ (85 = fastF 12 x ∨ 888+85-fastF 12 x ∈ s86))) = true) := ⟨by decide +kernel⟩

private def e85 : PLift (s85.all (fun x => decide (85 ≤ fastF 12 x ∧ (85 = fastF 12 x ∨ 888+85-fastF 12 x ∈ s86))) = true) := e85_0

private def e86_0 : PLift (([443,471,487,540] : List ℕ).all (fun x => decide (86 ≤ fastF 12 x ∧ (86 = fastF 12 x ∨ 888+86-fastF 12 x ∈ s87))) = true) := ⟨by decide +kernel⟩

private def e86 : PLift (s86.all (fun x => decide (86 ≤ fastF 12 x ∧ (86 = fastF 12 x ∨ 888+86-fastF 12 x ∈ s87))) = true) := e86_0

private def e87_0 : PLift (([471,485,524,542] : List ℕ).all (fun x => decide (87 ≤ fastF 12 x ∧ (87 = fastF 12 x ∨ 888+87-fastF 12 x ∈ s88))) = true) := ⟨by decide +kernel⟩

private def e87 : PLift (s87.all (fun x => decide (87 ≤ fastF 12 x ∧ (87 = fastF 12 x ∨ 888+87-fastF 12 x ∈ s88))) = true) := e87_0

private def e88_0 : PLift (([452,457,474,543] : List ℕ).all (fun x => decide (88 ≤ fastF 12 x ∧ (88 = fastF 12 x ∨ 888+88-fastF 12 x ∈ s89))) = true) := ⟨by decide +kernel⟩

private def e88 : PLift (s88.all (fun x => decide (88 ≤ fastF 12 x ∧ (88 = fastF 12 x ∨ 888+88-fastF 12 x ∈ s89))) = true) := e88_0

private def e89_0 : PLift (([490,498,500,514] : List ℕ).all (fun x => decide (89 ≤ fastF 12 x ∧ (89 = fastF 12 x ∨ 888+89-fastF 12 x ∈ s90))) = true) := ⟨by decide +kernel⟩

private def e89 : PLift (s89.all (fun x => decide (89 ≤ fastF 12 x ∧ (89 = fastF 12 x ∨ 888+89-fastF 12 x ∈ s90))) = true) := e89_0

private def e90_0 : PLift (([457,474,531,545] : List ℕ).all (fun x => decide (90 ≤ fastF 12 x ∧ (90 = fastF 12 x ∨ 888+90-fastF 12 x ∈ s91))) = true) := ⟨by decide +kernel⟩

private def e90 : PLift (s90.all (fun x => decide (90 ≤ fastF 12 x ∧ (90 = fastF 12 x ∨ 888+90-fastF 12 x ∈ s91))) = true) := e90_0

private def e91_0 : PLift (([461,502,516,534] : List ℕ).all (fun x => decide (91 ≤ fastF 12 x ∧ (91 = fastF 12 x ∨ 888+91-fastF 12 x ∈ s92))) = true) := ⟨by decide +kernel⟩

private def e91 : PLift (s91.all (fun x => decide (91 ≤ fastF 12 x ∧ (91 = fastF 12 x ∨ 888+91-fastF 12 x ∈ s92))) = true) := e91_0

private def e92_0 : PLift (([443,455,521,534] : List ℕ).all (fun x => decide (92 ≤ fastF 12 x ∧ (92 = fastF 12 x ∨ 888+92-fastF 12 x ∈ s93))) = true) := ⟨by decide +kernel⟩

private def e92 : PLift (s92.all (fun x => decide (92 ≤ fastF 12 x ∧ (92 = fastF 12 x ∨ 888+92-fastF 12 x ∈ s93))) = true) := e92_0

private def e93_0 : PLift (([447,470,522,530] : List ℕ).all (fun x => decide (93 ≤ fastF 12 x ∧ (93 = fastF 12 x ∨ 888+93-fastF 12 x ∈ s94))) = true) := ⟨by decide +kernel⟩

private def e93 : PLift (s93.all (fun x => decide (93 ≤ fastF 12 x ∧ (93 = fastF 12 x ∨ 888+93-fastF 12 x ∈ s94))) = true) := e93_0

private def e94_0 : PLift (([431,517,532,536] : List ℕ).all (fun x => decide (94 ≤ fastF 12 x ∧ (94 = fastF 12 x ∨ 888+94-fastF 12 x ∈ s95))) = true) := ⟨by decide +kernel⟩

private def e94 : PLift (s94.all (fun x => decide (94 ≤ fastF 12 x ∧ (94 = fastF 12 x ∨ 888+94-fastF 12 x ∈ s95))) = true) := e94_0

private def e95_0 : PLift (([488,493,495,523] : List ℕ).all (fun x => decide (95 ≤ fastF 12 x ∧ (95 = fastF 12 x ∨ 888+95-fastF 12 x ∈ s96))) = true) := ⟨by decide +kernel⟩

private def e95 : PLift (s95.all (fun x => decide (95 ≤ fastF 12 x ∧ (95 = fastF 12 x ∨ 888+95-fastF 12 x ∈ s96))) = true) := e95_0

private def e96_0 : PLift (([451,464,478,495] : List ℕ).all (fun x => decide (96 ≤ fastF 12 x ∧ (96 = fastF 12 x ∨ 888+96-fastF 12 x ∈ s97))) = true) := ⟨by decide +kernel⟩

private def e96 : PLift (s96.all (fun x => decide (96 ≤ fastF 12 x ∧ (96 = fastF 12 x ∨ 888+96-fastF 12 x ∈ s97))) = true) := e96_0

private def e97_0 : PLift (([465,494,508,522] : List ℕ).all (fun x => decide (97 ≤ fastF 12 x ∧ (97 = fastF 12 x ∨ 888+97-fastF 12 x ∈ s98))) = true) := ⟨by decide +kernel⟩

private def e97 : PLift (s97.all (fun x => decide (97 ≤ fastF 12 x ∧ (97 = fastF 12 x ∨ 888+97-fastF 12 x ∈ s98))) = true) := e97_0

private def e98_0 : PLift (([435,482,495,595] : List ℕ).all (fun x => decide (98 ≤ fastF 12 x ∧ (98 = fastF 12 x ∨ 888+98-fastF 12 x ∈ s99))) = true) := ⟨by decide +kernel⟩

private def e98 : PLift (s98.all (fun x => decide (98 ≤ fastF 12 x ∧ (98 = fastF 12 x ∨ 888+98-fastF 12 x ∈ s99))) = true) := e98_0

private def e99_0 : PLift (([467,495,544,609] : List ℕ).all (fun x => decide (99 ≤ fastF 12 x ∧ (99 = fastF 12 x ∨ 888+99-fastF 12 x ∈ s100))) = true) := ⟨by decide +kernel⟩

private def e99 : PLift (s99.all (fun x => decide (99 ≤ fastF 12 x ∧ (99 = fastF 12 x ∨ 888+99-fastF 12 x ∈ s100))) = true) := e99_0

private def e100_0 : PLift (([443,468,486,568] : List ℕ).all (fun x => decide (100 ≤ fastF 12 x ∧ (100 = fastF 12 x ∨ 888+100-fastF 12 x ∈ s101))) = true) := ⟨by decide +kernel⟩

private def e100 : PLift (s100.all (fun x => decide (100 ≤ fastF 12 x ∧ (100 = fastF 12 x ∨ 888+100-fastF 12 x ∈ s101))) = true) := e100_0

private def e101_0 : PLift (([502,514,538,570] : List ℕ).all (fun x => decide (101 ≤ fastF 12 x ∧ (101 = fastF 12 x ∨ 888+101-fastF 12 x ∈ s102))) = true) := ⟨by decide +kernel⟩

private def e101 : PLift (s101.all (fun x => decide (101 ≤ fastF 12 x ∧ (101 = fastF 12 x ∨ 888+101-fastF 12 x ∈ s102))) = true) := e101_0

private def e102_0 : PLift (([486,488,517,544] : List ℕ).all (fun x => decide (102 ≤ fastF 12 x ∧ (102 = fastF 12 x ∨ 888+102-fastF 12 x ∈ s103))) = true) := ⟨by decide +kernel⟩

private def e102 : PLift (s102.all (fun x => decide (102 ≤ fastF 12 x ∧ (102 = fastF 12 x ∨ 888+102-fastF 12 x ∈ s103))) = true) := e102_0

private def e103_0 : PLift (([485,489,503,516] : List ℕ).all (fun x => decide (103 ≤ fastF 12 x ∧ (103 = fastF 12 x ∨ 888+103-fastF 12 x ∈ s104))) = true) := ⟨by decide +kernel⟩

private def e103 : PLift (s103.all (fun x => decide (103 ≤ fastF 12 x ∧ (103 = fastF 12 x ∨ 888+103-fastF 12 x ∈ s104))) = true) := e103_0

private def e104_0 : PLift (([455,468,487,531] : List ℕ).all (fun x => decide (104 ≤ fastF 12 x ∧ (104 = fastF 12 x ∨ 888+104-fastF 12 x ∈ s105))) = true) := ⟨by decide +kernel⟩

private def e104 : PLift (s104.all (fun x => decide (104 ≤ fastF 12 x ∧ (104 = fastF 12 x ∨ 888+104-fastF 12 x ∈ s105))) = true) := e104_0

private def e105_0 : PLift (([482,503,548,574] : List ℕ).all (fun x => decide (105 ≤ fastF 12 x ∧ (105 = fastF 12 x ∨ 888+105-fastF 12 x ∈ s106))) = true) := ⟨by decide +kernel⟩

private def e105 : PLift (s105.all (fun x => decide (105 ≤ fastF 12 x ∧ (105 = fastF 12 x ∨ 888+105-fastF 12 x ∈ s106))) = true) := e105_0

private def e106_0 : PLift (([444,478,502,533] : List ℕ).all (fun x => decide (106 ≤ fastF 12 x ∧ (106 = fastF 12 x ∨ 888+106-fastF 12 x ∈ s107))) = true) := ⟨by decide +kernel⟩

private def e106 : PLift (s106.all (fun x => decide (106 ≤ fastF 12 x ∧ (106 = fastF 12 x ∨ 888+106-fastF 12 x ∈ s107))) = true) := e106_0

private def e107_0 : PLift (([518,519,545,549] : List ℕ).all (fun x => decide (107 ≤ fastF 12 x ∧ (107 = fastF 12 x ∨ 888+107-fastF 12 x ∈ s108))) = true) := ⟨by decide +kernel⟩

private def e107 : PLift (s107.all (fun x => decide (107 ≤ fastF 12 x ∧ (107 = fastF 12 x ∨ 888+107-fastF 12 x ∈ s108))) = true) := e107_0

private def e108_0 : PLift (([477,478,493,495] : List ℕ).all (fun x => decide (108 ≤ fastF 12 x ∧ (108 = fastF 12 x ∨ 888+108-fastF 12 x ∈ s109))) = true) := ⟨by decide +kernel⟩

private def e108 : PLift (s108.all (fun x => decide (108 ≤ fastF 12 x ∧ (108 = fastF 12 x ∨ 888+108-fastF 12 x ∈ s109))) = true) := e108_0

private def e109_0 : PLift (([477,508,519,520] : List ℕ).all (fun x => decide (109 ≤ fastF 12 x ∧ (109 = fastF 12 x ∨ 888+109-fastF 12 x ∈ s110))) = true) := ⟨by decide +kernel⟩

private def e109 : PLift (s109.all (fun x => decide (109 ≤ fastF 12 x ∧ (109 = fastF 12 x ∨ 888+109-fastF 12 x ∈ s110))) = true) := e109_0

private def e110_0 : PLift (([479,480,507,520] : List ℕ).all (fun x => decide (110 ≤ fastF 12 x ∧ (110 = fastF 12 x ∨ 888+110-fastF 12 x ∈ s111))) = true) := ⟨by decide +kernel⟩

private def e110 : PLift (s110.all (fun x => decide (110 ≤ fastF 12 x ∧ (110 = fastF 12 x ∨ 888+110-fastF 12 x ∈ s111))) = true) := e110_0

private def e111_0 : PLift (([481,506,524,538] : List ℕ).all (fun x => decide (111 ≤ fastF 12 x ∧ (111 = fastF 12 x ∨ 888+111-fastF 12 x ∈ s112))) = true) := ⟨by decide +kernel⟩

private def e111 : PLift (s111.all (fun x => decide (111 ≤ fastF 12 x ∧ (111 = fastF 12 x ∨ 888+111-fastF 12 x ∈ s112))) = true) := e111_0

private def e112_0 : PLift (([498,524,527,540] : List ℕ).all (fun x => decide (112 ≤ fastF 12 x ∧ (112 = fastF 12 x ∨ 888+112-fastF 12 x ∈ s113))) = true) := ⟨by decide +kernel⟩

private def e112 : PLift (s112.all (fun x => decide (112 ≤ fastF 12 x ∧ (112 = fastF 12 x ∨ 888+112-fastF 12 x ∈ s113))) = true) := e112_0

private def e113_0 : PLift (([469,497,499,568] : List ℕ).all (fun x => decide (113 ≤ fastF 12 x ∧ (113 = fastF 12 x ∨ 888+113-fastF 12 x ∈ s114))) = true) := ⟨by decide +kernel⟩

private def e113 : PLift (s113.all (fun x => decide (113 ≤ fastF 12 x ∧ (113 = fastF 12 x ∨ 888+113-fastF 12 x ∈ s114))) = true) := e113_0

private def e114_0 : PLift (([515,568,570,584] : List ℕ).all (fun x => decide (114 ≤ fastF 12 x ∧ (114 = fastF 12 x ∨ 888+114-fastF 12 x ∈ s115))) = true) := ⟨by decide +kernel⟩

private def e114 : PLift (s114.all (fun x => decide (114 ≤ fastF 12 x ∧ (114 = fastF 12 x ∨ 888+114-fastF 12 x ∈ s115))) = true) := e114_0

private def e115_0 : PLift (([458,483,501,516] : List ℕ).all (fun x => decide (115 ≤ fastF 12 x ∧ (115 = fastF 12 x ∨ 888+115-fastF 12 x ∈ s116))) = true) := ⟨by decide +kernel⟩

private def e115 : PLift (s115.all (fun x => decide (115 ≤ fastF 12 x ∧ (115 = fastF 12 x ∨ 888+115-fastF 12 x ∈ s116))) = true) := e115_0

private def e116_0 : PLift (([467,511,513,541] : List ℕ).all (fun x => decide (116 ≤ fastF 12 x ∧ (116 = fastF 12 x ∨ 888+116-fastF 12 x ∈ s117))) = true) := ⟨by decide +kernel⟩

private def e116 : PLift (s116.all (fun x => decide (116 ≤ fastF 12 x ∧ (116 = fastF 12 x ∨ 888+116-fastF 12 x ∈ s117))) = true) := e116_0

private def e117_0 : PLift (([500,502,531,585] : List ℕ).all (fun x => decide (117 ≤ fastF 12 x ∧ (117 = fastF 12 x ∨ 888+117-fastF 12 x ∈ s118))) = true) := ⟨by decide +kernel⟩

private def e117 : PLift (s117.all (fun x => decide (117 ≤ fastF 12 x ∧ (117 = fastF 12 x ∨ 888+117-fastF 12 x ∈ s118))) = true) := e117_0

private def e118_0 : PLift (([462,559,560,561] : List ℕ).all (fun x => decide (118 ≤ fastF 12 x ∧ (118 = fastF 12 x ∨ 888+118-fastF 12 x ∈ s119))) = true) := ⟨by decide +kernel⟩

private def e118 : PLift (s118.all (fun x => decide (118 ≤ fastF 12 x ∧ (118 = fastF 12 x ∨ 888+118-fastF 12 x ∈ s119))) = true) := e118_0

private def e119_0 : PLift (([446,462,500,577] : List ℕ).all (fun x => decide (119 ≤ fastF 12 x ∧ (119 = fastF 12 x ∨ 888+119-fastF 12 x ∈ s120))) = true) := ⟨by decide +kernel⟩

private def e119 : PLift (s119.all (fun x => decide (119 ≤ fastF 12 x ∧ (119 = fastF 12 x ∨ 888+119-fastF 12 x ∈ s120))) = true) := e119_0

private def e120_0 : PLift (([493,501,559,561] : List ℕ).all (fun x => decide (120 ≤ fastF 12 x ∧ (120 = fastF 12 x ∨ 888+120-fastF 12 x ∈ s121))) = true) := ⟨by decide +kernel⟩

private def e120 : PLift (s120.all (fun x => decide (120 ≤ fastF 12 x ∧ (120 = fastF 12 x ∨ 888+120-fastF 12 x ∈ s121))) = true) := e120_0

private def e121_0 : PLift (([464,520,546,579] : List ℕ).all (fun x => decide (121 ≤ fastF 12 x ∧ (121 = fastF 12 x ∨ 888+121-fastF 12 x ∈ s122))) = true) := ⟨by decide +kernel⟩

private def e121 : PLift (s121.all (fun x => decide (121 ≤ fastF 12 x ∧ (121 = fastF 12 x ∨ 888+121-fastF 12 x ∈ s122))) = true) := e121_0

private def e122_0 : PLift (([480,492,493,519] : List ℕ).all (fun x => decide (122 ≤ fastF 12 x ∧ (122 = fastF 12 x ∨ 888+122-fastF 12 x ∈ s123))) = true) := ⟨by decide +kernel⟩

private def e122 : PLift (s122.all (fun x => decide (122 ≤ fastF 12 x ∧ (122 = fastF 12 x ∨ 888+122-fastF 12 x ∈ s123))) = true) := e122_0

private def e123_0 : PLift (([491,492,522,550] : List ℕ).all (fun x => decide (123 ≤ fastF 12 x ∧ (123 = fastF 12 x ∨ 888+123-fastF 12 x ∈ s124))) = true) := ⟨by decide +kernel⟩

private def e123 : PLift (s123.all (fun x => decide (123 ≤ fastF 12 x ∧ (123 = fastF 12 x ∨ 888+123-fastF 12 x ∈ s124))) = true) := e123_0

private def e124_0 : PLift (([461,474,492,496] : List ℕ).all (fun x => decide (124 ≤ fastF 12 x ∧ (124 = fastF 12 x ∨ 888+124-fastF 12 x ∈ s125))) = true) := ⟨by decide +kernel⟩

private def e124 : PLift (s124.all (fun x => decide (124 ≤ fastF 12 x ∧ (124 = fastF 12 x ∨ 888+124-fastF 12 x ∈ s125))) = true) := e124_0

private def e125_0 : PLift (([488,493,550,609] : List ℕ).all (fun x => decide (125 ≤ fastF 12 x ∧ (125 = fastF 12 x ∨ 888+125-fastF 12 x ∈ s126))) = true) := ⟨by decide +kernel⟩

private def e125 : PLift (s125.all (fun x => decide (125 ≤ fastF 12 x ∧ (125 = fastF 12 x ∨ 888+125-fastF 12 x ∈ s126))) = true) := e125_0

private def e126_0 : PLift (([469,498,508,525] : List ℕ).all (fun x => decide (126 ≤ fastF 12 x ∧ (126 = fastF 12 x ∨ 888+126-fastF 12 x ∈ s127))) = true) := ⟨by decide +kernel⟩

private def e126 : PLift (s126.all (fun x => decide (126 ≤ fastF 12 x ∧ (126 = fastF 12 x ∨ 888+126-fastF 12 x ∈ s127))) = true) := e126_0

private def e127_0 : PLift (([498,524,581,582] : List ℕ).all (fun x => decide (127 ≤ fastF 12 x ∧ (127 = fastF 12 x ∨ 888+127-fastF 12 x ∈ s128))) = true) := ⟨by decide +kernel⟩

private def e127 : PLift (s127.all (fun x => decide (127 ≤ fastF 12 x ∧ (127 = fastF 12 x ∨ 888+127-fastF 12 x ∈ s128))) = true) := e127_0

private def e128_0 : PLift (([453,502,514,583] : List ℕ).all (fun x => decide (128 ≤ fastF 12 x ∧ (128 = fastF 12 x ∨ 888+128-fastF 12 x ∈ s129))) = true) := ⟨by decide +kernel⟩

private def e128 : PLift (s128.all (fun x => decide (128 ≤ fastF 12 x ∧ (128 = fastF 12 x ∨ 888+128-fastF 12 x ∈ s129))) = true) := e128_0

private def e129_0 : PLift (([488,513,539,571] : List ℕ).all (fun x => decide (129 ≤ fastF 12 x ∧ (129 = fastF 12 x ∨ 888+129-fastF 12 x ∈ s130))) = true) := ⟨by decide +kernel⟩

private def e129 : PLift (s129.all (fun x => decide (129 ≤ fastF 12 x ∧ (129 = fastF 12 x ∨ 888+129-fastF 12 x ∈ s130))) = true) := e129_0

private def e130_0 : PLift (([512,513,530,532] : List ℕ).all (fun x => decide (130 ≤ fastF 12 x ∧ (130 = fastF 12 x ∨ 888+130-fastF 12 x ∈ s131))) = true) := ⟨by decide +kernel⟩

private def e130 : PLift (s130.all (fun x => decide (130 ≤ fastF 12 x ∧ (130 = fastF 12 x ∨ 888+130-fastF 12 x ∈ s131))) = true) := e130_0

private def e131_0 : PLift (([514,530,559,573] : List ℕ).all (fun x => decide (131 ≤ fastF 12 x ∧ (131 = fastF 12 x ∨ 888+131-fastF 12 x ∈ s132))) = true) := ⟨by decide +kernel⟩

private def e131 : PLift (s131.all (fun x => decide (131 ≤ fastF 12 x ∧ (131 = fastF 12 x ∨ 888+131-fastF 12 x ∈ s132))) = true) := e131_0

private def e132_0 : PLift (([475,503,516,574] : List ℕ).all (fun x => decide (132 ≤ fastF 12 x ∧ (132 = fastF 12 x ∨ 888+132-fastF 12 x ∈ s133))) = true) := ⟨by decide +kernel⟩

private def e132 : PLift (s132.all (fun x => decide (132 ≤ fastF 12 x ∧ (132 = fastF 12 x ∨ 888+132-fastF 12 x ∈ s133))) = true) := e132_0

private def e133_0 : PLift (([484,505,560,574] : List ℕ).all (fun x => decide (133 ≤ fastF 12 x ∧ (133 = fastF 12 x ∨ 888+133-fastF 12 x ∈ s134))) = true) := ⟨by decide +kernel⟩

private def e133 : PLift (s133.all (fun x => decide (133 ≤ fastF 12 x ∧ (133 = fastF 12 x ∨ 888+133-fastF 12 x ∈ s134))) = true) := e133_0

private def e134_0 : PLift (([461,506,515,546] : List ℕ).all (fun x => decide (134 ≤ fastF 12 x ∧ (134 = fastF 12 x ∨ 888+134-fastF 12 x ∈ s135))) = true) := ⟨by decide +kernel⟩

private def e134 : PLift (s134.all (fun x => decide (134 ≤ fastF 12 x ∧ (134 = fastF 12 x ∨ 888+134-fastF 12 x ∈ s135))) = true) := e134_0

private def e135_0 : PLift (([498,503,506,563] : List ℕ).all (fun x => decide (135 ≤ fastF 12 x ∧ (135 = fastF 12 x ∨ 888+135-fastF 12 x ∈ s136))) = true) := ⟨by decide +kernel⟩

private def e135 : PLift (s135.all (fun x => decide (135 ≤ fastF 12 x ∧ (135 = fastF 12 x ∨ 888+135-fastF 12 x ∈ s136))) = true) := e135_0

private def e136_0 : PLift (([563,564,565,591] : List ℕ).all (fun x => decide (136 ≤ fastF 12 x ∧ (136 = fastF 12 x ∨ 888+136-fastF 12 x ∈ s137))) = true) := ⟨by decide +kernel⟩

private def e136 : PLift (s136.all (fun x => decide (136 ≤ fastF 12 x ∧ (136 = fastF 12 x ∨ 888+136-fastF 12 x ∈ s137))) = true) := e136_0

private def e137_0 : PLift (([466,552,566,567] : List ℕ).all (fun x => decide (137 ≤ fastF 12 x ∧ (137 = fastF 12 x ∨ 888+137-fastF 12 x ∈ s138))) = true) := ⟨by decide +kernel⟩

private def e137 : PLift (s137.all (fun x => decide (137 ≤ fastF 12 x ∧ (137 = fastF 12 x ∨ 888+137-fastF 12 x ∈ s138))) = true) := e137_0

private def e138_0 : PLift (([495,537,554,621] : List ℕ).all (fun x => decide (138 ≤ fastF 12 x ∧ (138 = fastF 12 x ∨ 888+138-fastF 12 x ∈ s139))) = true) := ⟨by decide +kernel⟩

private def e138 : PLift (s138.all (fun x => decide (138 ≤ fastF 12 x ∧ (138 = fastF 12 x ∨ 888+138-fastF 12 x ∈ s139))) = true) := e138_0

private def e139_0 : PLift (([437,463,507,538] : List ℕ).all (fun x => decide (139 ≤ fastF 12 x ∧ (139 = fastF 12 x ∨ 888+139-fastF 12 x ∈ s140))) = true) := ⟨by decide +kernel⟩

private def e139 : PLift (s139.all (fun x => decide (139 ≤ fastF 12 x ∧ (139 = fastF 12 x ∨ 888+139-fastF 12 x ∈ s140))) = true) := e139_0

private def e140_0 : PLift (([552,553,555,621] : List ℕ).all (fun x => decide (140 ≤ fastF 12 x ∧ (140 = fastF 12 x ∨ 888+140-fastF 12 x ∈ s141))) = true) := ⟨by decide +kernel⟩

private def e140 : PLift (s140.all (fun x => decide (140 ≤ fastF 12 x ∧ (140 = fastF 12 x ∨ 888+140-fastF 12 x ∈ s141))) = true) := e140_0

private def e141_0 : PLift (([439,482,483,498] : List ℕ).all (fun x => decide (141 ≤ fastF 12 x ∧ (141 = fastF 12 x ∨ 888+141-fastF 12 x ∈ s142))) = true) := ⟨by decide +kernel⟩

private def e141 : PLift (s141.all (fun x => decide (141 ≤ fastF 12 x ∧ (141 = fastF 12 x ∨ 888+141-fastF 12 x ∈ s142))) = true) := e141_0

private def e142_0 : PLift (([538,539,597,609] : List ℕ).all (fun x => decide (142 ≤ fastF 12 x ∧ (142 = fastF 12 x ∨ 888+142-fastF 12 x ∈ s143))) = true) := ⟨by decide +kernel⟩

private def e142 : PLift (s142.all (fun x => decide (142 ≤ fastF 12 x ∧ (142 = fastF 12 x ∨ 888+142-fastF 12 x ∈ s143))) = true) := e142_0

private def e143_0 : PLift (([486,543,558,559] : List ℕ).all (fun x => decide (143 ≤ fastF 12 x ∧ (143 = fastF 12 x ∨ 888+143-fastF 12 x ∈ s144))) = true) := ⟨by decide +kernel⟩

private def e143 : PLift (s143.all (fun x => decide (143 ≤ fastF 12 x ∧ (143 = fastF 12 x ∨ 888+143-fastF 12 x ∈ s144))) = true) := e143_0

private def e144_0 : PLift (([486,487,545,557] : List ℕ).all (fun x => decide (144 ≤ fastF 12 x ∧ (144 = fastF 12 x ∨ 888+144-fastF 12 x ∈ s145))) = true) := ⟨by decide +kernel⟩

private def e144 : PLift (s144.all (fun x => decide (144 ≤ fastF 12 x ∧ (144 = fastF 12 x ∨ 888+144-fastF 12 x ∈ s145))) = true) := e144_0

private def e145_0 : PLift (([503,515,543,558] : List ℕ).all (fun x => decide (145 ≤ fastF 12 x ∧ (145 = fastF 12 x ∨ 888+145-fastF 12 x ∈ s146))) = true) := ⟨by decide +kernel⟩

private def e145 : PLift (s145.all (fun x => decide (145 ≤ fastF 12 x ∧ (145 = fastF 12 x ∨ 888+145-fastF 12 x ∈ s146))) = true) := e145_0

private def e146_0 : PLift (([488,514,547,573] : List ℕ).all (fun x => decide (146 ≤ fastF 12 x ∧ (146 = fastF 12 x ∨ 888+146-fastF 12 x ∈ s147))) = true) := ⟨by decide +kernel⟩

private def e146 : PLift (s146.all (fun x => decide (146 ≤ fastF 12 x ∧ (146 = fastF 12 x ∨ 888+146-fastF 12 x ∈ s147))) = true) := e146_0

private def e147_0 : PLift (([502,518,529,531] : List ℕ).all (fun x => decide (147 ≤ fastF 12 x ∧ (147 = fastF 12 x ∨ 888+147-fastF 12 x ∈ s148))) = true) := ⟨by decide +kernel⟩

private def e147 : PLift (s147.all (fun x => decide (147 ≤ fastF 12 x ∧ (147 = fastF 12 x ∨ 888+147-fastF 12 x ∈ s148))) = true) := e147_0

private def e148_0 : PLift (([533,590,591,605] : List ℕ).all (fun x => decide (148 ≤ fastF 12 x ∧ (148 = fastF 12 x ∨ 888+148-fastF 12 x ∈ s149))) = true) := ⟨by decide +kernel⟩

private def e148 : PLift (s148.all (fun x => decide (148 ≤ fastF 12 x ∧ (148 = fastF 12 x ∨ 888+148-fastF 12 x ∈ s149))) = true) := e148_0

private def e149_0 : PLift (([478,494,538,561] : List ℕ).all (fun x => decide (149 ≤ fastF 12 x ∧ (149 = fastF 12 x ∨ 888+149-fastF 12 x ∈ s150))) = true) := ⟨by decide +kernel⟩

private def e149 : PLift (s149.all (fun x => decide (149 ≤ fastF 12 x ∧ (149 = fastF 12 x ∨ 888+149-fastF 12 x ∈ s150))) = true) := e149_0

private def e150_0 : PLift (([534,561,565,608] : List ℕ).all (fun x => decide (150 ≤ fastF 12 x ∧ (150 = fastF 12 x ∨ 888+150-fastF 12 x ∈ s151))) = true) := ⟨by decide +kernel⟩

private def e150 : PLift (s150.all (fun x => decide (150 ≤ fastF 12 x ∧ (150 = fastF 12 x ∨ 888+150-fastF 12 x ∈ s151))) = true) := e150_0

private def e151_0 : PLift (([510,566,580,609] : List ℕ).all (fun x => decide (151 ≤ fastF 12 x ∧ (151 = fastF 12 x ∨ 888+151-fastF 12 x ∈ s152))) = true) := ⟨by decide +kernel⟩

private def e151 : PLift (s151.all (fun x => decide (151 ≤ fastF 12 x ∧ (151 = fastF 12 x ∨ 888+151-fastF 12 x ∈ s152))) = true) := e151_0

private def e152_0 : PLift (([494,495,534,551] : List ℕ).all (fun x => decide (152 ≤ fastF 12 x ∧ (152 = fastF 12 x ∨ 888+152-fastF 12 x ∈ s153))) = true) := ⟨by decide +kernel⟩

private def e152 : PLift (s152.all (fun x => decide (152 ≤ fastF 12 x ∧ (152 = fastF 12 x ∨ 888+152-fastF 12 x ∈ s153))) = true) := e152_0

private def e153_0 : PLift (([509,521,537,582] : List ℕ).all (fun x => decide (153 ≤ fastF 12 x ∧ (153 = fastF 12 x ∨ 888+153-fastF 12 x ∈ s154))) = true) := ⟨by decide +kernel⟩

private def e153 : PLift (s153.all (fun x => decide (153 ≤ fastF 12 x ∧ (153 = fastF 12 x ∨ 888+153-fastF 12 x ∈ s154))) = true) := e153_0

private def e154_0 : PLift (([508,528,552,553] : List ℕ).all (fun x => decide (154 ≤ fastF 12 x ∧ (154 = fastF 12 x ∨ 888+154-fastF 12 x ∈ s155))) = true) := ⟨by decide +kernel⟩

private def e154 : PLift (s154.all (fun x => decide (154 ≤ fastF 12 x ∧ (154 = fastF 12 x ∨ 888+154-fastF 12 x ∈ s155))) = true) := e154_0

private def e155_0 : PLift (([496,512,552,626] : List ℕ).all (fun x => decide (155 ≤ fastF 12 x ∧ (155 = fastF 12 x ∨ 888+155-fastF 12 x ∈ s156))) = true) := ⟨by decide +kernel⟩

private def e155 : PLift (s155.all (fun x => decide (155 ≤ fastF 12 x ∧ (155 = fastF 12 x ∨ 888+155-fastF 12 x ∈ s156))) = true) := e155_0

private def e156_0 : PLift (([473,513,555,640] : List ℕ).all (fun x => decide (156 ≤ fastF 12 x ∧ (156 = fastF 12 x ∨ 888+156-fastF 12 x ∈ s157))) = true) := ⟨by decide +kernel⟩

private def e156 : PLift (s156.all (fun x => decide (156 ≤ fastF 12 x ∧ (156 = fastF 12 x ∨ 888+156-fastF 12 x ∈ s157))) = true) := e156_0

private def e157_0 : PLift (([499,533,540,581] : List ℕ).all (fun x => decide (157 ≤ fastF 12 x ∧ (157 = fastF 12 x ∨ 888+157-fastF 12 x ∈ s158))) = true) := ⟨by decide +kernel⟩

private def e157 : PLift (s157.all (fun x => decide (157 ≤ fastF 12 x ∧ (157 = fastF 12 x ∨ 888+157-fastF 12 x ∈ s158))) = true) := e157_0

private def e158_0 : PLift (([483,542,570,614] : List ℕ).all (fun x => decide (158 ≤ fastF 12 x ∧ (158 = fastF 12 x ∨ 888+158-fastF 12 x ∈ s159))) = true) := ⟨by decide +kernel⟩

private def e158 : PLift (s158.all (fun x => decide (158 ≤ fastF 12 x ∧ (158 = fastF 12 x ∨ 888+158-fastF 12 x ∈ s159))) = true) := e158_0

private def e159_0 : PLift (([488,528,545,556] : List ℕ).all (fun x => decide (159 ≤ fastF 12 x ∧ (159 = fastF 12 x ∨ 888+159-fastF 12 x ∈ s160))) = true) := ⟨by decide +kernel⟩

private def e159 : PLift (s159.all (fun x => decide (159 ≤ fastF 12 x ∧ (159 = fastF 12 x ∨ 888+159-fastF 12 x ∈ s160))) = true) := e159_0

private def e160_0 : PLift (([530,533,542,631] : List ℕ).all (fun x => decide (160 ≤ fastF 12 x ∧ (160 = fastF 12 x ∨ 888+160-fastF 12 x ∈ s161))) = true) := ⟨by decide +kernel⟩

private def e160 : PLift (s160.all (fun x => decide (160 ≤ fastF 12 x ∧ (160 = fastF 12 x ∨ 888+160-fastF 12 x ∈ s161))) = true) := e160_0

private def e161_0 : PLift (([530,573,579,603] : List ℕ).all (fun x => decide (161 ≤ fastF 12 x ∧ (161 = fastF 12 x ∨ 888+161-fastF 12 x ∈ s162))) = true) := ⟨by decide +kernel⟩

private def e161 : PLift (s161.all (fun x => decide (161 ≤ fastF 12 x ∧ (161 = fastF 12 x ∨ 888+161-fastF 12 x ∈ s162))) = true) := e161_0

private def e162_0 : PLift (([520,533,534,604] : List ℕ).all (fun x => decide (162 ≤ fastF 12 x ∧ (162 = fastF 12 x ∨ 888+162-fastF 12 x ∈ s163))) = true) := ⟨by decide +kernel⟩

private def e162 : PLift (s162.all (fun x => decide (162 ≤ fastF 12 x ∧ (162 = fastF 12 x ∨ 888+162-fastF 12 x ∈ s163))) = true) := e162_0

private def e163_0 : PLift (([533,536,575,592] : List ℕ).all (fun x => decide (163 ≤ fastF 12 x ∧ (163 = fastF 12 x ∨ 888+163-fastF 12 x ∈ s164))) = true) := ⟨by decide +kernel⟩

private def e163 : PLift (s163.all (fun x => decide (163 ≤ fastF 12 x ∧ (163 = fastF 12 x ∨ 888+163-fastF 12 x ∈ s164))) = true) := e163_0

private def e164_0 : PLift (([494,520,562,576] : List ℕ).all (fun x => decide (164 ≤ fastF 12 x ∧ (164 = fastF 12 x ∨ 888+164-fastF 12 x ∈ s165))) = true) := ⟨by decide +kernel⟩

private def e164 : PLift (s164.all (fun x => decide (164 ≤ fastF 12 x ∧ (164 = fastF 12 x ∨ 888+164-fastF 12 x ∈ s165))) = true) := e164_0

private def e165_0 : PLift (([535,549,553,609] : List ℕ).all (fun x => decide (165 ≤ fastF 12 x ∧ (165 = fastF 12 x ∨ 888+165-fastF 12 x ∈ s166))) = true) := ⟨by decide +kernel⟩

private def e165 : PLift (s165.all (fun x => decide (165 ≤ fastF 12 x ∧ (165 = fastF 12 x ∨ 888+165-fastF 12 x ∈ s166))) = true) := e165_0

private def e166_0 : PLift (([507,509,553,580] : List ℕ).all (fun x => decide (166 ≤ fastF 12 x ∧ (166 = fastF 12 x ∨ 888+166-fastF 12 x ∈ s167))) = true) := ⟨by decide +kernel⟩

private def e166 : PLift (s166.all (fun x => decide (166 ≤ fastF 12 x ∧ (166 = fastF 12 x ∨ 888+166-fastF 12 x ∈ s167))) = true) := e166_0

private def e167_0 : PLift (([508,509,565,580] : List ℕ).all (fun x => decide (167 ≤ fastF 12 x ∧ (167 = fastF 12 x ∨ 888+167-fastF 12 x ∈ s168))) = true) := ⟨by decide +kernel⟩

private def e167 : PLift (s167.all (fun x => decide (167 ≤ fastF 12 x ∧ (167 = fastF 12 x ∨ 888+167-fastF 12 x ∈ s168))) = true) := e167_0

private def e168_0 : PLift (([510,565,566,583] : List ℕ).all (fun x => decide (168 ≤ fastF 12 x ∧ (168 = fastF 12 x ∨ 888+168-fastF 12 x ∈ s169))) = true) := ⟨by decide +kernel⟩

private def e168 : PLift (s168.all (fun x => decide (168 ≤ fastF 12 x ∧ (168 = fastF 12 x ∨ 888+168-fastF 12 x ∈ s169))) = true) := e168_0

private def e169_0 : PLift (([528,551,568,584] : List ℕ).all (fun x => decide (169 ≤ fastF 12 x ∧ (169 = fastF 12 x ∨ 888+169-fastF 12 x ∈ s170))) = true) := ⟨by decide +kernel⟩

private def e169 : PLift (s169.all (fun x => decide (169 ≤ fastF 12 x ∧ (169 = fastF 12 x ∨ 888+169-fastF 12 x ∈ s170))) = true) := e169_0

private def e170_0 : PLift (([513,526,571,641] : List ℕ).all (fun x => decide (170 ≤ fastF 12 x ∧ (170 = fastF 12 x ∨ 888+170-fastF 12 x ∈ s171))) = true) := ⟨by decide +kernel⟩

private def e170 : PLift (s170.all (fun x => decide (170 ≤ fastF 12 x ∧ (170 = fastF 12 x ∨ 888+170-fastF 12 x ∈ s171))) = true) := e170_0

private def e171_0 : PLift (([526,532,554,573] : List ℕ).all (fun x => decide (171 ≤ fastF 12 x ∧ (171 = fastF 12 x ∨ 888+171-fastF 12 x ∈ s172))) = true) := ⟨by decide +kernel⟩

private def e171 : PLift (s171.all (fun x => decide (171 ≤ fastF 12 x ∧ (171 = fastF 12 x ∨ 888+171-fastF 12 x ∈ s172))) = true) := e171_0

private def e172_0 : PLift (([496,527,543,600] : List ℕ).all (fun x => decide (172 ≤ fastF 12 x ∧ (172 = fastF 12 x ∨ 888+172-fastF 12 x ∈ s173))) = true) := ⟨by decide +kernel⟩

private def e172 : PLift (s172.all (fun x => decide (172 ≤ fastF 12 x ∧ (172 = fastF 12 x ∨ 888+172-fastF 12 x ∈ s173))) = true) := e172_0

private def e173_0 : PLift (([529,559,574,657] : List ℕ).all (fun x => decide (173 ≤ fastF 12 x ∧ (173 = fastF 12 x ∨ 888+173-fastF 12 x ∈ s174))) = true) := ⟨by decide +kernel⟩

private def e173 : PLift (s173.all (fun x => decide (173 ≤ fastF 12 x ∧ (173 = fastF 12 x ∨ 888+173-fastF 12 x ∈ s174))) = true) := e173_0

private def e174_0 : PLift (([477,517,546,631] : List ℕ).all (fun x => decide (174 ≤ fastF 12 x ∧ (174 = fastF 12 x ∨ 888+174-fastF 12 x ∈ s175))) = true) := ⟨by decide +kernel⟩

private def e174 : PLift (s174.all (fun x => decide (174 ≤ fastF 12 x ∧ (174 = fastF 12 x ∨ 888+174-fastF 12 x ∈ s175))) = true) := e174_0

private def e175_0 : PLift (([546,575,585,593] : List ℕ).all (fun x => decide (175 ≤ fastF 12 x ∧ (175 = fastF 12 x ∨ 888+175-fastF 12 x ∈ s176))) = true) := ⟨by decide +kernel⟩

private def e175 : PLift (s175.all (fun x => decide (175 ≤ fastF 12 x ∧ (175 = fastF 12 x ∨ 888+175-fastF 12 x ∈ s176))) = true) := e175_0

private def e176_0 : PLift (([490,520,532,547] : List ℕ).all (fun x => decide (176 ≤ fastF 12 x ∧ (176 = fastF 12 x ∨ 888+176-fastF 12 x ∈ s177))) = true) := ⟨by decide +kernel⟩

private def e176 : PLift (s176.all (fun x => decide (176 ≤ fastF 12 x ∧ (176 = fastF 12 x ∨ 888+176-fastF 12 x ∈ s177))) = true) := e176_0

private def e177_0 : PLift (([532,544,547,605] : List ℕ).all (fun x => decide (177 ≤ fastF 12 x ∧ (177 = fastF 12 x ∨ 888+177-fastF 12 x ∈ s178))) = true) := ⟨by decide +kernel⟩

private def e177 : PLift (s177.all (fun x => decide (177 ≤ fastF 12 x ∧ (177 = fastF 12 x ∨ 888+177-fastF 12 x ∈ s178))) = true) := e177_0

private def e178_0 : PLift (([533,564,567,606] : List ℕ).all (fun x => decide (178 ≤ fastF 12 x ∧ (178 = fastF 12 x ∨ 888+178-fastF 12 x ∈ s179))) = true) := ⟨by decide +kernel⟩

private def e178 : PLift (s178.all (fun x => decide (178 ≤ fastF 12 x ∧ (178 = fastF 12 x ∨ 888+178-fastF 12 x ∈ s179))) = true) := e178_0

private def e179_0 : PLift (([553,591,595,609] : List ℕ).all (fun x => decide (179 ≤ fastF 12 x ∧ (179 = fastF 12 x ∨ 888+179-fastF 12 x ∈ s180))) = true) := ⟨by decide +kernel⟩

private def e179 : PLift (s179.all (fun x => decide (179 ≤ fastF 12 x ∧ (179 = fastF 12 x ∨ 888+179-fastF 12 x ∈ s180))) = true) := e179_0

private def e180_0 : PLift (([509,521,523,625] : List ℕ).all (fun x => decide (180 ≤ fastF 12 x ∧ (180 = fastF 12 x ∨ 888+180-fastF 12 x ∈ s181))) = true) := ⟨by decide +kernel⟩

private def e180 : PLift (s180.all (fun x => decide (180 ≤ fastF 12 x ∧ (180 = fastF 12 x ∨ 888+180-fastF 12 x ∈ s181))) = true) := e180_0

private def e181_0 : PLift (([497,535,536,579] : List ℕ).all (fun x => decide (181 ≤ fastF 12 x ∧ (181 = fastF 12 x ∨ 888+181-fastF 12 x ∈ s182))) = true) := ⟨by decide +kernel⟩

private def e181 : PLift (s181.all (fun x => decide (181 ≤ fastF 12 x ∧ (181 = fastF 12 x ∨ 888+181-fastF 12 x ∈ s182))) = true) := e181_0

private def e182_0 : PLift (([540,580,596,652] : List ℕ).all (fun x => decide (182 ≤ fastF 12 x ∧ (182 = fastF 12 x ∨ 888+182-fastF 12 x ∈ s183))) = true) := ⟨by decide +kernel⟩

private def e182 : PLift (s182.all (fun x => decide (182 ≤ fastF 12 x ∧ (182 = fastF 12 x ∨ 888+182-fastF 12 x ∈ s183))) = true) := e182_0

private def e183_0 : PLift (([516,525,567,614] : List ℕ).all (fun x => decide (183 ≤ fastF 12 x ∧ (183 = fastF 12 x ∨ 888+183-fastF 12 x ∈ s184))) = true) := ⟨by decide +kernel⟩

private def e183 : PLift (s183.all (fun x => decide (183 ≤ fastF 12 x ∧ (183 = fastF 12 x ∨ 888+183-fastF 12 x ∈ s184))) = true) := e183_0

private def e184_0 : PLift (([513,535,555,600] : List ℕ).all (fun x => decide (184 ≤ fastF 12 x ∧ (184 = fastF 12 x ∨ 888+184-fastF 12 x ∈ s185))) = true) := ⟨by decide +kernel⟩

private def e184 : PLift (s184.all (fun x => decide (184 ≤ fastF 12 x ∧ (184 = fastF 12 x ∨ 888+184-fastF 12 x ∈ s185))) = true) := e184_0

private def e185_0 : PLift (([527,568,571,599] : List ℕ).all (fun x => decide (185 ≤ fastF 12 x ∧ (185 = fastF 12 x ∨ 888+185-fastF 12 x ∈ s186))) = true) := ⟨by decide +kernel⟩

private def e185 : PLift (s185.all (fun x => decide (185 ≤ fastF 12 x ∧ (185 = fastF 12 x ∨ 888+185-fastF 12 x ∈ s186))) = true) := e185_0

private def e186_0 : PLift (([542,587,588] : List ℕ).all (fun x => decide (186 ≤ fastF 12 x ∧ (186 = fastF 12 x ∨ 888+186-fastF 12 x ∈ s187))) = true) := ⟨by decide +kernel⟩

private def e186 : PLift (s186.all (fun x => decide (186 ≤ fastF 12 x ∧ (186 = fastF 12 x ∨ 888+186-fastF 12 x ∈ s187))) = true) := e186_0

private def e187_0 : PLift (([498,516,556] : List ℕ).all (fun x => decide (187 ≤ fastF 12 x ∧ (187 = fastF 12 x ∨ 888+187-fastF 12 x ∈ s188))) = true) := ⟨by decide +kernel⟩

private def e187 : PLift (s187.all (fun x => decide (187 ≤ fastF 12 x ∧ (187 = fastF 12 x ∨ 888+187-fastF 12 x ∈ s188))) = true) := e187_0

private def e188_0 : PLift (([539,561,643] : List ℕ).all (fun x => decide (188 ≤ fastF 12 x ∧ (188 = fastF 12 x ∨ 888+188-fastF 12 x ∈ s189))) = true) := ⟨by decide +kernel⟩

private def e188 : PLift (s188.all (fun x => decide (188 ≤ fastF 12 x ∧ (188 = fastF 12 x ∨ 888+188-fastF 12 x ∈ s189))) = true) := e188_0

private def e189_0 : PLift (([535,589,647] : List ℕ).all (fun x => decide (189 ≤ fastF 12 x ∧ (189 = fastF 12 x ∨ 888+189-fastF 12 x ∈ s190))) = true) := ⟨by decide +kernel⟩

private def e189 : PLift (s189.all (fun x => decide (189 ≤ fastF 12 x ∧ (189 = fastF 12 x ∨ 888+189-fastF 12 x ∈ s190))) = true) := e189_0

private def e190_0 : PLift (([521,550,604] : List ℕ).all (fun x => decide (190 ≤ fastF 12 x ∧ (190 = fastF 12 x ∨ 888+190-fastF 12 x ∈ s191))) = true) := ⟨by decide +kernel⟩

private def e190 : PLift (s190.all (fun x => decide (190 ≤ fastF 12 x ∧ (190 = fastF 12 x ∨ 888+190-fastF 12 x ∈ s191))) = true) := e190_0

private def e191_0 : PLift (([545,563,564] : List ℕ).all (fun x => decide (191 ≤ fastF 12 x ∧ (191 = fastF 12 x ∨ 888+191-fastF 12 x ∈ s192))) = true) := ⟨by decide +kernel⟩

private def e191 : PLift (s191.all (fun x => decide (191 ≤ fastF 12 x ∧ (191 = fastF 12 x ∨ 888+191-fastF 12 x ∈ s192))) = true) := e191_0

private def e192_0 : PLift (([562,621,622] : List ℕ).all (fun x => decide (192 ≤ fastF 12 x ∧ (192 = fastF 12 x ∨ 888+192-fastF 12 x ∈ s193))) = true) := ⟨by decide +kernel⟩

private def e192 : PLift (s192.all (fun x => decide (192 ≤ fastF 12 x ∧ (192 = fastF 12 x ∨ 888+192-fastF 12 x ∈ s193))) = true) := e192_0

private def e193_0 : PLift (([491,509,637] : List ℕ).all (fun x => decide (193 ≤ fastF 12 x ∧ (193 = fastF 12 x ∨ 888+193-fastF 12 x ∈ s194))) = true) := ⟨by decide +kernel⟩

private def e193 : PLift (s193.all (fun x => decide (193 ≤ fastF 12 x ∧ (193 = fastF 12 x ∨ 888+193-fastF 12 x ∈ s194))) = true) := e193_0

private def e194_0 : PLift (([544,569,592] : List ℕ).all (fun x => decide (194 ≤ fastF 12 x ∧ (194 = fastF 12 x ∨ 888+194-fastF 12 x ∈ s195))) = true) := ⟨by decide +kernel⟩

private def e194 : PLift (s194.all (fun x => decide (194 ≤ fastF 12 x ∧ (194 = fastF 12 x ∨ 888+194-fastF 12 x ∈ s195))) = true) := e194_0

private def e195_0 : PLift (([525,580,581] : List ℕ).all (fun x => decide (195 ≤ fastF 12 x ∧ (195 = fastF 12 x ∨ 888+195-fastF 12 x ∈ s196))) = true) := ⟨by decide +kernel⟩

private def e195 : PLift (s195.all (fun x => decide (195 ≤ fastF 12 x ∧ (195 = fastF 12 x ∨ 888+195-fastF 12 x ∈ s196))) = true) := e195_0

private def e196_0 : PLift (([521,538,567] : List ℕ).all (fun x => decide (196 ≤ fastF 12 x ∧ (196 = fastF 12 x ∨ 888+196-fastF 12 x ∈ s197))) = true) := ⟨by decide +kernel⟩

private def e196 : PLift (s196.all (fun x => decide (196 ≤ fastF 12 x ∧ (196 = fastF 12 x ∨ 888+196-fastF 12 x ∈ s197))) = true) := e196_0

private def e197_0 : PLift (([551,612,613] : List ℕ).all (fun x => decide (197 ≤ fastF 12 x ∧ (197 = fastF 12 x ∨ 888+197-fastF 12 x ∈ s198))) = true) := ⟨by decide +kernel⟩

private def e197 : PLift (s197.all (fun x => decide (197 ≤ fastF 12 x ∧ (197 = fastF 12 x ∨ 888+197-fastF 12 x ∈ s198))) = true) := e197_0

private def e198_0 : PLift (([542,543,554] : List ℕ).all (fun x => decide (198 ≤ fastF 12 x ∧ (198 = fastF 12 x ∨ 888+198-fastF 12 x ∈ s199))) = true) := ⟨by decide +kernel⟩

private def e198 : PLift (s198.all (fun x => decide (198 ≤ fastF 12 x ∧ (198 = fastF 12 x ∨ 888+198-fastF 12 x ∈ s199))) = true) := e198_0

private def e199_0 : PLift (([523,568,600] : List ℕ).all (fun x => decide (199 ≤ fastF 12 x ∧ (199 = fastF 12 x ∨ 888+199-fastF 12 x ∈ s200))) = true) := ⟨by decide +kernel⟩

private def e199 : PLift (s199.all (fun x => decide (199 ≤ fastF 12 x ∧ (199 = fastF 12 x ∨ 888+199-fastF 12 x ∈ s200))) = true) := e199_0

private def e200_0 : PLift (([555,586,601] : List ℕ).all (fun x => decide (200 ≤ fastF 12 x ∧ (200 = fastF 12 x ∨ 888+200-fastF 12 x ∈ s201))) = true) := ⟨by decide +kernel⟩

private def e200 : PLift (s200.all (fun x => decide (200 ≤ fastF 12 x ∧ (200 = fastF 12 x ∨ 888+200-fastF 12 x ∈ s201))) = true) := e200_0

private def e201_0 : PLift (([529,543,604] : List ℕ).all (fun x => decide (201 ≤ fastF 12 x ∧ (201 = fastF 12 x ∨ 888+201-fastF 12 x ∈ s202))) = true) := ⟨by decide +kernel⟩

private def e201 : PLift (s201.all (fun x => decide (201 ≤ fastF 12 x ∧ (201 = fastF 12 x ∨ 888+201-fastF 12 x ∈ s202))) = true) := e201_0

private def e202_0 : PLift (([575,603,659] : List ℕ).all (fun x => decide (202 ≤ fastF 12 x ∧ (202 = fastF 12 x ∨ 888+202-fastF 12 x ∈ s203))) = true) := ⟨by decide +kernel⟩

private def e202 : PLift (s202.all (fun x => decide (202 ≤ fastF 12 x ∧ (202 = fastF 12 x ∨ 888+202-fastF 12 x ∈ s203))) = true) := e202_0

private def e203_0 : PLift (([522,559,575] : List ℕ).all (fun x => decide (203 ≤ fastF 12 x ∧ (203 = fastF 12 x ∨ 888+203-fastF 12 x ∈ s204))) = true) := ⟨by decide +kernel⟩

private def e203 : PLift (s203.all (fun x => decide (203 ≤ fastF 12 x ∧ (203 = fastF 12 x ∨ 888+203-fastF 12 x ∈ s204))) = true) := e203_0

private def e204_0 : PLift (([541,547,560] : List ℕ).all (fun x => decide (204 ≤ fastF 12 x ∧ (204 = fastF 12 x ∨ 888+204-fastF 12 x ∈ s205))) = true) := ⟨by decide +kernel⟩

private def e204 : PLift (s204.all (fun x => decide (204 ≤ fastF 12 x ∧ (204 = fastF 12 x ∨ 888+204-fastF 12 x ∈ s205))) = true) := e204_0

private def e205_0 : PLift (([532,560,590] : List ℕ).all (fun x => decide (205 ≤ fastF 12 x ∧ (205 = fastF 12 x ∨ 888+205-fastF 12 x ∈ s206))) = true) := ⟨by decide +kernel⟩

private def e205 : PLift (s205.all (fun x => decide (205 ≤ fastF 12 x ∧ (205 = fastF 12 x ∨ 888+205-fastF 12 x ∈ s206))) = true) := e205_0

private def e206_0 : PLift (([533,551,634] : List ℕ).all (fun x => decide (206 ≤ fastF 12 x ∧ (206 = fastF 12 x ∨ 888+206-fastF 12 x ∈ s207))) = true) := ⟨by decide +kernel⟩

private def e206 : PLift (s206.all (fun x => decide (206 ≤ fastF 12 x ∧ (206 = fastF 12 x ∨ 888+206-fastF 12 x ∈ s207))) = true) := e206_0

private def e207_0 : PLift (([563,596,619] : List ℕ).all (fun x => decide (207 ≤ fastF 12 x ∧ (207 = fastF 12 x ∨ 888+207-fastF 12 x ∈ s208))) = true) := ⟨by decide +kernel⟩

private def e207 : PLift (s207.all (fun x => decide (207 ≤ fastF 12 x ∧ (207 = fastF 12 x ∨ 888+207-fastF 12 x ∈ s208))) = true) := e207_0

private def e208_0 : PLift (([539,637,639] : List ℕ).all (fun x => decide (208 ≤ fastF 12 x ∧ (208 = fastF 12 x ∨ 888+208-fastF 12 x ∈ s209))) = true) := ⟨by decide +kernel⟩

private def e208 : PLift (s208.all (fun x => decide (208 ≤ fastF 12 x ∧ (208 = fastF 12 x ∨ 888+208-fastF 12 x ∈ s209))) = true) := e208_0

private def e209_0 : PLift (([569,584,609] : List ℕ).all (fun x => decide (209 ≤ fastF 12 x ∧ (209 = fastF 12 x ∨ 888+209-fastF 12 x ∈ s210))) = true) := ⟨by decide +kernel⟩

private def e209 : PLift (s209.all (fun x => decide (209 ≤ fastF 12 x ∧ (209 = fastF 12 x ∨ 888+209-fastF 12 x ∈ s210))) = true) := e209_0

private def e210_0 : PLift (([553,595] : List ℕ).all (fun x => decide (210 ≤ fastF 12 x ∧ (210 = fastF 12 x ∨ 888+210-fastF 12 x ∈ s211))) = true) := ⟨by decide +kernel⟩

private def e210 : PLift (s210.all (fun x => decide (210 ≤ fastF 12 x ∧ (210 = fastF 12 x ∨ 888+210-fastF 12 x ∈ s211))) = true) := e210_0

private def e211_0 : PLift (([552,656] : List ℕ).all (fun x => decide (211 ≤ fastF 12 x ∧ (211 = fastF 12 x ∨ 888+211-fastF 12 x ∈ s212))) = true) := ⟨by decide +kernel⟩

private def e211 : PLift (s211.all (fun x => decide (211 ≤ fastF 12 x ∧ (211 = fastF 12 x ∨ 888+211-fastF 12 x ∈ s212))) = true) := e211_0

private def e212_0 : PLift (([497,569] : List ℕ).all (fun x => decide (212 ≤ fastF 12 x ∧ (212 = fastF 12 x ∨ 888+212-fastF 12 x ∈ s213))) = true) := ⟨by decide +kernel⟩

private def e212 : PLift (s212.all (fun x => decide (212 ≤ fastF 12 x ∧ (212 = fastF 12 x ∨ 888+212-fastF 12 x ∈ s213))) = true) := e212_0

private def e213_0 : PLift (([598,683] : List ℕ).all (fun x => decide (213 ≤ fastF 12 x ∧ (213 = fastF 12 x ∨ 888+213-fastF 12 x ∈ s214))) = true) := ⟨by decide +kernel⟩

private def e213 : PLift (s213.all (fun x => decide (213 ≤ fastF 12 x ∧ (213 = fastF 12 x ∨ 888+213-fastF 12 x ∈ s214))) = true) := e213_0

private def e214_0 : PLift (([532,631] : List ℕ).all (fun x => decide (214 ≤ fastF 12 x ∧ (214 = fastF 12 x ∨ 888+214-fastF 12 x ∈ s215))) = true) := ⟨by decide +kernel⟩

private def e214 : PLift (s214.all (fun x => decide (214 ≤ fastF 12 x ∧ (214 = fastF 12 x ∨ 888+214-fastF 12 x ∈ s215))) = true) := e214_0

private def e215_0 : PLift (([633,643] : List ℕ).all (fun x => decide (215 ≤ fastF 12 x ∧ (215 = fastF 12 x ∨ 888+215-fastF 12 x ∈ s216))) = true) := ⟨by decide +kernel⟩

private def e215 : PLift (s215.all (fun x => decide (215 ≤ fastF 12 x ∧ (215 = fastF 12 x ∨ 888+215-fastF 12 x ∈ s216))) = true) := e215_0

private def e216_0 : PLift (([562,620] : List ℕ).all (fun x => decide (216 ≤ fastF 12 x ∧ (216 = fastF 12 x ∨ 888+216-fastF 12 x ∈ s217))) = true) := ⟨by decide +kernel⟩

private def e216 : PLift (s216.all (fun x => decide (216 ≤ fastF 12 x ∧ (216 = fastF 12 x ∨ 888+216-fastF 12 x ∈ s217))) = true) := e216_0

private def e217_0 : PLift (([532,661] : List ℕ).all (fun x => decide (217 ≤ fastF 12 x ∧ (217 = fastF 12 x ∨ 888+217-fastF 12 x ∈ s218))) = true) := ⟨by decide +kernel⟩

private def e217 : PLift (s217.all (fun x => decide (217 ≤ fastF 12 x ∧ (217 = fastF 12 x ∨ 888+217-fastF 12 x ∈ s218))) = true) := e217_0

private def e218_0 : PLift (([522,646] : List ℕ).all (fun x => decide (218 ≤ fastF 12 x ∧ (218 = fastF 12 x ∨ 888+218-fastF 12 x ∈ s219))) = true) := ⟨by decide +kernel⟩

private def e218 : PLift (s218.all (fun x => decide (218 ≤ fastF 12 x ∧ (218 = fastF 12 x ∨ 888+218-fastF 12 x ∈ s219))) = true) := e218_0

private def e219_0 : PLift (([556,566] : List ℕ).all (fun x => decide (219 ≤ fastF 12 x ∧ (219 = fastF 12 x ∨ 888+219-fastF 12 x ∈ s220))) = true) := ⟨by decide +kernel⟩

private def e219 : PLift (s219.all (fun x => decide (219 ≤ fastF 12 x ∧ (219 = fastF 12 x ∨ 888+219-fastF 12 x ∈ s220))) = true) := e219_0

private def e220_0 : PLift (([593,619] : List ℕ).all (fun x => decide (220 ≤ fastF 12 x ∧ (220 = fastF 12 x ∨ 888+220-fastF 12 x ∈ s221))) = true) := ⟨by decide +kernel⟩

private def e220 : PLift (s220.all (fun x => decide (220 ≤ fastF 12 x ∧ (220 = fastF 12 x ∨ 888+220-fastF 12 x ∈ s221))) = true) := e220_0

private def e221_0 : PLift (([535,552] : List ℕ).all (fun x => decide (221 ≤ fastF 12 x ∧ (221 = fastF 12 x ∨ 888+221-fastF 12 x ∈ s222))) = true) := ⟨by decide +kernel⟩

private def e221 : PLift (s221.all (fun x => decide (221 ≤ fastF 12 x ∧ (221 = fastF 12 x ∨ 888+221-fastF 12 x ∈ s222))) = true) := e221_0

private def e222_0 : PLift (([579,636] : List ℕ).all (fun x => decide (222 ≤ fastF 12 x ∧ (222 = fastF 12 x ∨ 888+222-fastF 12 x ∈ s223))) = true) := ⟨by decide +kernel⟩

private def e222 : PLift (s222.all (fun x => decide (222 ≤ fastF 12 x ∧ (222 = fastF 12 x ∨ 888+222-fastF 12 x ∈ s223))) = true) := e222_0

private def e223_0 : PLift (([581,613] : List ℕ).all (fun x => decide (223 ≤ fastF 12 x ∧ (223 = fastF 12 x ∨ 888+223-fastF 12 x ∈ s224))) = true) := ⟨by decide +kernel⟩

private def e223 : PLift (s223.all (fun x => decide (223 ≤ fastF 12 x ∧ (223 = fastF 12 x ∨ 888+223-fastF 12 x ∈ s224))) = true) := e223_0

private def e224_0 : PLift (([549,569] : List ℕ).all (fun x => decide (224 ≤ fastF 12 x ∧ (224 = fastF 12 x ∨ 888+224-fastF 12 x ∈ s225))) = true) := ⟨by decide +kernel⟩

private def e224 : PLift (s224.all (fun x => decide (224 ≤ fastF 12 x ∧ (224 = fastF 12 x ∨ 888+224-fastF 12 x ∈ s225))) = true) := e224_0

private def e225_0 : PLift (([610,612] : List ℕ).all (fun x => decide (225 ≤ fastF 12 x ∧ (225 = fastF 12 x ∨ 888+225-fastF 12 x ∈ s226))) = true) := ⟨by decide +kernel⟩

private def e225 : PLift (s225.all (fun x => decide (225 ≤ fastF 12 x ∧ (225 = fastF 12 x ∨ 888+225-fastF 12 x ∈ s226))) = true) := e225_0

private def e226_0 : PLift (([570,601] : List ℕ).all (fun x => decide (226 ≤ fastF 12 x ∧ (226 = fastF 12 x ∨ 888+226-fastF 12 x ∈ s227))) = true) := ⟨by decide +kernel⟩

private def e226 : PLift (s226.all (fun x => decide (226 ≤ fastF 12 x ∧ (226 = fastF 12 x ∨ 888+226-fastF 12 x ∈ s227))) = true) := e226_0

private def e227_0 : PLift (([613,630] : List ℕ).all (fun x => decide (227 ≤ fastF 12 x ∧ (227 = fastF 12 x ∨ 888+227-fastF 12 x ∈ s228))) = true) := ⟨by decide +kernel⟩

private def e227 : PLift (s227.all (fun x => decide (227 ≤ fastF 12 x ∧ (227 = fastF 12 x ∨ 888+227-fastF 12 x ∈ s228))) = true) := e227_0

private def e228_0 : PLift (([573,660] : List ℕ).all (fun x => decide (228 ≤ fastF 12 x ∧ (228 = fastF 12 x ∨ 888+228-fastF 12 x ∈ s229))) = true) := ⟨by decide +kernel⟩

private def e228 : PLift (s228.all (fun x => decide (228 ≤ fastF 12 x ∧ (228 = fastF 12 x ∨ 888+228-fastF 12 x ∈ s229))) = true) := e228_0

private def e229_0 : PLift (([532,600] : List ℕ).all (fun x => decide (229 ≤ fastF 12 x ∧ (229 = fastF 12 x ∨ 888+229-fastF 12 x ∈ s230))) = true) := ⟨by decide +kernel⟩

private def e229 : PLift (s229.all (fun x => decide (229 ≤ fastF 12 x ∧ (229 = fastF 12 x ∨ 888+229-fastF 12 x ∈ s230))) = true) := e229_0

private def e230_0 : PLift (([616,658] : List ℕ).all (fun x => decide (230 ≤ fastF 12 x ∧ (230 = fastF 12 x ∨ 888+230-fastF 12 x ∈ s231))) = true) := ⟨by decide +kernel⟩

private def e230 : PLift (s230.all (fun x => decide (230 ≤ fastF 12 x ∧ (230 = fastF 12 x ∨ 888+230-fastF 12 x ∈ s231))) = true) := e230_0

private def e231_0 : PLift (([565,592] : List ℕ).all (fun x => decide (231 ≤ fastF 12 x ∧ (231 = fastF 12 x ∨ 888+231-fastF 12 x ∈ s232))) = true) := ⟨by decide +kernel⟩

private def e231 : PLift (s231.all (fun x => decide (231 ≤ fastF 12 x ∧ (231 = fastF 12 x ∨ 888+231-fastF 12 x ∈ s232))) = true) := e231_0

private def e232_0 : PLift (([562,647] : List ℕ).all (fun x => decide (232 ≤ fastF 12 x ∧ (232 = fastF 12 x ∨ 888+232-fastF 12 x ∈ s233))) = true) := ⟨by decide +kernel⟩

private def e232 : PLift (s232.all (fun x => decide (232 ≤ fastF 12 x ∧ (232 = fastF 12 x ∨ 888+232-fastF 12 x ∈ s233))) = true) := e232_0

private def e233_0 : PLift (([564,677] : List ℕ).all (fun x => decide (233 ≤ fastF 12 x ∧ (233 = fastF 12 x ∨ 888+233-fastF 12 x ∈ s234))) = true) := ⟨by decide +kernel⟩

private def e233 : PLift (s233.all (fun x => decide (233 ≤ fastF 12 x ∧ (233 = fastF 12 x ∨ 888+233-fastF 12 x ∈ s234))) = true) := e233_0

private def e234_0 : PLift (([582,664] : List ℕ).all (fun x => decide (234 ≤ fastF 12 x ∧ (234 = fastF 12 x ∨ 888+234-fastF 12 x ∈ s235))) = true) := ⟨by decide +kernel⟩

private def e234 : PLift (s234.all (fun x => decide (234 ≤ fastF 12 x ∧ (234 = fastF 12 x ∨ 888+234-fastF 12 x ∈ s235))) = true) := e234_0

private def e235_0 : PLift (([524,609] : List ℕ).all (fun x => decide (235 ≤ fastF 12 x ∧ (235 = fastF 12 x ∨ 888+235-fastF 12 x ∈ s236))) = true) := ⟨by decide +kernel⟩

private def e235 : PLift (s235.all (fun x => decide (235 ≤ fastF 12 x ∧ (235 = fastF 12 x ∨ 888+235-fastF 12 x ∈ s236))) = true) := e235_0

private def e236_0 : PLift (([579,622] : List ℕ).all (fun x => decide (236 ≤ fastF 12 x ∧ (236 = fastF 12 x ∨ 888+236-fastF 12 x ∈ s237))) = true) := ⟨by decide +kernel⟩

private def e236 : PLift (s236.all (fun x => decide (236 ≤ fastF 12 x ∧ (236 = fastF 12 x ∨ 888+236-fastF 12 x ∈ s237))) = true) := e236_0

private def e237_0 : PLift (([553,595] : List ℕ).all (fun x => decide (237 ≤ fastF 12 x ∧ (237 = fastF 12 x ∨ 888+237-fastF 12 x ∈ s238))) = true) := ⟨by decide +kernel⟩

private def e237 : PLift (s237.all (fun x => decide (237 ≤ fastF 12 x ∧ (237 = fastF 12 x ∨ 888+237-fastF 12 x ∈ s238))) = true) := e237_0

private def e238_0 : PLift (([579,683] : List ℕ).all (fun x => decide (238 ≤ fastF 12 x ∧ (238 = fastF 12 x ∨ 888+238-fastF 12 x ∈ s239))) = true) := ⟨by decide +kernel⟩

private def e238 : PLift (s238.all (fun x => decide (238 ≤ fastF 12 x ∧ (238 = fastF 12 x ∨ 888+238-fastF 12 x ∈ s239))) = true) := e238_0

private def e239_0 : PLift (([557,597] : List ℕ).all (fun x => decide (239 ≤ fastF 12 x ∧ (239 = fastF 12 x ∨ 888+239-fastF 12 x ∈ s240))) = true) := ⟨by decide +kernel⟩

private def e239 : PLift (s239.all (fun x => decide (239 ≤ fastF 12 x ∧ (239 = fastF 12 x ∨ 888+239-fastF 12 x ∈ s240))) = true) := e239_0

private def e240_0 : PLift (([598,656] : List ℕ).all (fun x => decide (240 ≤ fastF 12 x ∧ (240 = fastF 12 x ∨ 888+240-fastF 12 x ∈ s241))) = true) := ⟨by decide +kernel⟩

private def e240 : PLift (s240.all (fun x => decide (240 ≤ fastF 12 x ∧ (240 = fastF 12 x ∨ 888+240-fastF 12 x ∈ s241))) = true) := e240_0

private def e241_0 : PLift (([526,658] : List ℕ).all (fun x => decide (241 ≤ fastF 12 x ∧ (241 = fastF 12 x ∨ 888+241-fastF 12 x ∈ s242))) = true) := ⟨by decide +kernel⟩

private def e241 : PLift (s241.all (fun x => decide (241 ≤ fastF 12 x ∧ (241 = fastF 12 x ∨ 888+241-fastF 12 x ∈ s242))) = true) := e241_0

private def e242_0 : PLift (([576,597] : List ℕ).all (fun x => decide (242 ≤ fastF 12 x ∧ (242 = fastF 12 x ∨ 888+242-fastF 12 x ∈ s243))) = true) := ⟨by decide +kernel⟩

private def e242 : PLift (s242.all (fun x => decide (242 ≤ fastF 12 x ∧ (242 = fastF 12 x ∨ 888+242-fastF 12 x ∈ s243))) = true) := e242_0

private def e243_0 : PLift (([631,659] : List ℕ).all (fun x => decide (243 ≤ fastF 12 x ∧ (243 = fastF 12 x ∨ 888+243-fastF 12 x ∈ s244))) = true) := ⟨by decide +kernel⟩

private def e243 : PLift (s243.all (fun x => decide (243 ≤ fastF 12 x ∧ (243 = fastF 12 x ∨ 888+243-fastF 12 x ∈ s244))) = true) := e243_0

private def e244_0 : PLift (([563,662] : List ℕ).all (fun x => decide (244 ≤ fastF 12 x ∧ (244 = fastF 12 x ∨ 888+244-fastF 12 x ∈ s245))) = true) := ⟨by decide +kernel⟩

private def e244 : PLift (s244.all (fun x => decide (244 ≤ fastF 12 x ∧ (244 = fastF 12 x ∨ 888+244-fastF 12 x ∈ s245))) = true) := e244_0

private def e245_0 : PLift (([533,674] : List ℕ).all (fun x => decide (245 ≤ fastF 12 x ∧ (245 = fastF 12 x ∨ 888+245-fastF 12 x ∈ s246))) = true) := ⟨by decide +kernel⟩

private def e245 : PLift (s245.all (fun x => decide (245 ≤ fastF 12 x ∧ (245 = fastF 12 x ∨ 888+245-fastF 12 x ∈ s246))) = true) := e245_0

private def e246_0 : PLift (([592,658] : List ℕ).all (fun x => decide (246 ≤ fastF 12 x ∧ (246 = fastF 12 x ∨ 888+246-fastF 12 x ∈ s247))) = true) := ⟨by decide +kernel⟩

private def e246 : PLift (s246.all (fun x => decide (246 ≤ fastF 12 x ∧ (246 = fastF 12 x ∨ 888+246-fastF 12 x ∈ s247))) = true) := e246_0

private def e247_0 : PLift (([577,581] : List ℕ).all (fun x => decide (247 ≤ fastF 12 x ∧ (247 = fastF 12 x ∨ 888+247-fastF 12 x ∈ s248))) = true) := ⟨by decide +kernel⟩

private def e247 : PLift (s247.all (fun x => decide (247 ≤ fastF 12 x ∧ (247 = fastF 12 x ∨ 888+247-fastF 12 x ∈ s248))) = true) := e247_0

private def e248_0 : PLift (([573,621] : List ℕ).all (fun x => decide (248 ≤ fastF 12 x ∧ (248 = fastF 12 x ∨ 888+248-fastF 12 x ∈ s249))) = true) := ⟨by decide +kernel⟩

private def e248 : PLift (s248.all (fun x => decide (248 ≤ fastF 12 x ∧ (248 = fastF 12 x ∨ 888+248-fastF 12 x ∈ s249))) = true) := e248_0

private def e249_0 : PLift (([547,620] : List ℕ).all (fun x => decide (249 ≤ fastF 12 x ∧ (249 = fastF 12 x ∨ 888+249-fastF 12 x ∈ s250))) = true) := ⟨by decide +kernel⟩

private def e249 : PLift (s249.all (fun x => decide (249 ≤ fastF 12 x ∧ (249 = fastF 12 x ∨ 888+249-fastF 12 x ∈ s250))) = true) := e249_0

private def e250_0 : PLift (([565,605] : List ℕ).all (fun x => decide (250 ≤ fastF 12 x ∧ (250 = fastF 12 x ∨ 888+250-fastF 12 x ∈ s251))) = true) := ⟨by decide +kernel⟩

private def e250 : PLift (s250.all (fun x => decide (250 ≤ fastF 12 x ∧ (250 = fastF 12 x ∨ 888+250-fastF 12 x ∈ s251))) = true) := e250_0

private def e251_0 : PLift (([640,666] : List ℕ).all (fun x => decide (251 ≤ fastF 12 x ∧ (251 = fastF 12 x ∨ 888+251-fastF 12 x ∈ s252))) = true) := ⟨by decide +kernel⟩

private def e251 : PLift (s251.all (fun x => decide (251 ≤ fastF 12 x ∧ (251 = fastF 12 x ∨ 888+251-fastF 12 x ∈ s252))) = true) := e251_0

private def e252_0 : PLift (([628,671] : List ℕ).all (fun x => decide (252 ≤ fastF 12 x ∧ (252 = fastF 12 x ∨ 888+252-fastF 12 x ∈ s253))) = true) := ⟨by decide +kernel⟩

private def e252 : PLift (s252.all (fun x => decide (252 ≤ fastF 12 x ∧ (252 = fastF 12 x ∨ 888+252-fastF 12 x ∈ s253))) = true) := e252_0

private def e253_0 : PLift (([537,613] : List ℕ).all (fun x => decide (253 ≤ fastF 12 x ∧ (253 = fastF 12 x ∨ 888+253-fastF 12 x ∈ s254))) = true) := ⟨by decide +kernel⟩

private def e253 : PLift (s253.all (fun x => decide (253 ≤ fastF 12 x ∧ (253 = fastF 12 x ∨ 888+253-fastF 12 x ∈ s254))) = true) := e253_0

private def e254_0 : PLift (([599,653] : List ℕ).all (fun x => decide (254 ≤ fastF 12 x ∧ (254 = fastF 12 x ∨ 888+254-fastF 12 x ∈ s255))) = true) := ⟨by decide +kernel⟩

private def e254 : PLift (s254.all (fun x => decide (254 ≤ fastF 12 x ∧ (254 = fastF 12 x ∨ 888+254-fastF 12 x ∈ s255))) = true) := e254_0

private def e255_0 : PLift (([572,657] : List ℕ).all (fun x => decide (255 ≤ fastF 12 x ∧ (255 = fastF 12 x ∨ 888+255-fastF 12 x ∈ s256))) = true) := ⟨by decide +kernel⟩

private def e255 : PLift (s255.all (fun x => decide (255 ≤ fastF 12 x ∧ (255 = fastF 12 x ∨ 888+255-fastF 12 x ∈ s256))) = true) := e255_0

private def e256_0 : PLift (([559,643] : List ℕ).all (fun x => decide (256 ≤ fastF 12 x ∧ (256 = fastF 12 x ∨ 888+256-fastF 12 x ∈ s257))) = true) := ⟨by decide +kernel⟩

private def e256 : PLift (s256.all (fun x => decide (256 ≤ fastF 12 x ∧ (256 = fastF 12 x ∨ 888+256-fastF 12 x ∈ s257))) = true) := e256_0

private def e257_0 : PLift (([600,603] : List ℕ).all (fun x => decide (257 ≤ fastF 12 x ∧ (257 = fastF 12 x ∨ 888+257-fastF 12 x ∈ s258))) = true) := ⟨by decide +kernel⟩

private def e257 : PLift (s257.all (fun x => decide (257 ≤ fastF 12 x ∧ (257 = fastF 12 x ∨ 888+257-fastF 12 x ∈ s258))) = true) := e257_0

private def e258_0 : PLift (([630,644] : List ℕ).all (fun x => decide (258 ≤ fastF 12 x ∧ (258 = fastF 12 x ∨ 888+258-fastF 12 x ∈ s259))) = true) := ⟨by decide +kernel⟩

private def e258 : PLift (s258.all (fun x => decide (258 ≤ fastF 12 x ∧ (258 = fastF 12 x ∨ 888+258-fastF 12 x ∈ s259))) = true) := e258_0

private def e259_0 : PLift (([589,691] : List ℕ).all (fun x => decide (259 ≤ fastF 12 x ∧ (259 = fastF 12 x ∨ 888+259-fastF 12 x ∈ s260))) = true) := ⟨by decide +kernel⟩

private def e259 : PLift (s259.all (fun x => decide (259 ≤ fastF 12 x ∧ (259 = fastF 12 x ∨ 888+259-fastF 12 x ∈ s260))) = true) := e259_0

private def e260_0 : PLift (([549,620] : List ℕ).all (fun x => decide (260 ≤ fastF 12 x ∧ (260 = fastF 12 x ∨ 888+260-fastF 12 x ∈ s261))) = true) := ⟨by decide +kernel⟩

private def e260 : PLift (s260.all (fun x => decide (260 ≤ fastF 12 x ∧ (260 = fastF 12 x ∨ 888+260-fastF 12 x ∈ s261))) = true) := e260_0

private def e261_0 : PLift (([576,648] : List ℕ).all (fun x => decide (261 ≤ fastF 12 x ∧ (261 = fastF 12 x ∨ 888+261-fastF 12 x ∈ s262))) = true) := ⟨by decide +kernel⟩

private def e261 : PLift (s261.all (fun x => decide (261 ≤ fastF 12 x ∧ (261 = fastF 12 x ∨ 888+261-fastF 12 x ∈ s262))) = true) := e261_0

private def e262_0 : PLift (([594,650] : List ℕ).all (fun x => decide (262 ≤ fastF 12 x ∧ (262 = fastF 12 x ∨ 888+262-fastF 12 x ∈ s263))) = true) := ⟨by decide +kernel⟩

private def e262 : PLift (s262.all (fun x => decide (262 ≤ fastF 12 x ∧ (262 = fastF 12 x ∨ 888+262-fastF 12 x ∈ s263))) = true) := e262_0

private def e263_0 : PLift (([560,562] : List ℕ).all (fun x => decide (263 ≤ fastF 12 x ∧ (263 = fastF 12 x ∨ 888+263-fastF 12 x ∈ s264))) = true) := ⟨by decide +kernel⟩

private def e263 : PLift (s263.all (fun x => decide (263 ≤ fastF 12 x ∧ (263 = fastF 12 x ∨ 888+263-fastF 12 x ∈ s264))) = true) := e263_0

private def e264_0 : PLift (([591,708] : List ℕ).all (fun x => decide (264 ≤ fastF 12 x ∧ (264 = fastF 12 x ∨ 888+264-fastF 12 x ∈ s265))) = true) := ⟨by decide +kernel⟩

private def e264 : PLift (s264.all (fun x => decide (264 ≤ fastF 12 x ∧ (264 = fastF 12 x ∨ 888+264-fastF 12 x ∈ s265))) = true) := e264_0

private def e265_0 : PLift (([594,612] : List ℕ).all (fun x => decide (265 ≤ fastF 12 x ∧ (265 = fastF 12 x ∨ 888+265-fastF 12 x ∈ s266))) = true) := ⟨by decide +kernel⟩

private def e265 : PLift (s265.all (fun x => decide (265 ≤ fastF 12 x ∧ (265 = fastF 12 x ∨ 888+265-fastF 12 x ∈ s266))) = true) := e265_0

private def e266_0 : PLift (([563,610] : List ℕ).all (fun x => decide (266 ≤ fastF 12 x ∧ (266 = fastF 12 x ∨ 888+266-fastF 12 x ∈ s267))) = true) := ⟨by decide +kernel⟩

private def e266 : PLift (s266.all (fun x => decide (266 ≤ fastF 12 x ∧ (266 = fastF 12 x ∨ 888+266-fastF 12 x ∈ s267))) = true) := e266_0

private def e267_0 : PLift (([642,696] : List ℕ).all (fun x => decide (267 ≤ fastF 12 x ∧ (267 = fastF 12 x ∨ 888+267-fastF 12 x ∈ s268))) = true) := ⟨by decide +kernel⟩

private def e267 : PLift (s267.all (fun x => decide (267 ≤ fastF 12 x ∧ (267 = fastF 12 x ∨ 888+267-fastF 12 x ∈ s268))) = true) := e267_0

private def e268_0 : PLift (([558,613] : List ℕ).all (fun x => decide (268 ≤ fastF 12 x ∧ (268 = fastF 12 x ∨ 888+268-fastF 12 x ∈ s269))) = true) := ⟨by decide +kernel⟩

private def e268 : PLift (s268.all (fun x => decide (268 ≤ fastF 12 x ∧ (268 = fastF 12 x ∨ 888+268-fastF 12 x ∈ s269))) = true) := e268_0

private def e269_0 : PLift (([611,614] : List ℕ).all (fun x => decide (269 ≤ fastF 12 x ∧ (269 = fastF 12 x ∨ 888+269-fastF 12 x ∈ s270))) = true) := ⟨by decide +kernel⟩

private def e269 : PLift (s269.all (fun x => decide (269 ≤ fastF 12 x ∧ (269 = fastF 12 x ∨ 888+269-fastF 12 x ∈ s270))) = true) := e269_0

private def e270_0 : PLift (([599,630] : List ℕ).all (fun x => decide (270 ≤ fastF 12 x ∧ (270 = fastF 12 x ∨ 888+270-fastF 12 x ∈ s271))) = true) := ⟨by decide +kernel⟩

private def e270 : PLift (s270.all (fun x => decide (270 ≤ fastF 12 x ∧ (270 = fastF 12 x ∨ 888+270-fastF 12 x ∈ s271))) = true) := e270_0

private def e271_0 : PLift (([673,703] : List ℕ).all (fun x => decide (271 ≤ fastF 12 x ∧ (271 = fastF 12 x ∨ 888+271-fastF 12 x ∈ s272))) = true) := ⟨by decide +kernel⟩

private def e271 : PLift (s271.all (fun x => decide (271 ≤ fastF 12 x ∧ (271 = fastF 12 x ∨ 888+271-fastF 12 x ∈ s272))) = true) := e271_0

private def e272_0 : PLift (([634,678] : List ℕ).all (fun x => decide (272 ≤ fastF 12 x ∧ (272 = fastF 12 x ∨ 888+272-fastF 12 x ∈ s273))) = true) := ⟨by decide +kernel⟩

private def e272 : PLift (s272.all (fun x => decide (272 ≤ fastF 12 x ∧ (272 = fastF 12 x ∨ 888+272-fastF 12 x ∈ s273))) = true) := e272_0

private def e273_0 : PLift (([605,662] : List ℕ).all (fun x => decide (273 ≤ fastF 12 x ∧ (273 = fastF 12 x ∨ 888+273-fastF 12 x ∈ s274))) = true) := ⟨by decide +kernel⟩

private def e273 : PLift (s273.all (fun x => decide (273 ≤ fastF 12 x ∧ (273 = fastF 12 x ∨ 888+273-fastF 12 x ∈ s274))) = true) := e273_0

private def e274_0 : PLift (([562,663] : List ℕ).all (fun x => decide (274 ≤ fastF 12 x ∧ (274 = fastF 12 x ∨ 888+274-fastF 12 x ∈ s275))) = true) := ⟨by decide +kernel⟩

private def e274 : PLift (s274.all (fun x => decide (274 ≤ fastF 12 x ∧ (274 = fastF 12 x ∨ 888+274-fastF 12 x ∈ s275))) = true) := e274_0

private def e275_0 : PLift (([546,719] : List ℕ).all (fun x => decide (275 ≤ fastF 12 x ∧ (275 = fastF 12 x ∨ 888+275-fastF 12 x ∈ s276))) = true) := ⟨by decide +kernel⟩

private def e275 : PLift (s275.all (fun x => decide (275 ≤ fastF 12 x ∧ (275 = fastF 12 x ∨ 888+275-fastF 12 x ∈ s276))) = true) := e275_0

private def e276_0 : PLift (([597,647] : List ℕ).all (fun x => decide (276 ≤ fastF 12 x ∧ (276 = fastF 12 x ∨ 888+276-fastF 12 x ∈ s277))) = true) := ⟨by decide +kernel⟩

private def e276 : PLift (s276.all (fun x => decide (276 ≤ fastF 12 x ∧ (276 = fastF 12 x ∨ 888+276-fastF 12 x ∈ s277))) = true) := e276_0

private def e277_0 : PLift (([608,693] : List ℕ).all (fun x => decide (277 ≤ fastF 12 x ∧ (277 = fastF 12 x ∨ 888+277-fastF 12 x ∈ s278))) = true) := ⟨by decide +kernel⟩

private def e277 : PLift (s277.all (fun x => decide (277 ≤ fastF 12 x ∧ (277 = fastF 12 x ∨ 888+277-fastF 12 x ∈ s278))) = true) := e277_0

private def e278_0 : PLift (([568,637] : List ℕ).all (fun x => decide (278 ≤ fastF 12 x ∧ (278 = fastF 12 x ∨ 888+278-fastF 12 x ∈ s279))) = true) := ⟨by decide +kernel⟩

private def e278 : PLift (s278.all (fun x => decide (278 ≤ fastF 12 x ∧ (278 = fastF 12 x ∨ 888+278-fastF 12 x ∈ s279))) = true) := e278_0

private def e279_0 : PLift (([654,680] : List ℕ).all (fun x => decide (279 ≤ fastF 12 x ∧ (279 = fastF 12 x ∨ 888+279-fastF 12 x ∈ s280))) = true) := ⟨by decide +kernel⟩

private def e279 : PLift (s279.all (fun x => decide (279 ≤ fastF 12 x ∧ (279 = fastF 12 x ∨ 888+279-fastF 12 x ∈ s280))) = true) := e279_0

private def e280_0 : PLift (([597,598] : List ℕ).all (fun x => decide (280 ≤ fastF 12 x ∧ (280 = fastF 12 x ∨ 888+280-fastF 12 x ∈ s281))) = true) := ⟨by decide +kernel⟩

private def e280 : PLift (s280.all (fun x => decide (280 ≤ fastF 12 x ∧ (280 = fastF 12 x ∨ 888+280-fastF 12 x ∈ s281))) = true) := e280_0

private def e281_0 : PLift (([697,698] : List ℕ).all (fun x => decide (281 ≤ fastF 12 x ∧ (281 = fastF 12 x ∨ 888+281-fastF 12 x ∈ s282))) = true) := ⟨by decide +kernel⟩

private def e281 : PLift (s281.all (fun x => decide (281 ≤ fastF 12 x ∧ (281 = fastF 12 x ∨ 888+281-fastF 12 x ∈ s282))) = true) := e281_0

private def e282_0 : PLift (([557,573] : List ℕ).all (fun x => decide (282 ≤ fastF 12 x ∧ (282 = fastF 12 x ∨ 888+282-fastF 12 x ∈ s283))) = true) := ⟨by decide +kernel⟩

private def e282 : PLift (s282.all (fun x => decide (282 ≤ fastF 12 x ∧ (282 = fastF 12 x ∨ 888+282-fastF 12 x ∈ s283))) = true) := e282_0

private def e283_0 : PLift (([641,654] : List ℕ).all (fun x => decide (283 ≤ fastF 12 x ∧ (283 = fastF 12 x ∨ 888+283-fastF 12 x ∈ s284))) = true) := ⟨by decide +kernel⟩

private def e283 : PLift (s283.all (fun x => decide (283 ≤ fastF 12 x ∧ (283 = fastF 12 x ∨ 888+283-fastF 12 x ∈ s284))) = true) := e283_0

private def e284_0 : PLift (([602,645] : List ℕ).all (fun x => decide (284 ≤ fastF 12 x ∧ (284 = fastF 12 x ∨ 888+284-fastF 12 x ∈ s285))) = true) := ⟨by decide +kernel⟩

private def e284 : PLift (s284.all (fun x => decide (284 ≤ fastF 12 x ∧ (284 = fastF 12 x ∨ 888+284-fastF 12 x ∈ s285))) = true) := e284_0

private def e285_0 : PLift (([647,673] : List ℕ).all (fun x => decide (285 ≤ fastF 12 x ∧ (285 = fastF 12 x ∨ 888+285-fastF 12 x ∈ s286))) = true) := ⟨by decide +kernel⟩

private def e285 : PLift (s285.all (fun x => decide (285 ≤ fastF 12 x ∧ (285 = fastF 12 x ∨ 888+285-fastF 12 x ∈ s286))) = true) := e285_0

private def e286_0 : PLift (([617,648] : List ℕ).all (fun x => decide (286 ≤ fastF 12 x ∧ (286 = fastF 12 x ∨ 888+286-fastF 12 x ∈ s287))) = true) := ⟨by decide +kernel⟩

private def e286 : PLift (s286.all (fun x => decide (286 ≤ fastF 12 x ∧ (286 = fastF 12 x ∨ 888+286-fastF 12 x ∈ s287))) = true) := e286_0

private def e287_0 : PLift (([619,633] : List ℕ).all (fun x => decide (287 ≤ fastF 12 x ∧ (287 = fastF 12 x ∨ 888+287-fastF 12 x ∈ s288))) = true) := ⟨by decide +kernel⟩

private def e287 : PLift (s287.all (fun x => decide (287 ≤ fastF 12 x ∧ (287 = fastF 12 x ∨ 888+287-fastF 12 x ∈ s288))) = true) := e287_0

private def e288_0 : PLift (([619,692] : List ℕ).all (fun x => decide (288 ≤ fastF 12 x ∧ (288 = fastF 12 x ∨ 888+288-fastF 12 x ∈ s289))) = true) := ⟨by decide +kernel⟩

private def e288 : PLift (s288.all (fun x => decide (288 ≤ fastF 12 x ∧ (288 = fastF 12 x ∨ 888+288-fastF 12 x ∈ s289))) = true) := e288_0

private def e289_0 : PLift (([561,620] : List ℕ).all (fun x => decide (289 ≤ fastF 12 x ∧ (289 = fastF 12 x ∨ 888+289-fastF 12 x ∈ s290))) = true) := ⟨by decide +kernel⟩

private def e289 : PLift (s289.all (fun x => decide (289 ≤ fastF 12 x ∧ (289 = fastF 12 x ∨ 888+289-fastF 12 x ∈ s290))) = true) := e289_0

private def e290_0 : PLift (([605,748] : List ℕ).all (fun x => decide (290 ≤ fastF 12 x ∧ (290 = fastF 12 x ∨ 888+290-fastF 12 x ∈ s291))) = true) := ⟨by decide +kernel⟩

private def e290 : PLift (s290.all (fun x => decide (290 ≤ fastF 12 x ∧ (290 = fastF 12 x ∨ 888+290-fastF 12 x ∈ s291))) = true) := e290_0

private def e291_0 : PLift (([627,680] : List ℕ).all (fun x => decide (291 ≤ fastF 12 x ∧ (291 = fastF 12 x ∨ 888+291-fastF 12 x ∈ s292))) = true) := ⟨by decide +kernel⟩

private def e291 : PLift (s291.all (fun x => decide (291 ≤ fastF 12 x ∧ (291 = fastF 12 x ∨ 888+291-fastF 12 x ∈ s292))) = true) := e291_0

private def e292_0 : PLift (([593,609] : List ℕ).all (fun x => decide (292 ≤ fastF 12 x ∧ (292 = fastF 12 x ∨ 888+292-fastF 12 x ∈ s293))) = true) := ⟨by decide +kernel⟩

private def e292 : PLift (s292.all (fun x => decide (292 ≤ fastF 12 x ∧ (292 = fastF 12 x ∨ 888+292-fastF 12 x ∈ s293))) = true) := e292_0

private def e293_0 : PLift (([607,636] : List ℕ).all (fun x => decide (293 ≤ fastF 12 x ∧ (293 = fastF 12 x ∨ 888+293-fastF 12 x ∈ s294))) = true) := ⟨by decide +kernel⟩

private def e293 : PLift (s293.all (fun x => decide (293 ≤ fastF 12 x ∧ (293 = fastF 12 x ∨ 888+293-fastF 12 x ∈ s294))) = true) := e293_0

private def e294_0 : PLift (([652,684] : List ℕ).all (fun x => decide (294 ≤ fastF 12 x ∧ (294 = fastF 12 x ∨ 888+294-fastF 12 x ∈ s295))) = true) := ⟨by decide +kernel⟩

private def e294 : PLift (s294.all (fun x => decide (294 ≤ fastF 12 x ∧ (294 = fastF 12 x ∨ 888+294-fastF 12 x ∈ s295))) = true) := e294_0

private def e295_0 : PLift (([614,628] : List ℕ).all (fun x => decide (295 ≤ fastF 12 x ∧ (295 = fastF 12 x ∨ 888+295-fastF 12 x ∈ s296))) = true) := ⟨by decide +kernel⟩

private def e295 : PLift (s295.all (fun x => decide (295 ≤ fastF 12 x ∧ (295 = fastF 12 x ∨ 888+295-fastF 12 x ∈ s296))) = true) := e295_0

private def e296_0 : PLift (([580,625] : List ℕ).all (fun x => decide (296 ≤ fastF 12 x ∧ (296 = fastF 12 x ∨ 888+296-fastF 12 x ∈ s297))) = true) := ⟨by decide +kernel⟩

private def e296 : PLift (s296.all (fun x => decide (296 ≤ fastF 12 x ∧ (296 = fastF 12 x ∨ 888+296-fastF 12 x ∈ s297))) = true) := e296_0

private def e297_0 : PLift (([613,639] : List ℕ).all (fun x => decide (297 ≤ fastF 12 x ∧ (297 = fastF 12 x ∨ 888+297-fastF 12 x ∈ s298))) = true) := ⟨by decide +kernel⟩

private def e297 : PLift (s297.all (fun x => decide (297 ≤ fastF 12 x ∧ (297 = fastF 12 x ∨ 888+297-fastF 12 x ∈ s298))) = true) := e297_0

private def e298_0 : PLift (([643,658] : List ℕ).all (fun x => decide (298 ≤ fastF 12 x ∧ (298 = fastF 12 x ∨ 888+298-fastF 12 x ∈ s299))) = true) := ⟨by decide +kernel⟩

private def e298 : PLift (s298.all (fun x => decide (298 ≤ fastF 12 x ∧ (298 = fastF 12 x ∨ 888+298-fastF 12 x ∈ s299))) = true) := e298_0

private def e299_0 : PLift (([633,645] : List ℕ).all (fun x => decide (299 ≤ fastF 12 x ∧ (299 = fastF 12 x ∨ 888+299-fastF 12 x ∈ s300))) = true) := ⟨by decide +kernel⟩

private def e299 : PLift (s299.all (fun x => decide (299 ≤ fastF 12 x ∧ (299 = fastF 12 x ∨ 888+299-fastF 12 x ∈ s300))) = true) := e299_0

private def e300_0 : PLift (([662,704] : List ℕ).all (fun x => decide (300 ≤ fastF 12 x ∧ (300 = fastF 12 x ∨ 888+300-fastF 12 x ∈ s301))) = true) := ⟨by decide +kernel⟩

private def e300 : PLift (s300.all (fun x => decide (300 ≤ fastF 12 x ∧ (300 = fastF 12 x ∨ 888+300-fastF 12 x ∈ s301))) = true) := e300_0

private def e301_0 : PLift (([589,693] : List ℕ).all (fun x => decide (301 ≤ fastF 12 x ∧ (301 = fastF 12 x ∨ 888+301-fastF 12 x ∈ s302))) = true) := ⟨by decide +kernel⟩

private def e301 : PLift (s301.all (fun x => decide (301 ≤ fastF 12 x ∧ (301 = fastF 12 x ∨ 888+301-fastF 12 x ∈ s302))) = true) := e301_0

private def e302_0 : PLift (([592,662] : List ℕ).all (fun x => decide (302 ≤ fastF 12 x ∧ (302 = fastF 12 x ∨ 888+302-fastF 12 x ∈ s303))) = true) := ⟨by decide +kernel⟩

private def e302 : PLift (s302.all (fun x => decide (302 ≤ fastF 12 x ∧ (302 = fastF 12 x ∨ 888+302-fastF 12 x ∈ s303))) = true) := e302_0

private def e303_0 : PLift (([591,633] : List ℕ).all (fun x => decide (303 ≤ fastF 12 x ∧ (303 = fastF 12 x ∨ 888+303-fastF 12 x ∈ s304))) = true) := ⟨by decide +kernel⟩

private def e303 : PLift (s303.all (fun x => decide (303 ≤ fastF 12 x ∧ (303 = fastF 12 x ∨ 888+303-fastF 12 x ∈ s304))) = true) := e303_0

private def e304_0 : PLift (([633,708] : List ℕ).all (fun x => decide (304 ≤ fastF 12 x ∧ (304 = fastF 12 x ∨ 888+304-fastF 12 x ∈ s305))) = true) := ⟨by decide +kernel⟩

private def e304 : PLift (s304.all (fun x => decide (304 ≤ fastF 12 x ∧ (304 = fastF 12 x ∨ 888+304-fastF 12 x ∈ s305))) = true) := e304_0

private def e305_0 : PLift (([652,709] : List ℕ).all (fun x => decide (305 ≤ fastF 12 x ∧ (305 = fastF 12 x ∨ 888+305-fastF 12 x ∈ s306))) = true) := ⟨by decide +kernel⟩

private def e305 : PLift (s305.all (fun x => decide (305 ≤ fastF 12 x ∧ (305 = fastF 12 x ∨ 888+305-fastF 12 x ∈ s306))) = true) := e305_0

private def e306_0 : PLift (([639,670] : List ℕ).all (fun x => decide (306 ≤ fastF 12 x ∧ (306 = fastF 12 x ∨ 888+306-fastF 12 x ∈ s307))) = true) := ⟨by decide +kernel⟩

private def e306 : PLift (s306.all (fun x => decide (306 ≤ fastF 12 x ∧ (306 = fastF 12 x ∨ 888+306-fastF 12 x ∈ s307))) = true) := e306_0

private def e307_0 : PLift (([667,683] : List ℕ).all (fun x => decide (307 ≤ fastF 12 x ∧ (307 = fastF 12 x ∨ 888+307-fastF 12 x ∈ s308))) = true) := ⟨by decide +kernel⟩

private def e307 : PLift (s307.all (fun x => decide (307 ≤ fastF 12 x ∧ (307 = fastF 12 x ∨ 888+307-fastF 12 x ∈ s308))) = true) := e307_0

private def e308_0 : PLift (([626,713] : List ℕ).all (fun x => decide (308 ≤ fastF 12 x ∧ (308 = fastF 12 x ∨ 888+308-fastF 12 x ∈ s309))) = true) := ⟨by decide +kernel⟩

private def e308 : PLift (s308.all (fun x => decide (308 ≤ fastF 12 x ∧ (308 = fastF 12 x ∨ 888+308-fastF 12 x ∈ s309))) = true) := e308_0

private def e309_0 : PLift (([626,659] : List ℕ).all (fun x => decide (309 ≤ fastF 12 x ∧ (309 = fastF 12 x ∨ 888+309-fastF 12 x ∈ s310))) = true) := ⟨by decide +kernel⟩

private def e309 : PLift (s309.all (fun x => decide (309 ≤ fastF 12 x ∧ (309 = fastF 12 x ∨ 888+309-fastF 12 x ∈ s310))) = true) := e309_0

private def e310_0 : PLift (([627,629] : List ℕ).all (fun x => decide (310 ≤ fastF 12 x ∧ (310 = fastF 12 x ∨ 888+310-fastF 12 x ∈ s311))) = true) := ⟨by decide +kernel⟩

private def e310 : PLift (s310.all (fun x => decide (310 ≤ fastF 12 x ∧ (310 = fastF 12 x ∨ 888+310-fastF 12 x ∈ s311))) = true) := e310_0

private def e311_0 : PLift (([612,613] : List ℕ).all (fun x => decide (311 ≤ fastF 12 x ∧ (311 = fastF 12 x ∨ 888+311-fastF 12 x ∈ s312))) = true) := ⟨by decide +kernel⟩

private def e311 : PLift (s311.all (fun x => decide (311 ≤ fastF 12 x ∧ (311 = fastF 12 x ∨ 888+311-fastF 12 x ∈ s312))) = true) := e311_0

private def e312_0 : PLift (([656,657] : List ℕ).all (fun x => decide (312 ≤ fastF 12 x ∧ (312 = fastF 12 x ∨ 888+312-fastF 12 x ∈ s313))) = true) := ⟨by decide +kernel⟩

private def e312 : PLift (s312.all (fun x => decide (312 ≤ fastF 12 x ∧ (312 = fastF 12 x ∨ 888+312-fastF 12 x ∈ s313))) = true) := e312_0

private def e313_0 : PLift (([598,616] : List ℕ).all (fun x => decide (313 ≤ fastF 12 x ∧ (313 = fastF 12 x ∨ 888+313-fastF 12 x ∈ s314))) = true) := ⟨by decide +kernel⟩

private def e313 : PLift (s313.all (fun x => decide (313 ≤ fastF 12 x ∧ (313 = fastF 12 x ∨ 888+313-fastF 12 x ∈ s314))) = true) := e313_0

private def e314_0 : PLift (([675,731] : List ℕ).all (fun x => decide (314 ≤ fastF 12 x ∧ (314 = fastF 12 x ∨ 888+314-fastF 12 x ∈ s315))) = true) := ⟨by decide +kernel⟩

private def e314 : PLift (s314.all (fun x => decide (314 ≤ fastF 12 x ∧ (314 = fastF 12 x ∨ 888+314-fastF 12 x ∈ s315))) = true) := e314_0

private def e315_0 : PLift (([623,662] : List ℕ).all (fun x => decide (315 ≤ fastF 12 x ∧ (315 = fastF 12 x ∨ 888+315-fastF 12 x ∈ s316))) = true) := ⟨by decide +kernel⟩

private def e315 : PLift (s315.all (fun x => decide (315 ≤ fastF 12 x ∧ (315 = fastF 12 x ∨ 888+315-fastF 12 x ∈ s316))) = true) := e315_0

private def e316_0 : PLift (([604,663] : List ℕ).all (fun x => decide (316 ≤ fastF 12 x ∧ (316 = fastF 12 x ∨ 888+316-fastF 12 x ∈ s317))) = true) := ⟨by decide +kernel⟩

private def e316 : PLift (s316.all (fun x => decide (316 ≤ fastF 12 x ∧ (316 = fastF 12 x ∨ 888+316-fastF 12 x ∈ s317))) = true) := e316_0

private def e317_0 : PLift (([588,690] : List ℕ).all (fun x => decide (317 ≤ fastF 12 x ∧ (317 = fastF 12 x ∨ 888+317-fastF 12 x ∈ s318))) = true) := ⟨by decide +kernel⟩

private def e317 : PLift (s317.all (fun x => decide (317 ≤ fastF 12 x ∧ (317 = fastF 12 x ∨ 888+317-fastF 12 x ∈ s318))) = true) := e317_0

private def e318_0 : PLift (([623,647] : List ℕ).all (fun x => decide (318 ≤ fastF 12 x ∧ (318 = fastF 12 x ∨ 888+318-fastF 12 x ∈ s319))) = true) := ⟨by decide +kernel⟩

private def e318 : PLift (s318.all (fun x => decide (318 ≤ fastF 12 x ∧ (318 = fastF 12 x ∨ 888+318-fastF 12 x ∈ s319))) = true) := e318_0

private def e319_0 : PLift (([650,666] : List ℕ).all (fun x => decide (319 ≤ fastF 12 x ∧ (319 = fastF 12 x ∨ 888+319-fastF 12 x ∈ s320))) = true) := ⟨by decide +kernel⟩

private def e319 : PLift (s319.all (fun x => decide (319 ≤ fastF 12 x ∧ (319 = fastF 12 x ∨ 888+319-fastF 12 x ∈ s320))) = true) := e319_0

private def e320_0 : PLift (([619,739] : List ℕ).all (fun x => decide (320 ≤ fastF 12 x ∧ (320 = fastF 12 x ∨ 888+320-fastF 12 x ∈ s321))) = true) := ⟨by decide +kernel⟩

private def e320 : PLift (s320.all (fun x => decide (320 ≤ fastF 12 x ∧ (320 = fastF 12 x ∨ 888+320-fastF 12 x ∈ s321))) = true) := e320_0

private def e321_0 : PLift (([615,652] : List ℕ).all (fun x => decide (321 ≤ fastF 12 x ∧ (321 = fastF 12 x ∨ 888+321-fastF 12 x ∈ s322))) = true) := ⟨by decide +kernel⟩

private def e321 : PLift (s321.all (fun x => decide (321 ≤ fastF 12 x ∧ (321 = fastF 12 x ∨ 888+321-fastF 12 x ∈ s322))) = true) := e321_0

private def e322_0 : PLift (([634,655] : List ℕ).all (fun x => decide (322 ≤ fastF 12 x ∧ (322 = fastF 12 x ∨ 888+322-fastF 12 x ∈ s323))) = true) := ⟨by decide +kernel⟩

private def e322 : PLift (s322.all (fun x => decide (322 ≤ fastF 12 x ∧ (322 = fastF 12 x ∨ 888+322-fastF 12 x ∈ s323))) = true) := e322_0

private def e323_0 : PLift (([625,712] : List ℕ).all (fun x => decide (323 ≤ fastF 12 x ∧ (323 = fastF 12 x ∨ 888+323-fastF 12 x ∈ s324))) = true) := ⟨by decide +kernel⟩

private def e323 : PLift (s323.all (fun x => decide (323 ≤ fastF 12 x ∧ (323 = fastF 12 x ∨ 888+323-fastF 12 x ∈ s324))) = true) := e323_0

private def e324_0 : PLift (([640,658] : List ℕ).all (fun x => decide (324 ≤ fastF 12 x ∧ (324 = fastF 12 x ∨ 888+324-fastF 12 x ∈ s325))) = true) := ⟨by decide +kernel⟩

private def e324 : PLift (s324.all (fun x => decide (324 ≤ fastF 12 x ∧ (324 = fastF 12 x ∨ 888+324-fastF 12 x ∈ s325))) = true) := e324_0

private def e325_0 : PLift (([659,701] : List ℕ).all (fun x => decide (325 ≤ fastF 12 x ∧ (325 = fastF 12 x ∨ 888+325-fastF 12 x ∈ s326))) = true) := ⟨by decide +kernel⟩

private def e325 : PLift (s325.all (fun x => decide (325 ≤ fastF 12 x ∧ (325 = fastF 12 x ∨ 888+325-fastF 12 x ∈ s326))) = true) := e325_0

private def e326_0 : PLift (([586,645] : List ℕ).all (fun x => decide (326 ≤ fastF 12 x ∧ (326 = fastF 12 x ∨ 888+326-fastF 12 x ∈ s327))) = true) := ⟨by decide +kernel⟩

private def e326 : PLift (s326.all (fun x => decide (326 ≤ fastF 12 x ∧ (326 = fastF 12 x ∨ 888+326-fastF 12 x ∈ s327))) = true) := e326_0

private def e327_0 : PLift (([655,689] : List ℕ).all (fun x => decide (327 ≤ fastF 12 x ∧ (327 = fastF 12 x ∨ 888+327-fastF 12 x ∈ s328))) = true) := ⟨by decide +kernel⟩

private def e327 : PLift (s327.all (fun x => decide (327 ≤ fastF 12 x ∧ (327 = fastF 12 x ∨ 888+327-fastF 12 x ∈ s328))) = true) := e327_0

private def e328_0 : PLift (([630,632] : List ℕ).all (fun x => decide (328 ≤ fastF 12 x ∧ (328 = fastF 12 x ∨ 888+328-fastF 12 x ∈ s329))) = true) := ⟨by decide +kernel⟩

private def e328 : PLift (s328.all (fun x => decide (328 ≤ fastF 12 x ∧ (328 = fastF 12 x ∨ 888+328-fastF 12 x ∈ s329))) = true) := e328_0

private def e329_0 : PLift (([732,761] : List ℕ).all (fun x => decide (329 ≤ fastF 12 x ∧ (329 = fastF 12 x ∨ 888+329-fastF 12 x ∈ s330))) = true) := ⟨by decide +kernel⟩

private def e329 : PLift (s329.all (fun x => decide (329 ≤ fastF 12 x ∧ (329 = fastF 12 x ∨ 888+329-fastF 12 x ∈ s330))) = true) := e329_0

private def e330_0 : PLift (([590,623] : List ℕ).all (fun x => decide (330 ≤ fastF 12 x ∧ (330 = fastF 12 x ∨ 888+330-fastF 12 x ∈ s331))) = true) := ⟨by decide +kernel⟩

private def e330 : PLift (s330.all (fun x => decide (330 ≤ fastF 12 x ∧ (330 = fastF 12 x ∨ 888+330-fastF 12 x ∈ s331))) = true) := e330_0

private def e331_0 : PLift (([676,678] : List ℕ).all (fun x => decide (331 ≤ fastF 12 x ∧ (331 = fastF 12 x ∨ 888+331-fastF 12 x ∈ s332))) = true) := ⟨by decide +kernel⟩

private def e331 : PLift (s331.all (fun x => decide (331 ≤ fastF 12 x ∧ (331 = fastF 12 x ∨ 888+331-fastF 12 x ∈ s332))) = true) := e331_0

private def e332_0 : PLift (([664,695] : List ℕ).all (fun x => decide (332 ≤ fastF 12 x ∧ (332 = fastF 12 x ∨ 888+332-fastF 12 x ∈ s333))) = true) := ⟨by decide +kernel⟩

private def e332 : PLift (s332.all (fun x => decide (332 ≤ fastF 12 x ∧ (332 = fastF 12 x ∨ 888+332-fastF 12 x ∈ s333))) = true) := e332_0

private def e333_0 : PLift (([622,639] : List ℕ).all (fun x => decide (333 ≤ fastF 12 x ∧ (333 = fastF 12 x ∨ 888+333-fastF 12 x ∈ s334))) = true) := ⟨by decide +kernel⟩

private def e333 : PLift (s333.all (fun x => decide (333 ≤ fastF 12 x ∧ (333 = fastF 12 x ∨ 888+333-fastF 12 x ∈ s334))) = true) := e333_0

private def e334_0 : PLift (([650,694] : List ℕ).all (fun x => decide (334 ≤ fastF 12 x ∧ (334 = fastF 12 x ∨ 888+334-fastF 12 x ∈ s335))) = true) := ⟨by decide +kernel⟩

private def e334 : PLift (s334.all (fun x => decide (334 ≤ fastF 12 x ∧ (334 = fastF 12 x ∨ 888+334-fastF 12 x ∈ s335))) = true) := e334_0

private def e335_0 : PLift (([634,656] : List ℕ).all (fun x => decide (335 ≤ fastF 12 x ∧ (335 = fastF 12 x ∨ 888+335-fastF 12 x ∈ s336))) = true) := ⟨by decide +kernel⟩

private def e335 : PLift (s335.all (fun x => decide (335 ≤ fastF 12 x ∧ (335 = fastF 12 x ∨ 888+335-fastF 12 x ∈ s336))) = true) := e335_0

private def e336_0 : PLift (([621,725] : List ℕ).all (fun x => decide (336 ≤ fastF 12 x ∧ (336 = fastF 12 x ∨ 888+336-fastF 12 x ∈ s337))) = true) := ⟨by decide +kernel⟩

private def e336 : PLift (s336.all (fun x => decide (336 ≤ fastF 12 x ∧ (336 = fastF 12 x ∨ 888+336-fastF 12 x ∈ s337))) = true) := e336_0

private def e337_0 : PLift (([635,644] : List ℕ).all (fun x => decide (337 ≤ fastF 12 x ∧ (337 = fastF 12 x ∨ 888+337-fastF 12 x ∈ s338))) = true) := ⟨by decide +kernel⟩

private def e337 : PLift (s337.all (fun x => decide (337 ≤ fastF 12 x ∧ (337 = fastF 12 x ∨ 888+337-fastF 12 x ∈ s338))) = true) := e337_0

private def e338_0 : PLift (([668,711] : List ℕ).all (fun x => decide (338 ≤ fastF 12 x ∧ (338 = fastF 12 x ∨ 888+338-fastF 12 x ∈ s339))) = true) := ⟨by decide +kernel⟩

private def e338 : PLift (s338.all (fun x => decide (338 ≤ fastF 12 x ∧ (338 = fastF 12 x ∨ 888+338-fastF 12 x ∈ s339))) = true) := e338_0

private def e339_0 : PLift (([672,729] : List ℕ).all (fun x => decide (339 ≤ fastF 12 x ∧ (339 = fastF 12 x ∨ 888+339-fastF 12 x ∈ s340))) = true) := ⟨by decide +kernel⟩

private def e339 : PLift (s339.all (fun x => decide (339 ≤ fastF 12 x ∧ (339 = fastF 12 x ∨ 888+339-fastF 12 x ∈ s340))) = true) := e339_0

private def e340_0 : PLift (([599,717] : List ℕ).all (fun x => decide (340 ≤ fastF 12 x ∧ (340 = fastF 12 x ∨ 888+340-fastF 12 x ∈ s341))) = true) := ⟨by decide +kernel⟩

private def e340 : PLift (s340.all (fun x => decide (340 ≤ fastF 12 x ∧ (340 = fastF 12 x ∨ 888+340-fastF 12 x ∈ s341))) = true) := e340_0

private def e341_0 : PLift (([645,743] : List ℕ).all (fun x => decide (341 ≤ fastF 12 x ∧ (341 = fastF 12 x ∨ 888+341-fastF 12 x ∈ s342))) = true) := ⟨by decide +kernel⟩

private def e341 : PLift (s341.all (fun x => decide (341 ≤ fastF 12 x ∧ (341 = fastF 12 x ∨ 888+341-fastF 12 x ∈ s342))) = true) := e341_0

private def e342_0 : PLift (([704,706] : List ℕ).all (fun x => decide (342 ≤ fastF 12 x ∧ (342 = fastF 12 x ∨ 888+342-fastF 12 x ∈ s343))) = true) := ⟨by decide +kernel⟩

private def e342 : PLift (s342.all (fun x => decide (342 ≤ fastF 12 x ∧ (342 = fastF 12 x ∨ 888+342-fastF 12 x ∈ s343))) = true) := e342_0

private def e343_0 : PLift (([721,735] : List ℕ).all (fun x => decide (343 ≤ fastF 12 x ∧ (343 = fastF 12 x ∨ 888+343-fastF 12 x ∈ s344))) = true) := ⟨by decide +kernel⟩

private def e343 : PLift (s343.all (fun x => decide (343 ≤ fastF 12 x ∧ (343 = fastF 12 x ∨ 888+343-fastF 12 x ∈ s344))) = true) := e343_0

private def e344_0 : PLift (([606,650] : List ℕ).all (fun x => decide (344 ≤ fastF 12 x ∧ (344 = fastF 12 x ∨ 888+344-fastF 12 x ∈ s345))) = true) := ⟨by decide +kernel⟩

private def e344 : PLift (s344.all (fun x => decide (344 ≤ fastF 12 x ∧ (344 = fastF 12 x ∨ 888+344-fastF 12 x ∈ s345))) = true) := e344_0

private def e345_0 : PLift (([644,719] : List ℕ).all (fun x => decide (345 ≤ fastF 12 x ∧ (345 = fastF 12 x ∨ 888+345-fastF 12 x ∈ s346))) = true) := ⟨by decide +kernel⟩

private def e345 : PLift (s345.all (fun x => decide (345 ≤ fastF 12 x ∧ (345 = fastF 12 x ∨ 888+345-fastF 12 x ∈ s346))) = true) := e345_0

private def e346_0 : PLift (([667,676] : List ℕ).all (fun x => decide (346 ≤ fastF 12 x ∧ (346 = fastF 12 x ∨ 888+346-fastF 12 x ∈ s347))) = true) := ⟨by decide +kernel⟩

private def e346 : PLift (s346.all (fun x => decide (346 ≤ fastF 12 x ∧ (346 = fastF 12 x ∨ 888+346-fastF 12 x ∈ s347))) = true) := e346_0

private def e347_0 : PLift (([710,752] : List ℕ).all (fun x => decide (347 ≤ fastF 12 x ∧ (347 = fastF 12 x ∨ 888+347-fastF 12 x ∈ s348))) = true) := ⟨by decide +kernel⟩

private def e347 : PLift (s347.all (fun x => decide (347 ≤ fastF 12 x ∧ (347 = fastF 12 x ∨ 888+347-fastF 12 x ∈ s348))) = true) := e347_0

private def e348_0 : PLift (([670,697] : List ℕ).all (fun x => decide (348 ≤ fastF 12 x ∧ (348 = fastF 12 x ∨ 888+348-fastF 12 x ∈ s349))) = true) := ⟨by decide +kernel⟩

private def e348 : PLift (s348.all (fun x => decide (348 ≤ fastF 12 x ∧ (348 = fastF 12 x ∨ 888+348-fastF 12 x ∈ s349))) = true) := e348_0

private def e349_0 : PLift (([640,725] : List ℕ).all (fun x => decide (349 ≤ fastF 12 x ∧ (349 = fastF 12 x ∨ 888+349-fastF 12 x ∈ s350))) = true) := ⟨by decide +kernel⟩

private def e349 : PLift (s349.all (fun x => decide (349 ≤ fastF 12 x ∧ (349 = fastF 12 x ∨ 888+349-fastF 12 x ∈ s350))) = true) := e349_0

private def e350_0 : PLift (([657,726] : List ℕ).all (fun x => decide (350 ≤ fastF 12 x ∧ (350 = fastF 12 x ∨ 888+350-fastF 12 x ∈ s351))) = true) := ⟨by decide +kernel⟩

private def e350 : PLift (s350.all (fun x => decide (350 ≤ fastF 12 x ∧ (350 = fastF 12 x ∨ 888+350-fastF 12 x ∈ s351))) = true) := e350_0

private def e351_0 : PLift (([642,654] : List ℕ).all (fun x => decide (351 ≤ fastF 12 x ∧ (351 = fastF 12 x ∨ 888+351-fastF 12 x ∈ s352))) = true) := ⟨by decide +kernel⟩

private def e351 : PLift (s351.all (fun x => decide (351 ≤ fastF 12 x ∧ (351 = fastF 12 x ∨ 888+351-fastF 12 x ∈ s352))) = true) := e351_0

private def e352_0 : PLift (([670,697] : List ℕ).all (fun x => decide (352 ≤ fastF 12 x ∧ (352 = fastF 12 x ∨ 888+352-fastF 12 x ∈ s353))) = true) := ⟨by decide +kernel⟩

private def e352 : PLift (s352.all (fun x => decide (352 ≤ fastF 12 x ∧ (352 = fastF 12 x ∨ 888+352-fastF 12 x ∈ s353))) = true) := e352_0

private def e353_0 : PLift (([644,729] : List ℕ).all (fun x => decide (353 ≤ fastF 12 x ∧ (353 = fastF 12 x ∨ 888+353-fastF 12 x ∈ s354))) = true) := ⟨by decide +kernel⟩

private def e353 : PLift (s353.all (fun x => decide (353 ≤ fastF 12 x ∧ (353 = fastF 12 x ∨ 888+353-fastF 12 x ∈ s354))) = true) := e353_0

private def e354_0 : PLift (([613,684] : List ℕ).all (fun x => decide (354 ≤ fastF 12 x ∧ (354 = fastF 12 x ∨ 888+354-fastF 12 x ∈ s355))) = true) := ⟨by decide +kernel⟩

private def e354 : PLift (s354.all (fun x => decide (354 ≤ fastF 12 x ∧ (354 = fastF 12 x ∨ 888+354-fastF 12 x ∈ s355))) = true) := e354_0

private def e355_0 : PLift (([674,700] : List ℕ).all (fun x => decide (355 ≤ fastF 12 x ∧ (355 = fastF 12 x ∨ 888+355-fastF 12 x ∈ s356))) = true) := ⟨by decide +kernel⟩

private def e355 : PLift (s355.all (fun x => decide (355 ≤ fastF 12 x ∧ (355 = fastF 12 x ∨ 888+355-fastF 12 x ∈ s356))) = true) := e355_0

private def e356_0 : PLift (([632,702] : List ℕ).all (fun x => decide (356 ≤ fastF 12 x ∧ (356 = fastF 12 x ∨ 888+356-fastF 12 x ∈ s357))) = true) := ⟨by decide +kernel⟩

private def e356 : PLift (s356.all (fun x => decide (356 ≤ fastF 12 x ∧ (356 = fastF 12 x ∨ 888+356-fastF 12 x ∈ s357))) = true) := e356_0

private def e357_0 : PLift (([664,760] : List ℕ).all (fun x => decide (357 ≤ fastF 12 x ∧ (357 = fastF 12 x ∨ 888+357-fastF 12 x ∈ s358))) = true) := ⟨by decide +kernel⟩

private def e357 : PLift (s357.all (fun x => decide (357 ≤ fastF 12 x ∧ (357 = fastF 12 x ∨ 888+357-fastF 12 x ∈ s358))) = true) := e357_0

private def e358_0 : PLift (([635,647] : List ℕ).all (fun x => decide (358 ≤ fastF 12 x ∧ (358 = fastF 12 x ∨ 888+358-fastF 12 x ∈ s359))) = true) := ⟨by decide +kernel⟩

private def e358 : PLift (s358.all (fun x => decide (358 ≤ fastF 12 x ∧ (358 = fastF 12 x ∨ 888+358-fastF 12 x ∈ s359))) = true) := e358_0

private def e359_0 : PLift (([690,732] : List ℕ).all (fun x => decide (359 ≤ fastF 12 x ∧ (359 = fastF 12 x ∨ 888+359-fastF 12 x ∈ s360))) = true) := ⟨by decide +kernel⟩

private def e359 : PLift (s359.all (fun x => decide (359 ≤ fastF 12 x ∧ (359 = fastF 12 x ∨ 888+359-fastF 12 x ∈ s360))) = true) := e359_0

private def e360_0 : PLift (([653,665] : List ℕ).all (fun x => decide (360 ≤ fastF 12 x ∧ (360 = fastF 12 x ∨ 888+360-fastF 12 x ∈ s361))) = true) := ⟨by decide +kernel⟩

private def e360 : PLift (s360.all (fun x => decide (360 ≤ fastF 12 x ∧ (360 = fastF 12 x ∨ 888+360-fastF 12 x ∈ s361))) = true) := e360_0

private def e361_0 : PLift (([634,678] : List ℕ).all (fun x => decide (361 ≤ fastF 12 x ∧ (361 = fastF 12 x ∨ 888+361-fastF 12 x ∈ s362))) = true) := ⟨by decide +kernel⟩

private def e361 : PLift (s361.all (fun x => decide (361 ≤ fastF 12 x ∧ (361 = fastF 12 x ∨ 888+361-fastF 12 x ∈ s362))) = true) := e361_0

private def e362_0 : PLift (([694,751] : List ℕ).all (fun x => decide (362 ≤ fastF 12 x ∧ (362 = fastF 12 x ∨ 888+362-fastF 12 x ∈ s363))) = true) := ⟨by decide +kernel⟩

private def e362 : PLift (s362.all (fun x => decide (362 ≤ fastF 12 x ∧ (362 = fastF 12 x ∨ 888+362-fastF 12 x ∈ s363))) = true) := e362_0

private def e363_0 : PLift (([684,700] : List ℕ).all (fun x => decide (363 ≤ fastF 12 x ∧ (363 = fastF 12 x ∨ 888+363-fastF 12 x ∈ s364))) = true) := ⟨by decide +kernel⟩

private def e363 : PLift (s363.all (fun x => decide (363 ≤ fastF 12 x ∧ (363 = fastF 12 x ∨ 888+363-fastF 12 x ∈ s364))) = true) := e363_0

private def e364_0 : PLift (([640,683] : List ℕ).all (fun x => decide (364 ≤ fastF 12 x ∧ (364 = fastF 12 x ∨ 888+364-fastF 12 x ∈ s365))) = true) := ⟨by decide +kernel⟩

private def e364 : PLift (s364.all (fun x => decide (364 ≤ fastF 12 x ∧ (364 = fastF 12 x ∨ 888+364-fastF 12 x ∈ s365))) = true) := e364_0

private def e365_0 : PLift (([683,741] : List ℕ).all (fun x => decide (365 ≤ fastF 12 x ∧ (365 = fastF 12 x ∨ 888+365-fastF 12 x ∈ s366))) = true) := ⟨by decide +kernel⟩

private def e365 : PLift (s365.all (fun x => decide (365 ≤ fastF 12 x ∧ (365 = fastF 12 x ∨ 888+365-fastF 12 x ∈ s366))) = true) := e365_0

private def e366_0 : PLift (([684,759] : List ℕ).all (fun x => decide (366 ≤ fastF 12 x ∧ (366 = fastF 12 x ∨ 888+366-fastF 12 x ∈ s367))) = true) := ⟨by decide +kernel⟩

private def e366 : PLift (s366.all (fun x => decide (366 ≤ fastF 12 x ∧ (366 = fastF 12 x ∨ 888+366-fastF 12 x ∈ s367))) = true) := e366_0

private def e367_0 : PLift (([660,686] : List ℕ).all (fun x => decide (367 ≤ fastF 12 x ∧ (367 = fastF 12 x ∨ 888+367-fastF 12 x ∈ s368))) = true) := ⟨by decide +kernel⟩

private def e367 : PLift (s367.all (fun x => decide (367 ≤ fastF 12 x ∧ (367 = fastF 12 x ∨ 888+367-fastF 12 x ∈ s368))) = true) := e367_0

private def e368_0 : PLift (([654,671] : List ℕ).all (fun x => decide (368 ≤ fastF 12 x ∧ (368 = fastF 12 x ∨ 888+368-fastF 12 x ∈ s369))) = true) := ⟨by decide +kernel⟩

private def e368 : PLift (s368.all (fun x => decide (368 ≤ fastF 12 x ∧ (368 = fastF 12 x ∨ 888+368-fastF 12 x ∈ s369))) = true) := e368_0

private def e369_0 : PLift (([687,729] : List ℕ).all (fun x => decide (369 ≤ fastF 12 x ∧ (369 = fastF 12 x ∨ 888+369-fastF 12 x ∈ s370))) = true) := ⟨by decide +kernel⟩

private def e369 : PLift (s369.all (fun x => decide (369 ≤ fastF 12 x ∧ (369 = fastF 12 x ∨ 888+369-fastF 12 x ∈ s370))) = true) := e369_0

private def e370_0 : PLift (([629,705] : List ℕ).all (fun x => decide (370 ≤ fastF 12 x ∧ (370 = fastF 12 x ∨ 888+370-fastF 12 x ∈ s371))) = true) := ⟨by decide +kernel⟩

private def e370 : PLift (s370.all (fun x => decide (370 ≤ fastF 12 x ∧ (370 = fastF 12 x ∨ 888+370-fastF 12 x ∈ s371))) = true) := e370_0

private def e371_0 : PLift (([673,748] : List ℕ).all (fun x => decide (371 ≤ fastF 12 x ∧ (371 = fastF 12 x ∨ 888+371-fastF 12 x ∈ s372))) = true) := ⟨by decide +kernel⟩

private def e371 : PLift (s371.all (fun x => decide (371 ≤ fastF 12 x ∧ (371 = fastF 12 x ∨ 888+371-fastF 12 x ∈ s372))) = true) := e371_0

private def e372_0 : PLift (([708,734] : List ℕ).all (fun x => decide (372 ≤ fastF 12 x ∧ (372 = fastF 12 x ∨ 888+372-fastF 12 x ∈ s373))) = true) := ⟨by decide +kernel⟩

private def e372 : PLift (s372.all (fun x => decide (372 ≤ fastF 12 x ∧ (372 = fastF 12 x ∨ 888+372-fastF 12 x ∈ s373))) = true) := e372_0

private def e373_0 : PLift (([651,720] : List ℕ).all (fun x => decide (373 ≤ fastF 12 x ∧ (373 = fastF 12 x ∨ 888+373-fastF 12 x ∈ s374))) = true) := ⟨by decide +kernel⟩

private def e373 : PLift (s373.all (fun x => decide (373 ≤ fastF 12 x ∧ (373 = fastF 12 x ∨ 888+373-fastF 12 x ∈ s374))) = true) := e373_0

private def e374_0 : PLift (([679,722] : List ℕ).all (fun x => decide (374 ≤ fastF 12 x ∧ (374 = fastF 12 x ∨ 888+374-fastF 12 x ∈ s375))) = true) := ⟨by decide +kernel⟩

private def e374 : PLift (s374.all (fun x => decide (374 ≤ fastF 12 x ∧ (374 = fastF 12 x ∨ 888+374-fastF 12 x ∈ s375))) = true) := e374_0

private def e375_0 : PLift (([665,708] : List ℕ).all (fun x => decide (375 ≤ fastF 12 x ∧ (375 = fastF 12 x ∨ 888+375-fastF 12 x ∈ s376))) = true) := ⟨by decide +kernel⟩

private def e375 : PLift (s375.all (fun x => decide (375 ≤ fastF 12 x ∧ (375 = fastF 12 x ∨ 888+375-fastF 12 x ∈ s376))) = true) := e375_0

private def e376_0 : PLift (([649,723] : List ℕ).all (fun x => decide (376 ≤ fastF 12 x ∧ (376 = fastF 12 x ∨ 888+376-fastF 12 x ∈ s377))) = true) := ⟨by decide +kernel⟩

private def e376 : PLift (s376.all (fun x => decide (376 ≤ fastF 12 x ∧ (376 = fastF 12 x ∨ 888+376-fastF 12 x ∈ s377))) = true) := e376_0

private def e377_0 : PLift (([650,693] : List ℕ).all (fun x => decide (377 ≤ fastF 12 x ∧ (377 = fastF 12 x ∨ 888+377-fastF 12 x ∈ s378))) = true) := ⟨by decide +kernel⟩

private def e377 : PLift (s377.all (fun x => decide (377 ≤ fastF 12 x ∧ (377 = fastF 12 x ∨ 888+377-fastF 12 x ∈ s378))) = true) := e377_0

private def e378_0 : PLift (([668,677] : List ℕ).all (fun x => decide (378 ≤ fastF 12 x ∧ (378 = fastF 12 x ∨ 888+378-fastF 12 x ∈ s379))) = true) := ⟨by decide +kernel⟩

private def e378 : PLift (s378.all (fun x => decide (378 ≤ fastF 12 x ∧ (378 = fastF 12 x ∨ 888+378-fastF 12 x ∈ s379))) = true) := e378_0

private def e379_0 : PLift (([727,769] : List ℕ).all (fun x => decide (379 ≤ fastF 12 x ∧ (379 = fastF 12 x ∨ 888+379-fastF 12 x ∈ s380))) = true) := ⟨by decide +kernel⟩

private def e379 : PLift (s379.all (fun x => decide (379 ≤ fastF 12 x ∧ (379 = fastF 12 x ∨ 888+379-fastF 12 x ∈ s380))) = true) := e379_0

private def e380_0 : PLift (([672,675] : List ℕ).all (fun x => decide (380 ≤ fastF 12 x ∧ (380 = fastF 12 x ∨ 888+380-fastF 12 x ∈ s381))) = true) := ⟨by decide +kernel⟩

private def e380 : PLift (s380.all (fun x => decide (380 ≤ fastF 12 x ∧ (380 = fastF 12 x ∨ 888+380-fastF 12 x ∈ s381))) = true) := e380_0

private def e381_0 : PLift (([728,758] : List ℕ).all (fun x => decide (381 ≤ fastF 12 x ∧ (381 = fastF 12 x ∨ 888+381-fastF 12 x ∈ s382))) = true) := ⟨by decide +kernel⟩

private def e381 : PLift (s381.all (fun x => decide (381 ≤ fastF 12 x ∧ (381 = fastF 12 x ∨ 888+381-fastF 12 x ∈ s382))) = true) := e381_0

private def e382_0 : PLift (([658,674] : List ℕ).all (fun x => decide (382 ≤ fastF 12 x ∧ (382 = fastF 12 x ∨ 888+382-fastF 12 x ∈ s383))) = true) := ⟨by decide +kernel⟩

private def e382 : PLift (s382.all (fun x => decide (382 ≤ fastF 12 x ∧ (382 = fastF 12 x ∨ 888+382-fastF 12 x ∈ s383))) = true) := e382_0

private def e383_0 : PLift (([717,729] : List ℕ).all (fun x => decide (383 ≤ fastF 12 x ∧ (383 = fastF 12 x ∨ 888+383-fastF 12 x ∈ s384))) = true) := ⟨by decide +kernel⟩

private def e383 : PLift (s383.all (fun x => decide (383 ≤ fastF 12 x ∧ (383 = fastF 12 x ∨ 888+383-fastF 12 x ∈ s384))) = true) := e383_0

private def e384_0 : PLift (([643,688] : List ℕ).all (fun x => decide (384 ≤ fastF 12 x ∧ (384 = fastF 12 x ∨ 888+384-fastF 12 x ∈ s385))) = true) := ⟨by decide +kernel⟩

private def e384 : PLift (s384.all (fun x => decide (384 ≤ fastF 12 x ∧ (384 = fastF 12 x ∨ 888+384-fastF 12 x ∈ s385))) = true) := e384_0

private def e385_0 : PLift (([705,731] : List ℕ).all (fun x => decide (385 ≤ fastF 12 x ∧ (385 = fastF 12 x ∨ 888+385-fastF 12 x ∈ s386))) = true) := ⟨by decide +kernel⟩

private def e385 : PLift (s385.all (fun x => decide (385 ≤ fastF 12 x ∧ (385 = fastF 12 x ∨ 888+385-fastF 12 x ∈ s386))) = true) := e385_0

private def e386_0 : PLift (([694,763] : List ℕ).all (fun x => decide (386 ≤ fastF 12 x ∧ (386 = fastF 12 x ∨ 888+386-fastF 12 x ∈ s387))) = true) := ⟨by decide +kernel⟩

private def e386 : PLift (s386.all (fun x => decide (386 ≤ fastF 12 x ∧ (386 = fastF 12 x ∨ 888+386-fastF 12 x ∈ s387))) = true) := e386_0

private def e387_0 : PLift (([681,708] : List ℕ).all (fun x => decide (387 ≤ fastF 12 x ∧ (387 = fastF 12 x ∨ 888+387-fastF 12 x ∈ s388))) = true) := ⟨by decide +kernel⟩

private def e387 : PLift (s387.all (fun x => decide (387 ≤ fastF 12 x ∧ (387 = fastF 12 x ∨ 888+387-fastF 12 x ∈ s388))) = true) := e387_0

private def e388_0 : PLift (([735,737] : List ℕ).all (fun x => decide (388 ≤ fastF 12 x ∧ (388 = fastF 12 x ∨ 888+388-fastF 12 x ∈ s389))) = true) := ⟨by decide +kernel⟩

private def e388 : PLift (s388.all (fun x => decide (388 ≤ fastF 12 x ∧ (388 = fastF 12 x ∨ 888+388-fastF 12 x ∈ s389))) = true) := e388_0

private def e389_0 : PLift (([651,652] : List ℕ).all (fun x => decide (389 ≤ fastF 12 x ∧ (389 = fastF 12 x ∨ 888+389-fastF 12 x ∈ s390))) = true) := ⟨by decide +kernel⟩

private def e389 : PLift (s389.all (fun x => decide (389 ≤ fastF 12 x ∧ (389 = fastF 12 x ∨ 888+389-fastF 12 x ∈ s390))) = true) := e389_0

private def e390_0 : PLift (([723,738] : List ℕ).all (fun x => decide (390 ≤ fastF 12 x ∧ (390 = fastF 12 x ∨ 888+390-fastF 12 x ∈ s391))) = true) := ⟨by decide +kernel⟩

private def e390 : PLift (s390.all (fun x => decide (390 ≤ fastF 12 x ∧ (390 = fastF 12 x ∨ 888+390-fastF 12 x ∈ s391))) = true) := e390_0

private def e391_0 : PLift (([638,664] : List ℕ).all (fun x => decide (391 ≤ fastF 12 x ∧ (391 = fastF 12 x ∨ 888+391-fastF 12 x ∈ s392))) = true) := ⟨by decide +kernel⟩

private def e391 : PLift (s391.all (fun x => decide (391 ≤ fastF 12 x ∧ (391 = fastF 12 x ∨ 888+391-fastF 12 x ∈ s392))) = true) := e391_0

private def e392_0 : PLift (([681,751] : List ℕ).all (fun x => decide (392 ≤ fastF 12 x ∧ (392 = fastF 12 x ∨ 888+392-fastF 12 x ∈ s393))) = true) := ⟨by decide +kernel⟩

private def e392 : PLift (s392.all (fun x => decide (392 ≤ fastF 12 x ∧ (392 = fastF 12 x ∨ 888+392-fastF 12 x ∈ s393))) = true) := e392_0

private def e393_0 : PLift (([730,742] : List ℕ).all (fun x => decide (393 ≤ fastF 12 x ∧ (393 = fastF 12 x ∨ 888+393-fastF 12 x ∈ s394))) = true) := ⟨by decide +kernel⟩

private def e393 : PLift (s393.all (fun x => decide (393 ≤ fastF 12 x ∧ (393 = fastF 12 x ∨ 888+393-fastF 12 x ∈ s394))) = true) := e393_0

private def e394_0 : PLift (([671,773] : List ℕ).all (fun x => decide (394 ≤ fastF 12 x ∧ (394 = fastF 12 x ∨ 888+394-fastF 12 x ∈ s395))) = true) := ⟨by decide +kernel⟩

private def e394 : PLift (s394.all (fun x => decide (394 ≤ fastF 12 x ∧ (394 = fastF 12 x ∨ 888+394-fastF 12 x ∈ s395))) = true) := e394_0

private def e395_0 : PLift (([644,755] : List ℕ).all (fun x => decide (395 ≤ fastF 12 x ∧ (395 = fastF 12 x ∨ 888+395-fastF 12 x ∈ s396))) = true) := ⟨by decide +kernel⟩

private def e395 : PLift (s395.all (fun x => decide (395 ≤ fastF 12 x ∧ (395 = fastF 12 x ∨ 888+395-fastF 12 x ∈ s396))) = true) := e395_0

private def e396_0 : PLift (([687,726] : List ℕ).all (fun x => decide (396 ≤ fastF 12 x ∧ (396 = fastF 12 x ∨ 888+396-fastF 12 x ∈ s397))) = true) := ⟨by decide +kernel⟩

private def e396 : PLift (s396.all (fun x => decide (396 ≤ fastF 12 x ∧ (396 = fastF 12 x ∨ 888+396-fastF 12 x ∈ s397))) = true) := e396_0

private def e397_0 : PLift (([688,732] : List ℕ).all (fun x => decide (397 ≤ fastF 12 x ∧ (397 = fastF 12 x ∨ 888+397-fastF 12 x ∈ s398))) = true) := ⟨by decide +kernel⟩

private def e397 : PLift (s397.all (fun x => decide (397 ≤ fastF 12 x ∧ (397 = fastF 12 x ∨ 888+397-fastF 12 x ∈ s398))) = true) := e397_0

private def e398_0 : PLift (([691,718] : List ℕ).all (fun x => decide (398 ≤ fastF 12 x ∧ (398 = fastF 12 x ∨ 888+398-fastF 12 x ∈ s399))) = true) := ⟨by decide +kernel⟩

private def e398 : PLift (s398.all (fun x => decide (398 ≤ fastF 12 x ∧ (398 = fastF 12 x ∨ 888+398-fastF 12 x ∈ s399))) = true) := e398_0

private def e399_0 : PLift (([688,735] : List ℕ).all (fun x => decide (399 ≤ fastF 12 x ∧ (399 = fastF 12 x ∨ 888+399-fastF 12 x ∈ s400))) = true) := ⟨by decide +kernel⟩

private def e399 : PLift (s399.all (fun x => decide (399 ≤ fastF 12 x ∧ (399 = fastF 12 x ∨ 888+399-fastF 12 x ∈ s400))) = true) := e399_0

private def e400_0 : PLift (([662,720] : List ℕ).all (fun x => decide (400 ≤ fastF 12 x ∧ (400 = fastF 12 x ∨ 888+400-fastF 12 x ∈ s401))) = true) := ⟨by decide +kernel⟩

private def e400 : PLift (s400.all (fun x => decide (400 ≤ fastF 12 x ∧ (400 = fastF 12 x ∨ 888+400-fastF 12 x ∈ s401))) = true) := e400_0

private def e401_0 : PLift (([689,706] : List ℕ).all (fun x => decide (401 ≤ fastF 12 x ∧ (401 = fastF 12 x ∨ 888+401-fastF 12 x ∈ s402))) = true) := ⟨by decide +kernel⟩

private def e401 : PLift (s401.all (fun x => decide (401 ≤ fastF 12 x ∧ (401 = fastF 12 x ∨ 888+401-fastF 12 x ∈ s402))) = true) := e401_0

private def e402_0 : PLift (([706,780] : List ℕ).all (fun x => decide (402 ≤ fastF 12 x ∧ (402 = fastF 12 x ∨ 888+402-fastF 12 x ∈ s403))) = true) := ⟨by decide +kernel⟩

private def e402 : PLift (s402.all (fun x => decide (402 ≤ fastF 12 x ∧ (402 = fastF 12 x ∨ 888+402-fastF 12 x ∈ s403))) = true) := e402_0

private def e403_0 : PLift (([781,783] : List ℕ).all (fun x => decide (403 ≤ fastF 12 x ∧ (403 = fastF 12 x ∨ 888+403-fastF 12 x ∈ s404))) = true) := ⟨by decide +kernel⟩

private def e403 : PLift (s403.all (fun x => decide (403 ≤ fastF 12 x ∧ (403 = fastF 12 x ∨ 888+403-fastF 12 x ∈ s404))) = true) := e403_0

private def e404_0 : PLift (([756,770] : List ℕ).all (fun x => decide (404 ≤ fastF 12 x ∧ (404 = fastF 12 x ∨ 888+404-fastF 12 x ∈ s405))) = true) := ⟨by decide +kernel⟩

private def e404 : PLift (s404.all (fun x => decide (404 ≤ fastF 12 x ∧ (404 = fastF 12 x ∨ 888+404-fastF 12 x ∈ s405))) = true) := e404_0

private def e405_0 : PLift (([685,728] : List ℕ).all (fun x => decide (405 ≤ fastF 12 x ∧ (405 = fastF 12 x ∨ 888+405-fastF 12 x ∈ s406))) = true) := ⟨by decide +kernel⟩

private def e405 : PLift (s405.all (fun x => decide (405 ≤ fastF 12 x ∧ (405 = fastF 12 x ∨ 888+405-fastF 12 x ∈ s406))) = true) := e405_0

private def e406_0 : PLift (([682,709] : List ℕ).all (fun x => decide (406 ≤ fastF 12 x ∧ (406 = fastF 12 x ∨ 888+406-fastF 12 x ∈ s407))) = true) := ⟨by decide +kernel⟩

private def e406 : PLift (s406.all (fun x => decide (406 ≤ fastF 12 x ∧ (406 = fastF 12 x ∨ 888+406-fastF 12 x ∈ s407))) = true) := e406_0

private def e407_0 : PLift (([741,771] : List ℕ).all (fun x => decide (407 ≤ fastF 12 x ∧ (407 = fastF 12 x ∨ 888+407-fastF 12 x ∈ s408))) = true) := ⟨by decide +kernel⟩

private def e407 : PLift (s407.all (fun x => decide (407 ≤ fastF 12 x ∧ (407 = fastF 12 x ∨ 888+407-fastF 12 x ∈ s408))) = true) := e407_0

private def e408_0 : PLift (([672,801] : List ℕ).all (fun x => decide (408 ≤ fastF 12 x ∧ (408 = fastF 12 x ∨ 888+408-fastF 12 x ∈ s409))) = true) := ⟨by decide +kernel⟩

private def e408 : PLift (s408.all (fun x => decide (408 ≤ fastF 12 x ∧ (408 = fastF 12 x ∨ 888+408-fastF 12 x ∈ s409))) = true) := e408_0

private def e409_0 : PLift (([705,786] : List ℕ).all (fun x => decide (409 ≤ fastF 12 x ∧ (409 = fastF 12 x ∨ 888+409-fastF 12 x ∈ s410))) = true) := ⟨by decide +kernel⟩

private def e409 : PLift (s409.all (fun x => decide (409 ≤ fastF 12 x ∧ (409 = fastF 12 x ∨ 888+409-fastF 12 x ∈ s410))) = true) := e409_0

private def e410_0 : PLift (([748,787] : List ℕ).all (fun x => decide (410 ≤ fastF 12 x ∧ (410 = fastF 12 x ∨ 888+410-fastF 12 x ∈ s411))) = true) := ⟨by decide +kernel⟩

private def e410 : PLift (s410.all (fun x => decide (410 ≤ fastF 12 x ∧ (410 = fastF 12 x ∨ 888+410-fastF 12 x ∈ s411))) = true) := e410_0

private def e411_0 : PLift (([734,747] : List ℕ).all (fun x => decide (411 ≤ fastF 12 x ∧ (411 = fastF 12 x ∨ 888+411-fastF 12 x ∈ s412))) = true) := ⟨by decide +kernel⟩

private def e411 : PLift (s411.all (fun x => decide (411 ≤ fastF 12 x ∧ (411 = fastF 12 x ∨ 888+411-fastF 12 x ∈ s412))) = true) := e411_0

private def e412_0 : PLift (([690,763] : List ℕ).all (fun x => decide (412 ≤ fastF 12 x ∧ (412 = fastF 12 x ∨ 888+412-fastF 12 x ∈ s413))) = true) := ⟨by decide +kernel⟩

private def e412 : PLift (s412.all (fun x => decide (412 ≤ fastF 12 x ∧ (412 = fastF 12 x ∨ 888+412-fastF 12 x ∈ s413))) = true) := e412_0

private def e413_0 : PLift (([707,718] : List ℕ).all (fun x => decide (413 ≤ fastF 12 x ∧ (413 = fastF 12 x ∨ 888+413-fastF 12 x ∈ s414))) = true) := ⟨by decide +kernel⟩

private def e413 : PLift (s413.all (fun x => decide (413 ≤ fastF 12 x ∧ (413 = fastF 12 x ∨ 888+413-fastF 12 x ∈ s414))) = true) := e413_0

private def e414_0 : PLift (([750,777] : List ℕ).all (fun x => decide (414 ≤ fastF 12 x ∧ (414 = fastF 12 x ∨ 888+414-fastF 12 x ∈ s415))) = true) := ⟨by decide +kernel⟩

private def e414 : PLift (s414.all (fun x => decide (414 ≤ fastF 12 x ∧ (414 = fastF 12 x ∨ 888+414-fastF 12 x ∈ s415))) = true) := e414_0

private def e415_0 : PLift (([696,736] : List ℕ).all (fun x => decide (415 ≤ fastF 12 x ∧ (415 = fastF 12 x ∨ 888+415-fastF 12 x ∈ s416))) = true) := ⟨by decide +kernel⟩

private def e415 : PLift (s415.all (fun x => decide (415 ≤ fastF 12 x ∧ (415 = fastF 12 x ∨ 888+415-fastF 12 x ∈ s416))) = true) := e415_0

private def e416_0 : PLift (([661,706] : List ℕ).all (fun x => decide (416 ≤ fastF 12 x ∧ (416 = fastF 12 x ∨ 888+416-fastF 12 x ∈ s417))) = true) := ⟨by decide +kernel⟩

private def e416 : PLift (s416.all (fun x => decide (416 ≤ fastF 12 x ∧ (416 = fastF 12 x ∨ 888+416-fastF 12 x ∈ s417))) = true) := e416_0

private def e417_0 : PLift (([721,795] : List ℕ).all (fun x => decide (417 ≤ fastF 12 x ∧ (417 = fastF 12 x ∨ 888+417-fastF 12 x ∈ s418))) = true) := ⟨by decide +kernel⟩

private def e417 : PLift (s417.all (fun x => decide (417 ≤ fastF 12 x ∧ (417 = fastF 12 x ∨ 888+417-fastF 12 x ∈ s418))) = true) := e417_0

private def e418_0 : PLift (([724,728] : List ℕ).all (fun x => decide (418 ≤ fastF 12 x ∧ (418 = fastF 12 x ∨ 888+418-fastF 12 x ∈ s419))) = true) := ⟨by decide +kernel⟩

private def e418 : PLift (s418.all (fun x => decide (418 ≤ fastF 12 x ∧ (418 = fastF 12 x ∨ 888+418-fastF 12 x ∈ s419))) = true) := e418_0

private def e419_0 : PLift (([695,741] : List ℕ).all (fun x => decide (419 ≤ fastF 12 x ∧ (419 = fastF 12 x ∨ 888+419-fastF 12 x ∈ s420))) = true) := ⟨by decide +kernel⟩

private def e419 : PLift (s419.all (fun x => decide (419 ≤ fastF 12 x ∧ (419 = fastF 12 x ∨ 888+419-fastF 12 x ∈ s420))) = true) := e419_0

private def e420_0 : PLift (([726,813] : List ℕ).all (fun x => decide (420 ≤ fastF 12 x ∧ (420 = fastF 12 x ∨ 888+420-fastF 12 x ∈ s421))) = true) := ⟨by decide +kernel⟩

private def e420 : PLift (s420.all (fun x => decide (420 ≤ fastF 12 x ∧ (420 = fastF 12 x ∨ 888+420-fastF 12 x ∈ s421))) = true) := e420_0

private def e421_0 : PLift (([640,712] : List ℕ).all (fun x => decide (421 ≤ fastF 12 x ∧ (421 = fastF 12 x ∨ 888+421-fastF 12 x ∈ s422))) = true) := ⟨by decide +kernel⟩

private def e421 : PLift (s421.all (fun x => decide (421 ≤ fastF 12 x ∧ (421 = fastF 12 x ∨ 888+421-fastF 12 x ∈ s422))) = true) := e421_0

private def e422_0 : PLift (([756,798] : List ℕ).all (fun x => decide (422 ≤ fastF 12 x ∧ (422 = fastF 12 x ∨ 888+422-fastF 12 x ∈ s423))) = true) := ⟨by decide +kernel⟩

private def e422 : PLift (s422.all (fun x => decide (422 ≤ fastF 12 x ∧ (422 = fastF 12 x ∨ 888+422-fastF 12 x ∈ s423))) = true) := e422_0

private def e423_0 : PLift (([703,746] : List ℕ).all (fun x => decide (423 ≤ fastF 12 x ∧ (423 = fastF 12 x ∨ 888+423-fastF 12 x ∈ s424))) = true) := ⟨by decide +kernel⟩

private def e423 : PLift (s423.all (fun x => decide (423 ≤ fastF 12 x ∧ (423 = fastF 12 x ∨ 888+423-fastF 12 x ∈ s424))) = true) := e423_0

private def e424_0 : PLift (([758,830] : List ℕ).all (fun x => decide (424 ≤ fastF 12 x ∧ (424 = fastF 12 x ∨ 888+424-fastF 12 x ∈ s425))) = true) := ⟨by decide +kernel⟩

private def e424 : PLift (s424.all (fun x => decide (424 ≤ fastF 12 x ∧ (424 = fastF 12 x ∨ 888+424-fastF 12 x ∈ s425))) = true) := e424_0

private def e425_0 : PLift (([717,736] : List ℕ).all (fun x => decide (425 ≤ fastF 12 x ∧ (425 = fastF 12 x ∨ 888+425-fastF 12 x ∈ s426))) = true) := ⟨by decide +kernel⟩

private def e425 : PLift (s425.all (fun x => decide (425 ≤ fastF 12 x ∧ (425 = fastF 12 x ∨ 888+425-fastF 12 x ∈ s426))) = true) := e425_0

private def e426_0 : PLift (([671,730] : List ℕ).all (fun x => decide (426 ≤ fastF 12 x ∧ (426 = fastF 12 x ∨ 888+426-fastF 12 x ∈ s427))) = true) := ⟨by decide +kernel⟩

private def e426 : PLift (s426.all (fun x => decide (426 ≤ fastF 12 x ∧ (426 = fastF 12 x ∨ 888+426-fastF 12 x ∈ s427))) = true) := e426_0

private def e427_0 : PLift (([704,787] : List ℕ).all (fun x => decide (427 ≤ fastF 12 x ∧ (427 = fastF 12 x ∨ 888+427-fastF 12 x ∈ s428))) = true) := ⟨by decide +kernel⟩

private def e427 : PLift (s427.all (fun x => decide (427 ≤ fastF 12 x ∧ (427 = fastF 12 x ∨ 888+427-fastF 12 x ∈ s428))) = true) := e427_0

private def e428_0 : PLift (([751,820] : List ℕ).all (fun x => decide (428 ≤ fastF 12 x ∧ (428 = fastF 12 x ∨ 888+428-fastF 12 x ∈ s429))) = true) := ⟨by decide +kernel⟩

private def e428 : PLift (s428.all (fun x => decide (428 ≤ fastF 12 x ∧ (428 = fastF 12 x ∨ 888+428-fastF 12 x ∈ s429))) = true) := e428_0

private def e429_0 : PLift (([766,796] : List ℕ).all (fun x => decide (429 ≤ fastF 12 x ∧ (429 = fastF 12 x ∨ 888+429-fastF 12 x ∈ s430))) = true) := ⟨by decide +kernel⟩

private def e429 : PLift (s429.all (fun x => decide (429 ≤ fastF 12 x ∧ (429 = fastF 12 x ∨ 888+429-fastF 12 x ∈ s430))) = true) := e429_0

private def e430_0 : PLift (([693,725] : List ℕ).all (fun x => decide (430 ≤ fastF 12 x ∧ (430 = fastF 12 x ∨ 888+430-fastF 12 x ∈ s431))) = true) := ⟨by decide +kernel⟩

private def e430 : PLift (s430.all (fun x => decide (430 ≤ fastF 12 x ∧ (430 = fastF 12 x ∨ 888+430-fastF 12 x ∈ s431))) = true) := e430_0

private def e431_0 : PLift (([721,738] : List ℕ).all (fun x => decide (431 ≤ fastF 12 x ∧ (431 = fastF 12 x ∨ 888+431-fastF 12 x ∈ s432))) = true) := ⟨by decide +kernel⟩

private def e431 : PLift (s431.all (fun x => decide (431 ≤ fastF 12 x ∧ (431 = fastF 12 x ∨ 888+431-fastF 12 x ∈ s432))) = true) := e431_0

private def e432_0 : PLift (([679,738] : List ℕ).all (fun x => decide (432 ≤ fastF 12 x ∧ (432 = fastF 12 x ∨ 888+432-fastF 12 x ∈ s433))) = true) := ⟨by decide +kernel⟩

private def e432 : PLift (s432.all (fun x => decide (432 ≤ fastF 12 x ∧ (432 = fastF 12 x ∨ 888+432-fastF 12 x ∈ s433))) = true) := e432_0

private def e433_0 : PLift (([680,766] : List ℕ).all (fun x => decide (433 ≤ fastF 12 x ∧ (433 = fastF 12 x ∨ 888+433-fastF 12 x ∈ s434))) = true) := ⟨by decide +kernel⟩

private def e433 : PLift (s433.all (fun x => decide (433 ≤ fastF 12 x ∧ (433 = fastF 12 x ∨ 888+433-fastF 12 x ∈ s434))) = true) := e433_0

private def e434_0 : PLift (([697,751] : List ℕ).all (fun x => decide (434 ≤ fastF 12 x ∧ (434 = fastF 12 x ∨ 888+434-fastF 12 x ∈ s435))) = true) := ⟨by decide +kernel⟩

private def e434 : PLift (s434.all (fun x => decide (434 ≤ fastF 12 x ∧ (434 = fastF 12 x ∨ 888+434-fastF 12 x ∈ s435))) = true) := e434_0

private def e435_0 : PLift (([726,772] : List ℕ).all (fun x => decide (435 ≤ fastF 12 x ∧ (435 = fastF 12 x ∨ 888+435-fastF 12 x ∈ s436))) = true) := ⟨by decide +kernel⟩

private def e435 : PLift (s435.all (fun x => decide (435 ≤ fastF 12 x ∧ (435 = fastF 12 x ∨ 888+435-fastF 12 x ∈ s436))) = true) := e435_0

private def e436_0 : PLift (([701,727] : List ℕ).all (fun x => decide (436 ≤ fastF 12 x ∧ (436 = fastF 12 x ∨ 888+436-fastF 12 x ∈ s437))) = true) := ⟨by decide +kernel⟩

private def e436 : PLift (s436.all (fun x => decide (436 ≤ fastF 12 x ∧ (436 = fastF 12 x ∨ 888+436-fastF 12 x ∈ s437))) = true) := e436_0

private def e437_0 : PLift (([697,729] : List ℕ).all (fun x => decide (437 ≤ fastF 12 x ∧ (437 = fastF 12 x ∨ 888+437-fastF 12 x ∈ s438))) = true) := ⟨by decide +kernel⟩

private def e437 : PLift (s437.all (fun x => decide (437 ≤ fastF 12 x ∧ (437 = fastF 12 x ∨ 888+437-fastF 12 x ∈ s438))) = true) := e437_0

private def e438_0 : PLift (([697,729] : List ℕ).all (fun x => decide (438 ≤ fastF 12 x ∧ (438 = fastF 12 x ∨ 888+438-fastF 12 x ∈ s439))) = true) := ⟨by decide +kernel⟩

private def e438 : PLift (s438.all (fun x => decide (438 ≤ fastF 12 x ∧ (438 = fastF 12 x ∨ 888+438-fastF 12 x ∈ s439))) = true) := e438_0

private def e439_0 : PLift (([698,730] : List ℕ).all (fun x => decide (439 ≤ fastF 12 x ∧ (439 = fastF 12 x ∨ 888+439-fastF 12 x ∈ s440))) = true) := ⟨by decide +kernel⟩

private def e439 : PLift (s439.all (fun x => decide (439 ≤ fastF 12 x ∧ (439 = fastF 12 x ∨ 888+439-fastF 12 x ∈ s440))) = true) := e439_0

private def e440_0 : PLift (([715,717] : List ℕ).all (fun x => decide (440 ≤ fastF 12 x ∧ (440 = fastF 12 x ∨ 888+440-fastF 12 x ∈ s441))) = true) := ⟨by decide +kernel⟩

private def e440 : PLift (s440.all (fun x => decide (440 ≤ fastF 12 x ∧ (440 = fastF 12 x ∨ 888+440-fastF 12 x ∈ s441))) = true) := e440_0

private def e441_0 : PLift (([745,760] : List ℕ).all (fun x => decide (441 ≤ fastF 12 x ∧ (441 = fastF 12 x ∨ 888+441-fastF 12 x ∈ s442))) = true) := ⟨by decide +kernel⟩

private def e441 : PLift (s441.all (fun x => decide (441 ≤ fastF 12 x ∧ (441 = fastF 12 x ∨ 888+441-fastF 12 x ∈ s442))) = true) := e441_0

private def e442_0 : PLift (([719,792] : List ℕ).all (fun x => decide (442 ≤ fastF 12 x ∧ (442 = fastF 12 x ∨ 888+442-fastF 12 x ∈ s443))) = true) := ⟨by decide +kernel⟩

private def e442 : PLift (s442.all (fun x => decide (442 ≤ fastF 12 x ∧ (442 = fastF 12 x ∨ 888+442-fastF 12 x ∈ s443))) = true) := e442_0

private def e443_0 : PLift (([736,764] : List ℕ).all (fun x => decide (443 ≤ fastF 12 x ∧ (443 = fastF 12 x ∨ 888+443-fastF 12 x ∈ s444))) = true) := ⟨by decide +kernel⟩

private def e443 : PLift (s443.all (fun x => decide (443 ≤ fastF 12 x ∧ (443 = fastF 12 x ∨ 888+443-fastF 12 x ∈ s444))) = true) := e443_0

private def e444_0 : PLift (([689,722] : List ℕ).all (fun x => decide (444 ≤ fastF 12 x ∧ (444 = fastF 12 x ∨ 888+444-fastF 12 x ∈ s445))) = true) := ⟨by decide +kernel⟩

private def e444 : PLift (s444.all (fun x => decide (444 ≤ fastF 12 x ∧ (444 = fastF 12 x ∨ 888+444-fastF 12 x ∈ s445))) = true) := e444_0

private def e445_0 : PLift (([735,749] : List ℕ).all (fun x => decide (445 ≤ fastF 12 x ∧ (445 = fastF 12 x ∨ 888+445-fastF 12 x ∈ s446))) = true) := ⟨by decide +kernel⟩

private def e445 : PLift (s445.all (fun x => decide (445 ≤ fastF 12 x ∧ (445 = fastF 12 x ∨ 888+445-fastF 12 x ∈ s446))) = true) := e445_0

private def e446_0 : PLift (([708,766] : List ℕ).all (fun x => decide (446 ≤ fastF 12 x ∧ (446 = fastF 12 x ∨ 888+446-fastF 12 x ∈ s447))) = true) := ⟨by decide +kernel⟩

private def e446 : PLift (s446.all (fun x => decide (446 ≤ fastF 12 x ∧ (446 = fastF 12 x ∨ 888+446-fastF 12 x ∈ s447))) = true) := e446_0

private def e447_0 : PLift (([710,794] : List ℕ).all (fun x => decide (447 ≤ fastF 12 x ∧ (447 = fastF 12 x ∨ 888+447-fastF 12 x ∈ s448))) = true) := ⟨by decide +kernel⟩

private def e447 : PLift (s447.all (fun x => decide (447 ≤ fastF 12 x ∧ (447 = fastF 12 x ∨ 888+447-fastF 12 x ∈ s448))) = true) := e447_0

private def e448_0 : PLift (([726,797] : List ℕ).all (fun x => decide (448 ≤ fastF 12 x ∧ (448 = fastF 12 x ∨ 888+448-fastF 12 x ∈ s449))) = true) := ⟨by decide +kernel⟩

private def e448 : PLift (s448.all (fun x => decide (448 ≤ fastF 12 x ∧ (448 = fastF 12 x ∨ 888+448-fastF 12 x ∈ s449))) = true) := e448_0

private def e449_0 : PLift (([728,740] : List ℕ).all (fun x => decide (449 ≤ fastF 12 x ∧ (449 = fastF 12 x ∨ 888+449-fastF 12 x ∈ s450))) = true) := ⟨by decide +kernel⟩

private def e449 : PLift (s449.all (fun x => decide (449 ≤ fastF 12 x ∧ (449 = fastF 12 x ∨ 888+449-fastF 12 x ∈ s450))) = true) := e449_0

private def e450_0 : PLift (([726,729] : List ℕ).all (fun x => decide (450 ≤ fastF 12 x ∧ (450 = fastF 12 x ∨ 888+450-fastF 12 x ∈ s451))) = true) := ⟨by decide +kernel⟩

private def e450 : PLift (s450.all (fun x => decide (450 ≤ fastF 12 x ∧ (450 = fastF 12 x ∨ 888+450-fastF 12 x ∈ s451))) = true) := e450_0

private def e451_0 : PLift (([710,742] : List ℕ).all (fun x => decide (451 ≤ fastF 12 x ∧ (451 = fastF 12 x ∨ 888+451-fastF 12 x ∈ s452))) = true) := ⟨by decide +kernel⟩

private def e451 : PLift (s451.all (fun x => decide (451 ≤ fastF 12 x ∧ (451 = fastF 12 x ∨ 888+451-fastF 12 x ∈ s452))) = true) := e451_0

private def e452_0 : PLift (([801,831] : List ℕ).all (fun x => decide (452 ≤ fastF 12 x ∧ (452 = fastF 12 x ∨ 888+452-fastF 12 x ∈ s453))) = true) := ⟨by decide +kernel⟩

private def e452 : PLift (s452.all (fun x => decide (452 ≤ fastF 12 x ∧ (452 = fastF 12 x ∨ 888+452-fastF 12 x ∈ s453))) = true) := e452_0

private def e453_0 : PLift (([749] : List ℕ).all (fun x => decide (453 ≤ fastF 12 x ∧ (453 = fastF 12 x ∨ 888+453-fastF 12 x ∈ s454))) = true) := ⟨by decide +kernel⟩

private def e453 : PLift (s453.all (fun x => decide (453 ≤ fastF 12 x ∧ (453 = fastF 12 x ∨ 888+453-fastF 12 x ∈ s454))) = true) := e453_0

private def e454_0 : PLift (([774] : List ℕ).all (fun x => decide (454 ≤ fastF 12 x ∧ (454 = fastF 12 x ∨ 888+454-fastF 12 x ∈ s455))) = true) := ⟨by decide +kernel⟩

private def e454 : PLift (s454.all (fun x => decide (454 ≤ fastF 12 x ∧ (454 = fastF 12 x ∨ 888+454-fastF 12 x ∈ s455))) = true) := e454_0

private def e455_0 : PLift (([687] : List ℕ).all (fun x => decide (455 ≤ fastF 12 x ∧ (455 = fastF 12 x ∨ 888+455-fastF 12 x ∈ s456))) = true) := ⟨by decide +kernel⟩

private def e455 : PLift (s455.all (fun x => decide (455 ≤ fastF 12 x ∧ (455 = fastF 12 x ∨ 888+455-fastF 12 x ∈ s456))) = true) := e455_0

private def e456_0 : PLift (([791] : List ℕ).all (fun x => decide (456 ≤ fastF 12 x ∧ (456 = fastF 12 x ∨ 888+456-fastF 12 x ∈ s457))) = true) := ⟨by decide +kernel⟩

private def e456 : PLift (s456.all (fun x => decide (456 ≤ fastF 12 x ∧ (456 = fastF 12 x ∨ 888+456-fastF 12 x ∈ s457))) = true) := e456_0

private def e457_0 : PLift (([766] : List ℕ).all (fun x => decide (457 ≤ fastF 12 x ∧ (457 = fastF 12 x ∨ 888+457-fastF 12 x ∈ s458))) = true) := ⟨by decide +kernel⟩

private def e457 : PLift (s457.all (fun x => decide (457 ≤ fastF 12 x ∧ (457 = fastF 12 x ∨ 888+457-fastF 12 x ∈ s458))) = true) := e457_0

private def e458_0 : PLift (([721] : List ℕ).all (fun x => decide (458 ≤ fastF 12 x ∧ (458 = fastF 12 x ∨ 888+458-fastF 12 x ∈ s459))) = true) := ⟨by decide +kernel⟩

private def e458 : PLift (s458.all (fun x => decide (458 ≤ fastF 12 x ∧ (458 = fastF 12 x ∨ 888+458-fastF 12 x ∈ s459))) = true) := e458_0

private def e459_0 : PLift (([765] : List ℕ).all (fun x => decide (459 ≤ fastF 12 x ∧ (459 = fastF 12 x ∨ 888+459-fastF 12 x ∈ s460))) = true) := ⟨by decide +kernel⟩

private def e459 : PLift (s459.all (fun x => decide (459 ≤ fastF 12 x ∧ (459 = fastF 12 x ∨ 888+459-fastF 12 x ∈ s460))) = true) := e459_0

private def e460_0 : PLift (([739] : List ℕ).all (fun x => decide (460 ≤ fastF 12 x ∧ (460 = fastF 12 x ∨ 888+460-fastF 12 x ∈ s461))) = true) := ⟨by decide +kernel⟩

private def e460 : PLift (s460.all (fun x => decide (460 ≤ fastF 12 x ∧ (460 = fastF 12 x ∨ 888+460-fastF 12 x ∈ s461))) = true) := e460_0

private def e461_0 : PLift (([755] : List ℕ).all (fun x => decide (461 ≤ fastF 12 x ∧ (461 = fastF 12 x ∨ 888+461-fastF 12 x ∈ s462))) = true) := ⟨by decide +kernel⟩

private def e461 : PLift (s461.all (fun x => decide (461 ≤ fastF 12 x ∧ (461 = fastF 12 x ∨ 888+461-fastF 12 x ∈ s462))) = true) := e461_0

private def e462_0 : PLift (([753] : List ℕ).all (fun x => decide (462 ≤ fastF 12 x ∧ (462 = fastF 12 x ∨ 888+462-fastF 12 x ∈ s463))) = true) := ⟨by decide +kernel⟩

private def e462 : PLift (s462.all (fun x => decide (462 ≤ fastF 12 x ∧ (462 = fastF 12 x ∨ 888+462-fastF 12 x ∈ s463))) = true) := e462_0

private def e463_0 : PLift (([769] : List ℕ).all (fun x => decide (463 ≤ fastF 12 x ∧ (463 = fastF 12 x ∨ 888+463-fastF 12 x ∈ s464))) = true) := ⟨by decide +kernel⟩

private def e463 : PLift (s463.all (fun x => decide (463 ≤ fastF 12 x ∧ (463 = fastF 12 x ∨ 888+463-fastF 12 x ∈ s464))) = true) := e463_0

private def e464_0 : PLift (([759] : List ℕ).all (fun x => decide (464 ≤ fastF 12 x ∧ (464 = fastF 12 x ∨ 888+464-fastF 12 x ∈ s465))) = true) := ⟨by decide +kernel⟩

private def e464 : PLift (s464.all (fun x => decide (464 ≤ fastF 12 x ∧ (464 = fastF 12 x ∨ 888+464-fastF 12 x ∈ s465))) = true) := e464_0

private def e465_0 : PLift (([758] : List ℕ).all (fun x => decide (465 ≤ fastF 12 x ∧ (465 = fastF 12 x ∨ 888+465-fastF 12 x ∈ s466))) = true) := ⟨by decide +kernel⟩

private def e465 : PLift (s465.all (fun x => decide (465 ≤ fastF 12 x ∧ (465 = fastF 12 x ∨ 888+465-fastF 12 x ∈ s466))) = true) := e465_0

private def e466_0 : PLift (([758] : List ℕ).all (fun x => decide (466 ≤ fastF 12 x ∧ (466 = fastF 12 x ∨ 888+466-fastF 12 x ∈ s467))) = true) := ⟨by decide +kernel⟩

private def e466 : PLift (s466.all (fun x => decide (466 ≤ fastF 12 x ∧ (466 = fastF 12 x ∨ 888+466-fastF 12 x ∈ s467))) = true) := e466_0

private def e467_0 : PLift (([759] : List ℕ).all (fun x => decide (467 ≤ fastF 12 x ∧ (467 = fastF 12 x ∨ 888+467-fastF 12 x ∈ s468))) = true) := ⟨by decide +kernel⟩

private def e467 : PLift (s467.all (fun x => decide (467 ≤ fastF 12 x ∧ (467 = fastF 12 x ∨ 888+467-fastF 12 x ∈ s468))) = true) := e467_0

private def e468_0 : PLift (([761] : List ℕ).all (fun x => decide (468 ≤ fastF 12 x ∧ (468 = fastF 12 x ∨ 888+468-fastF 12 x ∈ s469))) = true) := ⟨by decide +kernel⟩

private def e468 : PLift (s468.all (fun x => decide (468 ≤ fastF 12 x ∧ (468 = fastF 12 x ∨ 888+468-fastF 12 x ∈ s469))) = true) := e468_0

private def e469_0 : PLift (([729] : List ℕ).all (fun x => decide (469 ≤ fastF 12 x ∧ (469 = fastF 12 x ∨ 888+469-fastF 12 x ∈ s470))) = true) := ⟨by decide +kernel⟩

private def e469 : PLift (s469.all (fun x => decide (469 ≤ fastF 12 x ∧ (469 = fastF 12 x ∨ 888+469-fastF 12 x ∈ s470))) = true) := e469_0

private def e470_0 : PLift (([729] : List ℕ).all (fun x => decide (470 ≤ fastF 12 x ∧ (470 = fastF 12 x ∨ 888+470-fastF 12 x ∈ s471))) = true) := ⟨by decide +kernel⟩

private def e470 : PLift (s470.all (fun x => decide (470 ≤ fastF 12 x ∧ (470 = fastF 12 x ∨ 888+470-fastF 12 x ∈ s471))) = true) := e470_0

private def e471_0 : PLift (([730] : List ℕ).all (fun x => decide (471 ≤ fastF 12 x ∧ (471 = fastF 12 x ∨ 888+471-fastF 12 x ∈ s472))) = true) := ⟨by decide +kernel⟩

private def e471 : PLift (s471.all (fun x => decide (471 ≤ fastF 12 x ∧ (471 = fastF 12 x ∨ 888+471-fastF 12 x ∈ s472))) = true) := e471_0

private def e472_0 : PLift (([749] : List ℕ).all (fun x => decide (472 ≤ fastF 12 x ∧ (472 = fastF 12 x ∨ 888+472-fastF 12 x ∈ s473))) = true) := ⟨by decide +kernel⟩

private def e472 : PLift (s472.all (fun x => decide (472 ≤ fastF 12 x ∧ (472 = fastF 12 x ∨ 888+472-fastF 12 x ∈ s473))) = true) := e472_0

private def e473_0 : PLift (([793] : List ℕ).all (fun x => decide (473 ≤ fastF 12 x ∧ (473 = fastF 12 x ∨ 888+473-fastF 12 x ∈ s474))) = true) := ⟨by decide +kernel⟩

private def e473 : PLift (s473.all (fun x => decide (473 ≤ fastF 12 x ∧ (473 = fastF 12 x ∨ 888+473-fastF 12 x ∈ s474))) = true) := e473_0

private def e474_0 : PLift (([768] : List ℕ).all (fun x => decide (474 ≤ fastF 12 x ∧ (474 = fastF 12 x ∨ 888+474-fastF 12 x ∈ s475))) = true) := ⟨by decide +kernel⟩

private def e474 : PLift (s474.all (fun x => decide (474 ≤ fastF 12 x ∧ (474 = fastF 12 x ∨ 888+474-fastF 12 x ∈ s475))) = true) := e474_0

private def e475_0 : PLift (([739] : List ℕ).all (fun x => decide (475 ≤ fastF 12 x ∧ (475 = fastF 12 x ∨ 888+475-fastF 12 x ∈ s476))) = true) := ⟨by decide +kernel⟩

private def e475 : PLift (s475.all (fun x => decide (475 ≤ fastF 12 x ∧ (475 = fastF 12 x ∨ 888+475-fastF 12 x ∈ s476))) = true) := e475_0

private def e476_0 : PLift (([770] : List ℕ).all (fun x => decide (476 ≤ fastF 12 x ∧ (476 = fastF 12 x ∨ 888+476-fastF 12 x ∈ s477))) = true) := ⟨by decide +kernel⟩

private def e476 : PLift (s476.all (fun x => decide (476 ≤ fastF 12 x ∧ (476 = fastF 12 x ∨ 888+476-fastF 12 x ∈ s477))) = true) := e476_0

private def e477_0 : PLift (([757] : List ℕ).all (fun x => decide (477 ≤ fastF 12 x ∧ (477 = fastF 12 x ∨ 888+477-fastF 12 x ∈ s478))) = true) := ⟨by decide +kernel⟩

private def e477 : PLift (s477.all (fun x => decide (477 ≤ fastF 12 x ∧ (477 = fastF 12 x ∨ 888+477-fastF 12 x ∈ s478))) = true) := e477_0

private def e478_0 : PLift (([786] : List ℕ).all (fun x => decide (478 ≤ fastF 12 x ∧ (478 = fastF 12 x ∨ 888+478-fastF 12 x ∈ s479))) = true) := ⟨by decide +kernel⟩

private def e478 : PLift (s478.all (fun x => decide (478 ≤ fastF 12 x ∧ (478 = fastF 12 x ∨ 888+478-fastF 12 x ∈ s479))) = true) := e478_0

private def e479_0 : PLift (([817] : List ℕ).all (fun x => decide (479 ≤ fastF 12 x ∧ (479 = fastF 12 x ∨ 888+479-fastF 12 x ∈ s480))) = true) := ⟨by decide +kernel⟩

private def e479 : PLift (s479.all (fun x => decide (479 ≤ fastF 12 x ∧ (479 = fastF 12 x ∨ 888+479-fastF 12 x ∈ s480))) = true) := e479_0

private def e480_0 : PLift (([733] : List ℕ).all (fun x => decide (480 ≤ fastF 12 x ∧ (480 = fastF 12 x ∨ 888+480-fastF 12 x ∈ s481))) = true) := ⟨by decide +kernel⟩

private def e480 : PLift (s480.all (fun x => decide (480 ≤ fastF 12 x ∧ (480 = fastF 12 x ∨ 888+480-fastF 12 x ∈ s481))) = true) := e480_0

private def e481_0 : PLift (([758] : List ℕ).all (fun x => decide (481 ≤ fastF 12 x ∧ (481 = fastF 12 x ∨ 888+481-fastF 12 x ∈ s482))) = true) := ⟨by decide +kernel⟩

private def e481 : PLift (s481.all (fun x => decide (481 ≤ fastF 12 x ∧ (481 = fastF 12 x ∨ 888+481-fastF 12 x ∈ s482))) = true) := e481_0

private def e482_0 : PLift (([774] : List ℕ).all (fun x => decide (482 ≤ fastF 12 x ∧ (482 = fastF 12 x ∨ 888+482-fastF 12 x ∈ s483))) = true) := ⟨by decide +kernel⟩

private def e482 : PLift (s482.all (fun x => decide (482 ≤ fastF 12 x ∧ (482 = fastF 12 x ∨ 888+482-fastF 12 x ∈ s483))) = true) := e482_0

private def e483_0 : PLift (([715] : List ℕ).all (fun x => decide (483 ≤ fastF 12 x ∧ (483 = fastF 12 x ∨ 888+483-fastF 12 x ∈ s484))) = true) := ⟨by decide +kernel⟩

private def e483 : PLift (s483.all (fun x => decide (483 ≤ fastF 12 x ∧ (483 = fastF 12 x ∨ 888+483-fastF 12 x ∈ s484))) = true) := e483_0

private def e484_0 : PLift (([803] : List ℕ).all (fun x => decide (484 ≤ fastF 12 x ∧ (484 = fastF 12 x ∨ 888+484-fastF 12 x ∈ s485))) = true) := ⟨by decide +kernel⟩

private def e484 : PLift (s484.all (fun x => decide (484 ≤ fastF 12 x ∧ (484 = fastF 12 x ∨ 888+484-fastF 12 x ∈ s485))) = true) := e484_0

private def e485_0 : PLift (([750] : List ℕ).all (fun x => decide (485 ≤ fastF 12 x ∧ (485 = fastF 12 x ∨ 888+485-fastF 12 x ∈ s486))) = true) := ⟨by decide +kernel⟩

private def e485 : PLift (s485.all (fun x => decide (485 ≤ fastF 12 x ∧ (485 = fastF 12 x ∨ 888+485-fastF 12 x ∈ s486))) = true) := e485_0

private def e486_0 : PLift (([807] : List ℕ).all (fun x => decide (486 ≤ fastF 12 x ∧ (486 = fastF 12 x ∨ 888+486-fastF 12 x ∈ s487))) = true) := ⟨by decide +kernel⟩

private def e486 : PLift (s486.all (fun x => decide (486 ≤ fastF 12 x ∧ (486 = fastF 12 x ∨ 888+486-fastF 12 x ∈ s487))) = true) := e486_0

private def e487_0 : PLift (([738] : List ℕ).all (fun x => decide (487 ≤ fastF 12 x ∧ (487 = fastF 12 x ∨ 888+487-fastF 12 x ∈ s488))) = true) := ⟨by decide +kernel⟩

private def e487 : PLift (s487.all (fun x => decide (487 ≤ fastF 12 x ∧ (487 = fastF 12 x ∨ 888+487-fastF 12 x ∈ s488))) = true) := e487_0

private def e488_0 : PLift (([735] : List ℕ).all (fun x => decide (488 ≤ fastF 12 x ∧ (488 = fastF 12 x ∨ 888+488-fastF 12 x ∈ s489))) = true) := ⟨by decide +kernel⟩

private def e488 : PLift (s488.all (fun x => decide (488 ≤ fastF 12 x ∧ (488 = fastF 12 x ∨ 888+488-fastF 12 x ∈ s489))) = true) := e488_0

private def e489_0 : PLift (([751] : List ℕ).all (fun x => decide (489 ≤ fastF 12 x ∧ (489 = fastF 12 x ∨ 888+489-fastF 12 x ∈ s490))) = true) := ⟨by decide +kernel⟩

private def e489 : PLift (s489.all (fun x => decide (489 ≤ fastF 12 x ∧ (489 = fastF 12 x ∨ 888+489-fastF 12 x ∈ s490))) = true) := e489_0

private def e490_0 : PLift (([827] : List ℕ).all (fun x => decide (490 ≤ fastF 12 x ∧ (490 = fastF 12 x ∨ 888+490-fastF 12 x ∈ s491))) = true) := ⟨by decide +kernel⟩

private def e490 : PLift (s490.all (fun x => decide (490 ≤ fastF 12 x ∧ (490 = fastF 12 x ∨ 888+490-fastF 12 x ∈ s491))) = true) := e490_0

private def e491_0 : PLift (([801] : List ℕ).all (fun x => decide (491 ≤ fastF 12 x ∧ (491 = fastF 12 x ∨ 888+491-fastF 12 x ∈ s492))) = true) := ⟨by decide +kernel⟩

private def e491 : PLift (s491.all (fun x => decide (491 ≤ fastF 12 x ∧ (491 = fastF 12 x ∨ 888+491-fastF 12 x ∈ s492))) = true) := e491_0

private def e492_0 : PLift (([788] : List ℕ).all (fun x => decide (492 ≤ fastF 12 x ∧ (492 = fastF 12 x ∨ 888+492-fastF 12 x ∈ s493))) = true) := ⟨by decide +kernel⟩

private def e492 : PLift (s492.all (fun x => decide (492 ≤ fastF 12 x ∧ (492 = fastF 12 x ∨ 888+492-fastF 12 x ∈ s493))) = true) := e492_0

private def e493_0 : PLift (([800] : List ℕ).all (fun x => decide (493 ≤ fastF 12 x ∧ (493 = fastF 12 x ∨ 888+493-fastF 12 x ∈ s494))) = true) := ⟨by decide +kernel⟩

private def e493 : PLift (s493.all (fun x => decide (493 ≤ fastF 12 x ∧ (493 = fastF 12 x ∨ 888+493-fastF 12 x ∈ s494))) = true) := e493_0

private def e494_0 : PLift (([741] : List ℕ).all (fun x => decide (494 ≤ fastF 12 x ∧ (494 = fastF 12 x ∨ 888+494-fastF 12 x ∈ s495))) = true) := ⟨by decide +kernel⟩

private def e494 : PLift (s494.all (fun x => decide (494 ≤ fastF 12 x ∧ (494 = fastF 12 x ∨ 888+494-fastF 12 x ∈ s495))) = true) := e494_0

private def tail495 : List (List ℕ) := []

private def v495 : PLift (traceCheck (fastF 12) 888 495 s495 tail495 = true) := ⟨rfl⟩

private def tail494 : List (List ℕ) := s495 :: tail495

private def v494 : PLift (traceCheck (fastF 12) 888 494 s494 tail494 = true) := ⟨by
  rw [tail494, traceCheck, Bool.and_eq_true]
  exact And.intro e494.down v495.down⟩

private def tail493 : List (List ℕ) := s494 :: tail494

private def v493 : PLift (traceCheck (fastF 12) 888 493 s493 tail493 = true) := ⟨by
  rw [tail493, traceCheck, Bool.and_eq_true]
  exact And.intro e493.down v494.down⟩

private def tail492 : List (List ℕ) := s493 :: tail493

private def v492 : PLift (traceCheck (fastF 12) 888 492 s492 tail492 = true) := ⟨by
  rw [tail492, traceCheck, Bool.and_eq_true]
  exact And.intro e492.down v493.down⟩

private def tail491 : List (List ℕ) := s492 :: tail492

private def v491 : PLift (traceCheck (fastF 12) 888 491 s491 tail491 = true) := ⟨by
  rw [tail491, traceCheck, Bool.and_eq_true]
  exact And.intro e491.down v492.down⟩

private def tail490 : List (List ℕ) := s491 :: tail491

private def v490 : PLift (traceCheck (fastF 12) 888 490 s490 tail490 = true) := ⟨by
  rw [tail490, traceCheck, Bool.and_eq_true]
  exact And.intro e490.down v491.down⟩

private def tail489 : List (List ℕ) := s490 :: tail490

private def v489 : PLift (traceCheck (fastF 12) 888 489 s489 tail489 = true) := ⟨by
  rw [tail489, traceCheck, Bool.and_eq_true]
  exact And.intro e489.down v490.down⟩

private def tail488 : List (List ℕ) := s489 :: tail489

private def v488 : PLift (traceCheck (fastF 12) 888 488 s488 tail488 = true) := ⟨by
  rw [tail488, traceCheck, Bool.and_eq_true]
  exact And.intro e488.down v489.down⟩

private def tail487 : List (List ℕ) := s488 :: tail488

private def v487 : PLift (traceCheck (fastF 12) 888 487 s487 tail487 = true) := ⟨by
  rw [tail487, traceCheck, Bool.and_eq_true]
  exact And.intro e487.down v488.down⟩

private def tail486 : List (List ℕ) := s487 :: tail487

private def v486 : PLift (traceCheck (fastF 12) 888 486 s486 tail486 = true) := ⟨by
  rw [tail486, traceCheck, Bool.and_eq_true]
  exact And.intro e486.down v487.down⟩

private def tail485 : List (List ℕ) := s486 :: tail486

private def v485 : PLift (traceCheck (fastF 12) 888 485 s485 tail485 = true) := ⟨by
  rw [tail485, traceCheck, Bool.and_eq_true]
  exact And.intro e485.down v486.down⟩

private def tail484 : List (List ℕ) := s485 :: tail485

private def v484 : PLift (traceCheck (fastF 12) 888 484 s484 tail484 = true) := ⟨by
  rw [tail484, traceCheck, Bool.and_eq_true]
  exact And.intro e484.down v485.down⟩

private def tail483 : List (List ℕ) := s484 :: tail484

private def v483 : PLift (traceCheck (fastF 12) 888 483 s483 tail483 = true) := ⟨by
  rw [tail483, traceCheck, Bool.and_eq_true]
  exact And.intro e483.down v484.down⟩

private def tail482 : List (List ℕ) := s483 :: tail483

private def v482 : PLift (traceCheck (fastF 12) 888 482 s482 tail482 = true) := ⟨by
  rw [tail482, traceCheck, Bool.and_eq_true]
  exact And.intro e482.down v483.down⟩

private def tail481 : List (List ℕ) := s482 :: tail482

private def v481 : PLift (traceCheck (fastF 12) 888 481 s481 tail481 = true) := ⟨by
  rw [tail481, traceCheck, Bool.and_eq_true]
  exact And.intro e481.down v482.down⟩

private def tail480 : List (List ℕ) := s481 :: tail481

private def v480 : PLift (traceCheck (fastF 12) 888 480 s480 tail480 = true) := ⟨by
  rw [tail480, traceCheck, Bool.and_eq_true]
  exact And.intro e480.down v481.down⟩

private def tail479 : List (List ℕ) := s480 :: tail480

private def v479 : PLift (traceCheck (fastF 12) 888 479 s479 tail479 = true) := ⟨by
  rw [tail479, traceCheck, Bool.and_eq_true]
  exact And.intro e479.down v480.down⟩

private def tail478 : List (List ℕ) := s479 :: tail479

private def v478 : PLift (traceCheck (fastF 12) 888 478 s478 tail478 = true) := ⟨by
  rw [tail478, traceCheck, Bool.and_eq_true]
  exact And.intro e478.down v479.down⟩

private def tail477 : List (List ℕ) := s478 :: tail478

private def v477 : PLift (traceCheck (fastF 12) 888 477 s477 tail477 = true) := ⟨by
  rw [tail477, traceCheck, Bool.and_eq_true]
  exact And.intro e477.down v478.down⟩

private def tail476 : List (List ℕ) := s477 :: tail477

private def v476 : PLift (traceCheck (fastF 12) 888 476 s476 tail476 = true) := ⟨by
  rw [tail476, traceCheck, Bool.and_eq_true]
  exact And.intro e476.down v477.down⟩

private def tail475 : List (List ℕ) := s476 :: tail476

private def v475 : PLift (traceCheck (fastF 12) 888 475 s475 tail475 = true) := ⟨by
  rw [tail475, traceCheck, Bool.and_eq_true]
  exact And.intro e475.down v476.down⟩

private def tail474 : List (List ℕ) := s475 :: tail475

private def v474 : PLift (traceCheck (fastF 12) 888 474 s474 tail474 = true) := ⟨by
  rw [tail474, traceCheck, Bool.and_eq_true]
  exact And.intro e474.down v475.down⟩

private def tail473 : List (List ℕ) := s474 :: tail474

private def v473 : PLift (traceCheck (fastF 12) 888 473 s473 tail473 = true) := ⟨by
  rw [tail473, traceCheck, Bool.and_eq_true]
  exact And.intro e473.down v474.down⟩

private def tail472 : List (List ℕ) := s473 :: tail473

private def v472 : PLift (traceCheck (fastF 12) 888 472 s472 tail472 = true) := ⟨by
  rw [tail472, traceCheck, Bool.and_eq_true]
  exact And.intro e472.down v473.down⟩

private def tail471 : List (List ℕ) := s472 :: tail472

private def v471 : PLift (traceCheck (fastF 12) 888 471 s471 tail471 = true) := ⟨by
  rw [tail471, traceCheck, Bool.and_eq_true]
  exact And.intro e471.down v472.down⟩

private def tail470 : List (List ℕ) := s471 :: tail471

private def v470 : PLift (traceCheck (fastF 12) 888 470 s470 tail470 = true) := ⟨by
  rw [tail470, traceCheck, Bool.and_eq_true]
  exact And.intro e470.down v471.down⟩

private def tail469 : List (List ℕ) := s470 :: tail470

private def v469 : PLift (traceCheck (fastF 12) 888 469 s469 tail469 = true) := ⟨by
  rw [tail469, traceCheck, Bool.and_eq_true]
  exact And.intro e469.down v470.down⟩

private def tail468 : List (List ℕ) := s469 :: tail469

private def v468 : PLift (traceCheck (fastF 12) 888 468 s468 tail468 = true) := ⟨by
  rw [tail468, traceCheck, Bool.and_eq_true]
  exact And.intro e468.down v469.down⟩

private def tail467 : List (List ℕ) := s468 :: tail468

private def v467 : PLift (traceCheck (fastF 12) 888 467 s467 tail467 = true) := ⟨by
  rw [tail467, traceCheck, Bool.and_eq_true]
  exact And.intro e467.down v468.down⟩

private def tail466 : List (List ℕ) := s467 :: tail467

private def v466 : PLift (traceCheck (fastF 12) 888 466 s466 tail466 = true) := ⟨by
  rw [tail466, traceCheck, Bool.and_eq_true]
  exact And.intro e466.down v467.down⟩

private def tail465 : List (List ℕ) := s466 :: tail466

private def v465 : PLift (traceCheck (fastF 12) 888 465 s465 tail465 = true) := ⟨by
  rw [tail465, traceCheck, Bool.and_eq_true]
  exact And.intro e465.down v466.down⟩

private def tail464 : List (List ℕ) := s465 :: tail465

private def v464 : PLift (traceCheck (fastF 12) 888 464 s464 tail464 = true) := ⟨by
  rw [tail464, traceCheck, Bool.and_eq_true]
  exact And.intro e464.down v465.down⟩

private def tail463 : List (List ℕ) := s464 :: tail464

private def v463 : PLift (traceCheck (fastF 12) 888 463 s463 tail463 = true) := ⟨by
  rw [tail463, traceCheck, Bool.and_eq_true]
  exact And.intro e463.down v464.down⟩

private def tail462 : List (List ℕ) := s463 :: tail463

private def v462 : PLift (traceCheck (fastF 12) 888 462 s462 tail462 = true) := ⟨by
  rw [tail462, traceCheck, Bool.and_eq_true]
  exact And.intro e462.down v463.down⟩

private def tail461 : List (List ℕ) := s462 :: tail462

private def v461 : PLift (traceCheck (fastF 12) 888 461 s461 tail461 = true) := ⟨by
  rw [tail461, traceCheck, Bool.and_eq_true]
  exact And.intro e461.down v462.down⟩

private def tail460 : List (List ℕ) := s461 :: tail461

private def v460 : PLift (traceCheck (fastF 12) 888 460 s460 tail460 = true) := ⟨by
  rw [tail460, traceCheck, Bool.and_eq_true]
  exact And.intro e460.down v461.down⟩

private def tail459 : List (List ℕ) := s460 :: tail460

private def v459 : PLift (traceCheck (fastF 12) 888 459 s459 tail459 = true) := ⟨by
  rw [tail459, traceCheck, Bool.and_eq_true]
  exact And.intro e459.down v460.down⟩

private def tail458 : List (List ℕ) := s459 :: tail459

private def v458 : PLift (traceCheck (fastF 12) 888 458 s458 tail458 = true) := ⟨by
  rw [tail458, traceCheck, Bool.and_eq_true]
  exact And.intro e458.down v459.down⟩

private def tail457 : List (List ℕ) := s458 :: tail458

private def v457 : PLift (traceCheck (fastF 12) 888 457 s457 tail457 = true) := ⟨by
  rw [tail457, traceCheck, Bool.and_eq_true]
  exact And.intro e457.down v458.down⟩

private def tail456 : List (List ℕ) := s457 :: tail457

private def v456 : PLift (traceCheck (fastF 12) 888 456 s456 tail456 = true) := ⟨by
  rw [tail456, traceCheck, Bool.and_eq_true]
  exact And.intro e456.down v457.down⟩

private def tail455 : List (List ℕ) := s456 :: tail456

private def v455 : PLift (traceCheck (fastF 12) 888 455 s455 tail455 = true) := ⟨by
  rw [tail455, traceCheck, Bool.and_eq_true]
  exact And.intro e455.down v456.down⟩

private def tail454 : List (List ℕ) := s455 :: tail455

private def v454 : PLift (traceCheck (fastF 12) 888 454 s454 tail454 = true) := ⟨by
  rw [tail454, traceCheck, Bool.and_eq_true]
  exact And.intro e454.down v455.down⟩

private def tail453 : List (List ℕ) := s454 :: tail454

private def v453 : PLift (traceCheck (fastF 12) 888 453 s453 tail453 = true) := ⟨by
  rw [tail453, traceCheck, Bool.and_eq_true]
  exact And.intro e453.down v454.down⟩

private def tail452 : List (List ℕ) := s453 :: tail453

private def v452 : PLift (traceCheck (fastF 12) 888 452 s452 tail452 = true) := ⟨by
  rw [tail452, traceCheck, Bool.and_eq_true]
  exact And.intro e452.down v453.down⟩

private def tail451 : List (List ℕ) := s452 :: tail452

private def v451 : PLift (traceCheck (fastF 12) 888 451 s451 tail451 = true) := ⟨by
  rw [tail451, traceCheck, Bool.and_eq_true]
  exact And.intro e451.down v452.down⟩

private def tail450 : List (List ℕ) := s451 :: tail451

private def v450 : PLift (traceCheck (fastF 12) 888 450 s450 tail450 = true) := ⟨by
  rw [tail450, traceCheck, Bool.and_eq_true]
  exact And.intro e450.down v451.down⟩

private def tail449 : List (List ℕ) := s450 :: tail450

private def v449 : PLift (traceCheck (fastF 12) 888 449 s449 tail449 = true) := ⟨by
  rw [tail449, traceCheck, Bool.and_eq_true]
  exact And.intro e449.down v450.down⟩

private def tail448 : List (List ℕ) := s449 :: tail449

private def v448 : PLift (traceCheck (fastF 12) 888 448 s448 tail448 = true) := ⟨by
  rw [tail448, traceCheck, Bool.and_eq_true]
  exact And.intro e448.down v449.down⟩

private def tail447 : List (List ℕ) := s448 :: tail448

private def v447 : PLift (traceCheck (fastF 12) 888 447 s447 tail447 = true) := ⟨by
  rw [tail447, traceCheck, Bool.and_eq_true]
  exact And.intro e447.down v448.down⟩

private def tail446 : List (List ℕ) := s447 :: tail447

private def v446 : PLift (traceCheck (fastF 12) 888 446 s446 tail446 = true) := ⟨by
  rw [tail446, traceCheck, Bool.and_eq_true]
  exact And.intro e446.down v447.down⟩

private def tail445 : List (List ℕ) := s446 :: tail446

private def v445 : PLift (traceCheck (fastF 12) 888 445 s445 tail445 = true) := ⟨by
  rw [tail445, traceCheck, Bool.and_eq_true]
  exact And.intro e445.down v446.down⟩

private def tail444 : List (List ℕ) := s445 :: tail445

private def v444 : PLift (traceCheck (fastF 12) 888 444 s444 tail444 = true) := ⟨by
  rw [tail444, traceCheck, Bool.and_eq_true]
  exact And.intro e444.down v445.down⟩

private def tail443 : List (List ℕ) := s444 :: tail444

private def v443 : PLift (traceCheck (fastF 12) 888 443 s443 tail443 = true) := ⟨by
  rw [tail443, traceCheck, Bool.and_eq_true]
  exact And.intro e443.down v444.down⟩

private def tail442 : List (List ℕ) := s443 :: tail443

private def v442 : PLift (traceCheck (fastF 12) 888 442 s442 tail442 = true) := ⟨by
  rw [tail442, traceCheck, Bool.and_eq_true]
  exact And.intro e442.down v443.down⟩

private def tail441 : List (List ℕ) := s442 :: tail442

private def v441 : PLift (traceCheck (fastF 12) 888 441 s441 tail441 = true) := ⟨by
  rw [tail441, traceCheck, Bool.and_eq_true]
  exact And.intro e441.down v442.down⟩

private def tail440 : List (List ℕ) := s441 :: tail441

private def v440 : PLift (traceCheck (fastF 12) 888 440 s440 tail440 = true) := ⟨by
  rw [tail440, traceCheck, Bool.and_eq_true]
  exact And.intro e440.down v441.down⟩

private def tail439 : List (List ℕ) := s440 :: tail440

private def v439 : PLift (traceCheck (fastF 12) 888 439 s439 tail439 = true) := ⟨by
  rw [tail439, traceCheck, Bool.and_eq_true]
  exact And.intro e439.down v440.down⟩

private def tail438 : List (List ℕ) := s439 :: tail439

private def v438 : PLift (traceCheck (fastF 12) 888 438 s438 tail438 = true) := ⟨by
  rw [tail438, traceCheck, Bool.and_eq_true]
  exact And.intro e438.down v439.down⟩

private def tail437 : List (List ℕ) := s438 :: tail438

private def v437 : PLift (traceCheck (fastF 12) 888 437 s437 tail437 = true) := ⟨by
  rw [tail437, traceCheck, Bool.and_eq_true]
  exact And.intro e437.down v438.down⟩

private def tail436 : List (List ℕ) := s437 :: tail437

private def v436 : PLift (traceCheck (fastF 12) 888 436 s436 tail436 = true) := ⟨by
  rw [tail436, traceCheck, Bool.and_eq_true]
  exact And.intro e436.down v437.down⟩

private def tail435 : List (List ℕ) := s436 :: tail436

private def v435 : PLift (traceCheck (fastF 12) 888 435 s435 tail435 = true) := ⟨by
  rw [tail435, traceCheck, Bool.and_eq_true]
  exact And.intro e435.down v436.down⟩

private def tail434 : List (List ℕ) := s435 :: tail435

private def v434 : PLift (traceCheck (fastF 12) 888 434 s434 tail434 = true) := ⟨by
  rw [tail434, traceCheck, Bool.and_eq_true]
  exact And.intro e434.down v435.down⟩

private def tail433 : List (List ℕ) := s434 :: tail434

private def v433 : PLift (traceCheck (fastF 12) 888 433 s433 tail433 = true) := ⟨by
  rw [tail433, traceCheck, Bool.and_eq_true]
  exact And.intro e433.down v434.down⟩

private def tail432 : List (List ℕ) := s433 :: tail433

private def v432 : PLift (traceCheck (fastF 12) 888 432 s432 tail432 = true) := ⟨by
  rw [tail432, traceCheck, Bool.and_eq_true]
  exact And.intro e432.down v433.down⟩

private def tail431 : List (List ℕ) := s432 :: tail432

private def v431 : PLift (traceCheck (fastF 12) 888 431 s431 tail431 = true) := ⟨by
  rw [tail431, traceCheck, Bool.and_eq_true]
  exact And.intro e431.down v432.down⟩

private def tail430 : List (List ℕ) := s431 :: tail431

private def v430 : PLift (traceCheck (fastF 12) 888 430 s430 tail430 = true) := ⟨by
  rw [tail430, traceCheck, Bool.and_eq_true]
  exact And.intro e430.down v431.down⟩

private def tail429 : List (List ℕ) := s430 :: tail430

private def v429 : PLift (traceCheck (fastF 12) 888 429 s429 tail429 = true) := ⟨by
  rw [tail429, traceCheck, Bool.and_eq_true]
  exact And.intro e429.down v430.down⟩

private def tail428 : List (List ℕ) := s429 :: tail429

private def v428 : PLift (traceCheck (fastF 12) 888 428 s428 tail428 = true) := ⟨by
  rw [tail428, traceCheck, Bool.and_eq_true]
  exact And.intro e428.down v429.down⟩

private def tail427 : List (List ℕ) := s428 :: tail428

private def v427 : PLift (traceCheck (fastF 12) 888 427 s427 tail427 = true) := ⟨by
  rw [tail427, traceCheck, Bool.and_eq_true]
  exact And.intro e427.down v428.down⟩

private def tail426 : List (List ℕ) := s427 :: tail427

private def v426 : PLift (traceCheck (fastF 12) 888 426 s426 tail426 = true) := ⟨by
  rw [tail426, traceCheck, Bool.and_eq_true]
  exact And.intro e426.down v427.down⟩

private def tail425 : List (List ℕ) := s426 :: tail426

private def v425 : PLift (traceCheck (fastF 12) 888 425 s425 tail425 = true) := ⟨by
  rw [tail425, traceCheck, Bool.and_eq_true]
  exact And.intro e425.down v426.down⟩

private def tail424 : List (List ℕ) := s425 :: tail425

private def v424 : PLift (traceCheck (fastF 12) 888 424 s424 tail424 = true) := ⟨by
  rw [tail424, traceCheck, Bool.and_eq_true]
  exact And.intro e424.down v425.down⟩

private def tail423 : List (List ℕ) := s424 :: tail424

private def v423 : PLift (traceCheck (fastF 12) 888 423 s423 tail423 = true) := ⟨by
  rw [tail423, traceCheck, Bool.and_eq_true]
  exact And.intro e423.down v424.down⟩

private def tail422 : List (List ℕ) := s423 :: tail423

private def v422 : PLift (traceCheck (fastF 12) 888 422 s422 tail422 = true) := ⟨by
  rw [tail422, traceCheck, Bool.and_eq_true]
  exact And.intro e422.down v423.down⟩

private def tail421 : List (List ℕ) := s422 :: tail422

private def v421 : PLift (traceCheck (fastF 12) 888 421 s421 tail421 = true) := ⟨by
  rw [tail421, traceCheck, Bool.and_eq_true]
  exact And.intro e421.down v422.down⟩

private def tail420 : List (List ℕ) := s421 :: tail421

private def v420 : PLift (traceCheck (fastF 12) 888 420 s420 tail420 = true) := ⟨by
  rw [tail420, traceCheck, Bool.and_eq_true]
  exact And.intro e420.down v421.down⟩

private def tail419 : List (List ℕ) := s420 :: tail420

private def v419 : PLift (traceCheck (fastF 12) 888 419 s419 tail419 = true) := ⟨by
  rw [tail419, traceCheck, Bool.and_eq_true]
  exact And.intro e419.down v420.down⟩

private def tail418 : List (List ℕ) := s419 :: tail419

private def v418 : PLift (traceCheck (fastF 12) 888 418 s418 tail418 = true) := ⟨by
  rw [tail418, traceCheck, Bool.and_eq_true]
  exact And.intro e418.down v419.down⟩

private def tail417 : List (List ℕ) := s418 :: tail418

private def v417 : PLift (traceCheck (fastF 12) 888 417 s417 tail417 = true) := ⟨by
  rw [tail417, traceCheck, Bool.and_eq_true]
  exact And.intro e417.down v418.down⟩

private def tail416 : List (List ℕ) := s417 :: tail417

private def v416 : PLift (traceCheck (fastF 12) 888 416 s416 tail416 = true) := ⟨by
  rw [tail416, traceCheck, Bool.and_eq_true]
  exact And.intro e416.down v417.down⟩

private def tail415 : List (List ℕ) := s416 :: tail416

private def v415 : PLift (traceCheck (fastF 12) 888 415 s415 tail415 = true) := ⟨by
  rw [tail415, traceCheck, Bool.and_eq_true]
  exact And.intro e415.down v416.down⟩

private def tail414 : List (List ℕ) := s415 :: tail415

private def v414 : PLift (traceCheck (fastF 12) 888 414 s414 tail414 = true) := ⟨by
  rw [tail414, traceCheck, Bool.and_eq_true]
  exact And.intro e414.down v415.down⟩

private def tail413 : List (List ℕ) := s414 :: tail414

private def v413 : PLift (traceCheck (fastF 12) 888 413 s413 tail413 = true) := ⟨by
  rw [tail413, traceCheck, Bool.and_eq_true]
  exact And.intro e413.down v414.down⟩

private def tail412 : List (List ℕ) := s413 :: tail413

private def v412 : PLift (traceCheck (fastF 12) 888 412 s412 tail412 = true) := ⟨by
  rw [tail412, traceCheck, Bool.and_eq_true]
  exact And.intro e412.down v413.down⟩

private def tail411 : List (List ℕ) := s412 :: tail412

private def v411 : PLift (traceCheck (fastF 12) 888 411 s411 tail411 = true) := ⟨by
  rw [tail411, traceCheck, Bool.and_eq_true]
  exact And.intro e411.down v412.down⟩

private def tail410 : List (List ℕ) := s411 :: tail411

private def v410 : PLift (traceCheck (fastF 12) 888 410 s410 tail410 = true) := ⟨by
  rw [tail410, traceCheck, Bool.and_eq_true]
  exact And.intro e410.down v411.down⟩

private def tail409 : List (List ℕ) := s410 :: tail410

private def v409 : PLift (traceCheck (fastF 12) 888 409 s409 tail409 = true) := ⟨by
  rw [tail409, traceCheck, Bool.and_eq_true]
  exact And.intro e409.down v410.down⟩

private def tail408 : List (List ℕ) := s409 :: tail409

private def v408 : PLift (traceCheck (fastF 12) 888 408 s408 tail408 = true) := ⟨by
  rw [tail408, traceCheck, Bool.and_eq_true]
  exact And.intro e408.down v409.down⟩

private def tail407 : List (List ℕ) := s408 :: tail408

private def v407 : PLift (traceCheck (fastF 12) 888 407 s407 tail407 = true) := ⟨by
  rw [tail407, traceCheck, Bool.and_eq_true]
  exact And.intro e407.down v408.down⟩

private def tail406 : List (List ℕ) := s407 :: tail407

private def v406 : PLift (traceCheck (fastF 12) 888 406 s406 tail406 = true) := ⟨by
  rw [tail406, traceCheck, Bool.and_eq_true]
  exact And.intro e406.down v407.down⟩

private def tail405 : List (List ℕ) := s406 :: tail406

private def v405 : PLift (traceCheck (fastF 12) 888 405 s405 tail405 = true) := ⟨by
  rw [tail405, traceCheck, Bool.and_eq_true]
  exact And.intro e405.down v406.down⟩

private def tail404 : List (List ℕ) := s405 :: tail405

private def v404 : PLift (traceCheck (fastF 12) 888 404 s404 tail404 = true) := ⟨by
  rw [tail404, traceCheck, Bool.and_eq_true]
  exact And.intro e404.down v405.down⟩

private def tail403 : List (List ℕ) := s404 :: tail404

private def v403 : PLift (traceCheck (fastF 12) 888 403 s403 tail403 = true) := ⟨by
  rw [tail403, traceCheck, Bool.and_eq_true]
  exact And.intro e403.down v404.down⟩

private def tail402 : List (List ℕ) := s403 :: tail403

private def v402 : PLift (traceCheck (fastF 12) 888 402 s402 tail402 = true) := ⟨by
  rw [tail402, traceCheck, Bool.and_eq_true]
  exact And.intro e402.down v403.down⟩

private def tail401 : List (List ℕ) := s402 :: tail402

private def v401 : PLift (traceCheck (fastF 12) 888 401 s401 tail401 = true) := ⟨by
  rw [tail401, traceCheck, Bool.and_eq_true]
  exact And.intro e401.down v402.down⟩

private def tail400 : List (List ℕ) := s401 :: tail401

private def v400 : PLift (traceCheck (fastF 12) 888 400 s400 tail400 = true) := ⟨by
  rw [tail400, traceCheck, Bool.and_eq_true]
  exact And.intro e400.down v401.down⟩

private def tail399 : List (List ℕ) := s400 :: tail400

private def v399 : PLift (traceCheck (fastF 12) 888 399 s399 tail399 = true) := ⟨by
  rw [tail399, traceCheck, Bool.and_eq_true]
  exact And.intro e399.down v400.down⟩

private def tail398 : List (List ℕ) := s399 :: tail399

private def v398 : PLift (traceCheck (fastF 12) 888 398 s398 tail398 = true) := ⟨by
  rw [tail398, traceCheck, Bool.and_eq_true]
  exact And.intro e398.down v399.down⟩

private def tail397 : List (List ℕ) := s398 :: tail398

private def v397 : PLift (traceCheck (fastF 12) 888 397 s397 tail397 = true) := ⟨by
  rw [tail397, traceCheck, Bool.and_eq_true]
  exact And.intro e397.down v398.down⟩

private def tail396 : List (List ℕ) := s397 :: tail397

private def v396 : PLift (traceCheck (fastF 12) 888 396 s396 tail396 = true) := ⟨by
  rw [tail396, traceCheck, Bool.and_eq_true]
  exact And.intro e396.down v397.down⟩

private def tail395 : List (List ℕ) := s396 :: tail396

private def v395 : PLift (traceCheck (fastF 12) 888 395 s395 tail395 = true) := ⟨by
  rw [tail395, traceCheck, Bool.and_eq_true]
  exact And.intro e395.down v396.down⟩

private def tail394 : List (List ℕ) := s395 :: tail395

private def v394 : PLift (traceCheck (fastF 12) 888 394 s394 tail394 = true) := ⟨by
  rw [tail394, traceCheck, Bool.and_eq_true]
  exact And.intro e394.down v395.down⟩

private def tail393 : List (List ℕ) := s394 :: tail394

private def v393 : PLift (traceCheck (fastF 12) 888 393 s393 tail393 = true) := ⟨by
  rw [tail393, traceCheck, Bool.and_eq_true]
  exact And.intro e393.down v394.down⟩

private def tail392 : List (List ℕ) := s393 :: tail393

private def v392 : PLift (traceCheck (fastF 12) 888 392 s392 tail392 = true) := ⟨by
  rw [tail392, traceCheck, Bool.and_eq_true]
  exact And.intro e392.down v393.down⟩

private def tail391 : List (List ℕ) := s392 :: tail392

private def v391 : PLift (traceCheck (fastF 12) 888 391 s391 tail391 = true) := ⟨by
  rw [tail391, traceCheck, Bool.and_eq_true]
  exact And.intro e391.down v392.down⟩

private def tail390 : List (List ℕ) := s391 :: tail391

private def v390 : PLift (traceCheck (fastF 12) 888 390 s390 tail390 = true) := ⟨by
  rw [tail390, traceCheck, Bool.and_eq_true]
  exact And.intro e390.down v391.down⟩

private def tail389 : List (List ℕ) := s390 :: tail390

private def v389 : PLift (traceCheck (fastF 12) 888 389 s389 tail389 = true) := ⟨by
  rw [tail389, traceCheck, Bool.and_eq_true]
  exact And.intro e389.down v390.down⟩

private def tail388 : List (List ℕ) := s389 :: tail389

private def v388 : PLift (traceCheck (fastF 12) 888 388 s388 tail388 = true) := ⟨by
  rw [tail388, traceCheck, Bool.and_eq_true]
  exact And.intro e388.down v389.down⟩

private def tail387 : List (List ℕ) := s388 :: tail388

private def v387 : PLift (traceCheck (fastF 12) 888 387 s387 tail387 = true) := ⟨by
  rw [tail387, traceCheck, Bool.and_eq_true]
  exact And.intro e387.down v388.down⟩

private def tail386 : List (List ℕ) := s387 :: tail387

private def v386 : PLift (traceCheck (fastF 12) 888 386 s386 tail386 = true) := ⟨by
  rw [tail386, traceCheck, Bool.and_eq_true]
  exact And.intro e386.down v387.down⟩

private def tail385 : List (List ℕ) := s386 :: tail386

private def v385 : PLift (traceCheck (fastF 12) 888 385 s385 tail385 = true) := ⟨by
  rw [tail385, traceCheck, Bool.and_eq_true]
  exact And.intro e385.down v386.down⟩

private def tail384 : List (List ℕ) := s385 :: tail385

private def v384 : PLift (traceCheck (fastF 12) 888 384 s384 tail384 = true) := ⟨by
  rw [tail384, traceCheck, Bool.and_eq_true]
  exact And.intro e384.down v385.down⟩

private def tail383 : List (List ℕ) := s384 :: tail384

private def v383 : PLift (traceCheck (fastF 12) 888 383 s383 tail383 = true) := ⟨by
  rw [tail383, traceCheck, Bool.and_eq_true]
  exact And.intro e383.down v384.down⟩

private def tail382 : List (List ℕ) := s383 :: tail383

private def v382 : PLift (traceCheck (fastF 12) 888 382 s382 tail382 = true) := ⟨by
  rw [tail382, traceCheck, Bool.and_eq_true]
  exact And.intro e382.down v383.down⟩

private def tail381 : List (List ℕ) := s382 :: tail382

private def v381 : PLift (traceCheck (fastF 12) 888 381 s381 tail381 = true) := ⟨by
  rw [tail381, traceCheck, Bool.and_eq_true]
  exact And.intro e381.down v382.down⟩

private def tail380 : List (List ℕ) := s381 :: tail381

private def v380 : PLift (traceCheck (fastF 12) 888 380 s380 tail380 = true) := ⟨by
  rw [tail380, traceCheck, Bool.and_eq_true]
  exact And.intro e380.down v381.down⟩

private def tail379 : List (List ℕ) := s380 :: tail380

private def v379 : PLift (traceCheck (fastF 12) 888 379 s379 tail379 = true) := ⟨by
  rw [tail379, traceCheck, Bool.and_eq_true]
  exact And.intro e379.down v380.down⟩

private def tail378 : List (List ℕ) := s379 :: tail379

private def v378 : PLift (traceCheck (fastF 12) 888 378 s378 tail378 = true) := ⟨by
  rw [tail378, traceCheck, Bool.and_eq_true]
  exact And.intro e378.down v379.down⟩

private def tail377 : List (List ℕ) := s378 :: tail378

private def v377 : PLift (traceCheck (fastF 12) 888 377 s377 tail377 = true) := ⟨by
  rw [tail377, traceCheck, Bool.and_eq_true]
  exact And.intro e377.down v378.down⟩

private def tail376 : List (List ℕ) := s377 :: tail377

private def v376 : PLift (traceCheck (fastF 12) 888 376 s376 tail376 = true) := ⟨by
  rw [tail376, traceCheck, Bool.and_eq_true]
  exact And.intro e376.down v377.down⟩

private def tail375 : List (List ℕ) := s376 :: tail376

private def v375 : PLift (traceCheck (fastF 12) 888 375 s375 tail375 = true) := ⟨by
  rw [tail375, traceCheck, Bool.and_eq_true]
  exact And.intro e375.down v376.down⟩

private def tail374 : List (List ℕ) := s375 :: tail375

private def v374 : PLift (traceCheck (fastF 12) 888 374 s374 tail374 = true) := ⟨by
  rw [tail374, traceCheck, Bool.and_eq_true]
  exact And.intro e374.down v375.down⟩

private def tail373 : List (List ℕ) := s374 :: tail374

private def v373 : PLift (traceCheck (fastF 12) 888 373 s373 tail373 = true) := ⟨by
  rw [tail373, traceCheck, Bool.and_eq_true]
  exact And.intro e373.down v374.down⟩

private def tail372 : List (List ℕ) := s373 :: tail373

private def v372 : PLift (traceCheck (fastF 12) 888 372 s372 tail372 = true) := ⟨by
  rw [tail372, traceCheck, Bool.and_eq_true]
  exact And.intro e372.down v373.down⟩

private def tail371 : List (List ℕ) := s372 :: tail372

private def v371 : PLift (traceCheck (fastF 12) 888 371 s371 tail371 = true) := ⟨by
  rw [tail371, traceCheck, Bool.and_eq_true]
  exact And.intro e371.down v372.down⟩

private def tail370 : List (List ℕ) := s371 :: tail371

private def v370 : PLift (traceCheck (fastF 12) 888 370 s370 tail370 = true) := ⟨by
  rw [tail370, traceCheck, Bool.and_eq_true]
  exact And.intro e370.down v371.down⟩

private def tail369 : List (List ℕ) := s370 :: tail370

private def v369 : PLift (traceCheck (fastF 12) 888 369 s369 tail369 = true) := ⟨by
  rw [tail369, traceCheck, Bool.and_eq_true]
  exact And.intro e369.down v370.down⟩

private def tail368 : List (List ℕ) := s369 :: tail369

private def v368 : PLift (traceCheck (fastF 12) 888 368 s368 tail368 = true) := ⟨by
  rw [tail368, traceCheck, Bool.and_eq_true]
  exact And.intro e368.down v369.down⟩

private def tail367 : List (List ℕ) := s368 :: tail368

private def v367 : PLift (traceCheck (fastF 12) 888 367 s367 tail367 = true) := ⟨by
  rw [tail367, traceCheck, Bool.and_eq_true]
  exact And.intro e367.down v368.down⟩

private def tail366 : List (List ℕ) := s367 :: tail367

private def v366 : PLift (traceCheck (fastF 12) 888 366 s366 tail366 = true) := ⟨by
  rw [tail366, traceCheck, Bool.and_eq_true]
  exact And.intro e366.down v367.down⟩

private def tail365 : List (List ℕ) := s366 :: tail366

private def v365 : PLift (traceCheck (fastF 12) 888 365 s365 tail365 = true) := ⟨by
  rw [tail365, traceCheck, Bool.and_eq_true]
  exact And.intro e365.down v366.down⟩

private def tail364 : List (List ℕ) := s365 :: tail365

private def v364 : PLift (traceCheck (fastF 12) 888 364 s364 tail364 = true) := ⟨by
  rw [tail364, traceCheck, Bool.and_eq_true]
  exact And.intro e364.down v365.down⟩

private def tail363 : List (List ℕ) := s364 :: tail364

private def v363 : PLift (traceCheck (fastF 12) 888 363 s363 tail363 = true) := ⟨by
  rw [tail363, traceCheck, Bool.and_eq_true]
  exact And.intro e363.down v364.down⟩

private def tail362 : List (List ℕ) := s363 :: tail363

private def v362 : PLift (traceCheck (fastF 12) 888 362 s362 tail362 = true) := ⟨by
  rw [tail362, traceCheck, Bool.and_eq_true]
  exact And.intro e362.down v363.down⟩

private def tail361 : List (List ℕ) := s362 :: tail362

private def v361 : PLift (traceCheck (fastF 12) 888 361 s361 tail361 = true) := ⟨by
  rw [tail361, traceCheck, Bool.and_eq_true]
  exact And.intro e361.down v362.down⟩

private def tail360 : List (List ℕ) := s361 :: tail361

private def v360 : PLift (traceCheck (fastF 12) 888 360 s360 tail360 = true) := ⟨by
  rw [tail360, traceCheck, Bool.and_eq_true]
  exact And.intro e360.down v361.down⟩

private def tail359 : List (List ℕ) := s360 :: tail360

private def v359 : PLift (traceCheck (fastF 12) 888 359 s359 tail359 = true) := ⟨by
  rw [tail359, traceCheck, Bool.and_eq_true]
  exact And.intro e359.down v360.down⟩

private def tail358 : List (List ℕ) := s359 :: tail359

private def v358 : PLift (traceCheck (fastF 12) 888 358 s358 tail358 = true) := ⟨by
  rw [tail358, traceCheck, Bool.and_eq_true]
  exact And.intro e358.down v359.down⟩

private def tail357 : List (List ℕ) := s358 :: tail358

private def v357 : PLift (traceCheck (fastF 12) 888 357 s357 tail357 = true) := ⟨by
  rw [tail357, traceCheck, Bool.and_eq_true]
  exact And.intro e357.down v358.down⟩

private def tail356 : List (List ℕ) := s357 :: tail357

private def v356 : PLift (traceCheck (fastF 12) 888 356 s356 tail356 = true) := ⟨by
  rw [tail356, traceCheck, Bool.and_eq_true]
  exact And.intro e356.down v357.down⟩

private def tail355 : List (List ℕ) := s356 :: tail356

private def v355 : PLift (traceCheck (fastF 12) 888 355 s355 tail355 = true) := ⟨by
  rw [tail355, traceCheck, Bool.and_eq_true]
  exact And.intro e355.down v356.down⟩

private def tail354 : List (List ℕ) := s355 :: tail355

private def v354 : PLift (traceCheck (fastF 12) 888 354 s354 tail354 = true) := ⟨by
  rw [tail354, traceCheck, Bool.and_eq_true]
  exact And.intro e354.down v355.down⟩

private def tail353 : List (List ℕ) := s354 :: tail354

private def v353 : PLift (traceCheck (fastF 12) 888 353 s353 tail353 = true) := ⟨by
  rw [tail353, traceCheck, Bool.and_eq_true]
  exact And.intro e353.down v354.down⟩

private def tail352 : List (List ℕ) := s353 :: tail353

private def v352 : PLift (traceCheck (fastF 12) 888 352 s352 tail352 = true) := ⟨by
  rw [tail352, traceCheck, Bool.and_eq_true]
  exact And.intro e352.down v353.down⟩

private def tail351 : List (List ℕ) := s352 :: tail352

private def v351 : PLift (traceCheck (fastF 12) 888 351 s351 tail351 = true) := ⟨by
  rw [tail351, traceCheck, Bool.and_eq_true]
  exact And.intro e351.down v352.down⟩

private def tail350 : List (List ℕ) := s351 :: tail351

private def v350 : PLift (traceCheck (fastF 12) 888 350 s350 tail350 = true) := ⟨by
  rw [tail350, traceCheck, Bool.and_eq_true]
  exact And.intro e350.down v351.down⟩

private def tail349 : List (List ℕ) := s350 :: tail350

private def v349 : PLift (traceCheck (fastF 12) 888 349 s349 tail349 = true) := ⟨by
  rw [tail349, traceCheck, Bool.and_eq_true]
  exact And.intro e349.down v350.down⟩

private def tail348 : List (List ℕ) := s349 :: tail349

private def v348 : PLift (traceCheck (fastF 12) 888 348 s348 tail348 = true) := ⟨by
  rw [tail348, traceCheck, Bool.and_eq_true]
  exact And.intro e348.down v349.down⟩

private def tail347 : List (List ℕ) := s348 :: tail348

private def v347 : PLift (traceCheck (fastF 12) 888 347 s347 tail347 = true) := ⟨by
  rw [tail347, traceCheck, Bool.and_eq_true]
  exact And.intro e347.down v348.down⟩

private def tail346 : List (List ℕ) := s347 :: tail347

private def v346 : PLift (traceCheck (fastF 12) 888 346 s346 tail346 = true) := ⟨by
  rw [tail346, traceCheck, Bool.and_eq_true]
  exact And.intro e346.down v347.down⟩

private def tail345 : List (List ℕ) := s346 :: tail346

private def v345 : PLift (traceCheck (fastF 12) 888 345 s345 tail345 = true) := ⟨by
  rw [tail345, traceCheck, Bool.and_eq_true]
  exact And.intro e345.down v346.down⟩

private def tail344 : List (List ℕ) := s345 :: tail345

private def v344 : PLift (traceCheck (fastF 12) 888 344 s344 tail344 = true) := ⟨by
  rw [tail344, traceCheck, Bool.and_eq_true]
  exact And.intro e344.down v345.down⟩

private def tail343 : List (List ℕ) := s344 :: tail344

private def v343 : PLift (traceCheck (fastF 12) 888 343 s343 tail343 = true) := ⟨by
  rw [tail343, traceCheck, Bool.and_eq_true]
  exact And.intro e343.down v344.down⟩

private def tail342 : List (List ℕ) := s343 :: tail343

private def v342 : PLift (traceCheck (fastF 12) 888 342 s342 tail342 = true) := ⟨by
  rw [tail342, traceCheck, Bool.and_eq_true]
  exact And.intro e342.down v343.down⟩

private def tail341 : List (List ℕ) := s342 :: tail342

private def v341 : PLift (traceCheck (fastF 12) 888 341 s341 tail341 = true) := ⟨by
  rw [tail341, traceCheck, Bool.and_eq_true]
  exact And.intro e341.down v342.down⟩

private def tail340 : List (List ℕ) := s341 :: tail341

private def v340 : PLift (traceCheck (fastF 12) 888 340 s340 tail340 = true) := ⟨by
  rw [tail340, traceCheck, Bool.and_eq_true]
  exact And.intro e340.down v341.down⟩

private def tail339 : List (List ℕ) := s340 :: tail340

private def v339 : PLift (traceCheck (fastF 12) 888 339 s339 tail339 = true) := ⟨by
  rw [tail339, traceCheck, Bool.and_eq_true]
  exact And.intro e339.down v340.down⟩

private def tail338 : List (List ℕ) := s339 :: tail339

private def v338 : PLift (traceCheck (fastF 12) 888 338 s338 tail338 = true) := ⟨by
  rw [tail338, traceCheck, Bool.and_eq_true]
  exact And.intro e338.down v339.down⟩

private def tail337 : List (List ℕ) := s338 :: tail338

private def v337 : PLift (traceCheck (fastF 12) 888 337 s337 tail337 = true) := ⟨by
  rw [tail337, traceCheck, Bool.and_eq_true]
  exact And.intro e337.down v338.down⟩

private def tail336 : List (List ℕ) := s337 :: tail337

private def v336 : PLift (traceCheck (fastF 12) 888 336 s336 tail336 = true) := ⟨by
  rw [tail336, traceCheck, Bool.and_eq_true]
  exact And.intro e336.down v337.down⟩

private def tail335 : List (List ℕ) := s336 :: tail336

private def v335 : PLift (traceCheck (fastF 12) 888 335 s335 tail335 = true) := ⟨by
  rw [tail335, traceCheck, Bool.and_eq_true]
  exact And.intro e335.down v336.down⟩

private def tail334 : List (List ℕ) := s335 :: tail335

private def v334 : PLift (traceCheck (fastF 12) 888 334 s334 tail334 = true) := ⟨by
  rw [tail334, traceCheck, Bool.and_eq_true]
  exact And.intro e334.down v335.down⟩

private def tail333 : List (List ℕ) := s334 :: tail334

private def v333 : PLift (traceCheck (fastF 12) 888 333 s333 tail333 = true) := ⟨by
  rw [tail333, traceCheck, Bool.and_eq_true]
  exact And.intro e333.down v334.down⟩

private def tail332 : List (List ℕ) := s333 :: tail333

private def v332 : PLift (traceCheck (fastF 12) 888 332 s332 tail332 = true) := ⟨by
  rw [tail332, traceCheck, Bool.and_eq_true]
  exact And.intro e332.down v333.down⟩

private def tail331 : List (List ℕ) := s332 :: tail332

private def v331 : PLift (traceCheck (fastF 12) 888 331 s331 tail331 = true) := ⟨by
  rw [tail331, traceCheck, Bool.and_eq_true]
  exact And.intro e331.down v332.down⟩

private def tail330 : List (List ℕ) := s331 :: tail331

private def v330 : PLift (traceCheck (fastF 12) 888 330 s330 tail330 = true) := ⟨by
  rw [tail330, traceCheck, Bool.and_eq_true]
  exact And.intro e330.down v331.down⟩

private def tail329 : List (List ℕ) := s330 :: tail330

private def v329 : PLift (traceCheck (fastF 12) 888 329 s329 tail329 = true) := ⟨by
  rw [tail329, traceCheck, Bool.and_eq_true]
  exact And.intro e329.down v330.down⟩

private def tail328 : List (List ℕ) := s329 :: tail329

private def v328 : PLift (traceCheck (fastF 12) 888 328 s328 tail328 = true) := ⟨by
  rw [tail328, traceCheck, Bool.and_eq_true]
  exact And.intro e328.down v329.down⟩

private def tail327 : List (List ℕ) := s328 :: tail328

private def v327 : PLift (traceCheck (fastF 12) 888 327 s327 tail327 = true) := ⟨by
  rw [tail327, traceCheck, Bool.and_eq_true]
  exact And.intro e327.down v328.down⟩

private def tail326 : List (List ℕ) := s327 :: tail327

private def v326 : PLift (traceCheck (fastF 12) 888 326 s326 tail326 = true) := ⟨by
  rw [tail326, traceCheck, Bool.and_eq_true]
  exact And.intro e326.down v327.down⟩

private def tail325 : List (List ℕ) := s326 :: tail326

private def v325 : PLift (traceCheck (fastF 12) 888 325 s325 tail325 = true) := ⟨by
  rw [tail325, traceCheck, Bool.and_eq_true]
  exact And.intro e325.down v326.down⟩

private def tail324 : List (List ℕ) := s325 :: tail325

private def v324 : PLift (traceCheck (fastF 12) 888 324 s324 tail324 = true) := ⟨by
  rw [tail324, traceCheck, Bool.and_eq_true]
  exact And.intro e324.down v325.down⟩

private def tail323 : List (List ℕ) := s324 :: tail324

private def v323 : PLift (traceCheck (fastF 12) 888 323 s323 tail323 = true) := ⟨by
  rw [tail323, traceCheck, Bool.and_eq_true]
  exact And.intro e323.down v324.down⟩

private def tail322 : List (List ℕ) := s323 :: tail323

private def v322 : PLift (traceCheck (fastF 12) 888 322 s322 tail322 = true) := ⟨by
  rw [tail322, traceCheck, Bool.and_eq_true]
  exact And.intro e322.down v323.down⟩

private def tail321 : List (List ℕ) := s322 :: tail322

private def v321 : PLift (traceCheck (fastF 12) 888 321 s321 tail321 = true) := ⟨by
  rw [tail321, traceCheck, Bool.and_eq_true]
  exact And.intro e321.down v322.down⟩

private def tail320 : List (List ℕ) := s321 :: tail321

private def v320 : PLift (traceCheck (fastF 12) 888 320 s320 tail320 = true) := ⟨by
  rw [tail320, traceCheck, Bool.and_eq_true]
  exact And.intro e320.down v321.down⟩

private def tail319 : List (List ℕ) := s320 :: tail320

private def v319 : PLift (traceCheck (fastF 12) 888 319 s319 tail319 = true) := ⟨by
  rw [tail319, traceCheck, Bool.and_eq_true]
  exact And.intro e319.down v320.down⟩

private def tail318 : List (List ℕ) := s319 :: tail319

private def v318 : PLift (traceCheck (fastF 12) 888 318 s318 tail318 = true) := ⟨by
  rw [tail318, traceCheck, Bool.and_eq_true]
  exact And.intro e318.down v319.down⟩

private def tail317 : List (List ℕ) := s318 :: tail318

private def v317 : PLift (traceCheck (fastF 12) 888 317 s317 tail317 = true) := ⟨by
  rw [tail317, traceCheck, Bool.and_eq_true]
  exact And.intro e317.down v318.down⟩

private def tail316 : List (List ℕ) := s317 :: tail317

private def v316 : PLift (traceCheck (fastF 12) 888 316 s316 tail316 = true) := ⟨by
  rw [tail316, traceCheck, Bool.and_eq_true]
  exact And.intro e316.down v317.down⟩

private def tail315 : List (List ℕ) := s316 :: tail316

private def v315 : PLift (traceCheck (fastF 12) 888 315 s315 tail315 = true) := ⟨by
  rw [tail315, traceCheck, Bool.and_eq_true]
  exact And.intro e315.down v316.down⟩

private def tail314 : List (List ℕ) := s315 :: tail315

private def v314 : PLift (traceCheck (fastF 12) 888 314 s314 tail314 = true) := ⟨by
  rw [tail314, traceCheck, Bool.and_eq_true]
  exact And.intro e314.down v315.down⟩

private def tail313 : List (List ℕ) := s314 :: tail314

private def v313 : PLift (traceCheck (fastF 12) 888 313 s313 tail313 = true) := ⟨by
  rw [tail313, traceCheck, Bool.and_eq_true]
  exact And.intro e313.down v314.down⟩

private def tail312 : List (List ℕ) := s313 :: tail313

private def v312 : PLift (traceCheck (fastF 12) 888 312 s312 tail312 = true) := ⟨by
  rw [tail312, traceCheck, Bool.and_eq_true]
  exact And.intro e312.down v313.down⟩

private def tail311 : List (List ℕ) := s312 :: tail312

private def v311 : PLift (traceCheck (fastF 12) 888 311 s311 tail311 = true) := ⟨by
  rw [tail311, traceCheck, Bool.and_eq_true]
  exact And.intro e311.down v312.down⟩

private def tail310 : List (List ℕ) := s311 :: tail311

private def v310 : PLift (traceCheck (fastF 12) 888 310 s310 tail310 = true) := ⟨by
  rw [tail310, traceCheck, Bool.and_eq_true]
  exact And.intro e310.down v311.down⟩

private def tail309 : List (List ℕ) := s310 :: tail310

private def v309 : PLift (traceCheck (fastF 12) 888 309 s309 tail309 = true) := ⟨by
  rw [tail309, traceCheck, Bool.and_eq_true]
  exact And.intro e309.down v310.down⟩

private def tail308 : List (List ℕ) := s309 :: tail309

private def v308 : PLift (traceCheck (fastF 12) 888 308 s308 tail308 = true) := ⟨by
  rw [tail308, traceCheck, Bool.and_eq_true]
  exact And.intro e308.down v309.down⟩

private def tail307 : List (List ℕ) := s308 :: tail308

private def v307 : PLift (traceCheck (fastF 12) 888 307 s307 tail307 = true) := ⟨by
  rw [tail307, traceCheck, Bool.and_eq_true]
  exact And.intro e307.down v308.down⟩

private def tail306 : List (List ℕ) := s307 :: tail307

private def v306 : PLift (traceCheck (fastF 12) 888 306 s306 tail306 = true) := ⟨by
  rw [tail306, traceCheck, Bool.and_eq_true]
  exact And.intro e306.down v307.down⟩

private def tail305 : List (List ℕ) := s306 :: tail306

private def v305 : PLift (traceCheck (fastF 12) 888 305 s305 tail305 = true) := ⟨by
  rw [tail305, traceCheck, Bool.and_eq_true]
  exact And.intro e305.down v306.down⟩

private def tail304 : List (List ℕ) := s305 :: tail305

private def v304 : PLift (traceCheck (fastF 12) 888 304 s304 tail304 = true) := ⟨by
  rw [tail304, traceCheck, Bool.and_eq_true]
  exact And.intro e304.down v305.down⟩

private def tail303 : List (List ℕ) := s304 :: tail304

private def v303 : PLift (traceCheck (fastF 12) 888 303 s303 tail303 = true) := ⟨by
  rw [tail303, traceCheck, Bool.and_eq_true]
  exact And.intro e303.down v304.down⟩

private def tail302 : List (List ℕ) := s303 :: tail303

private def v302 : PLift (traceCheck (fastF 12) 888 302 s302 tail302 = true) := ⟨by
  rw [tail302, traceCheck, Bool.and_eq_true]
  exact And.intro e302.down v303.down⟩

private def tail301 : List (List ℕ) := s302 :: tail302

private def v301 : PLift (traceCheck (fastF 12) 888 301 s301 tail301 = true) := ⟨by
  rw [tail301, traceCheck, Bool.and_eq_true]
  exact And.intro e301.down v302.down⟩

private def tail300 : List (List ℕ) := s301 :: tail301

private def v300 : PLift (traceCheck (fastF 12) 888 300 s300 tail300 = true) := ⟨by
  rw [tail300, traceCheck, Bool.and_eq_true]
  exact And.intro e300.down v301.down⟩

private def tail299 : List (List ℕ) := s300 :: tail300

private def v299 : PLift (traceCheck (fastF 12) 888 299 s299 tail299 = true) := ⟨by
  rw [tail299, traceCheck, Bool.and_eq_true]
  exact And.intro e299.down v300.down⟩

private def tail298 : List (List ℕ) := s299 :: tail299

private def v298 : PLift (traceCheck (fastF 12) 888 298 s298 tail298 = true) := ⟨by
  rw [tail298, traceCheck, Bool.and_eq_true]
  exact And.intro e298.down v299.down⟩

private def tail297 : List (List ℕ) := s298 :: tail298

private def v297 : PLift (traceCheck (fastF 12) 888 297 s297 tail297 = true) := ⟨by
  rw [tail297, traceCheck, Bool.and_eq_true]
  exact And.intro e297.down v298.down⟩

private def tail296 : List (List ℕ) := s297 :: tail297

private def v296 : PLift (traceCheck (fastF 12) 888 296 s296 tail296 = true) := ⟨by
  rw [tail296, traceCheck, Bool.and_eq_true]
  exact And.intro e296.down v297.down⟩

private def tail295 : List (List ℕ) := s296 :: tail296

private def v295 : PLift (traceCheck (fastF 12) 888 295 s295 tail295 = true) := ⟨by
  rw [tail295, traceCheck, Bool.and_eq_true]
  exact And.intro e295.down v296.down⟩

private def tail294 : List (List ℕ) := s295 :: tail295

private def v294 : PLift (traceCheck (fastF 12) 888 294 s294 tail294 = true) := ⟨by
  rw [tail294, traceCheck, Bool.and_eq_true]
  exact And.intro e294.down v295.down⟩

private def tail293 : List (List ℕ) := s294 :: tail294

private def v293 : PLift (traceCheck (fastF 12) 888 293 s293 tail293 = true) := ⟨by
  rw [tail293, traceCheck, Bool.and_eq_true]
  exact And.intro e293.down v294.down⟩

private def tail292 : List (List ℕ) := s293 :: tail293

private def v292 : PLift (traceCheck (fastF 12) 888 292 s292 tail292 = true) := ⟨by
  rw [tail292, traceCheck, Bool.and_eq_true]
  exact And.intro e292.down v293.down⟩

private def tail291 : List (List ℕ) := s292 :: tail292

private def v291 : PLift (traceCheck (fastF 12) 888 291 s291 tail291 = true) := ⟨by
  rw [tail291, traceCheck, Bool.and_eq_true]
  exact And.intro e291.down v292.down⟩

private def tail290 : List (List ℕ) := s291 :: tail291

private def v290 : PLift (traceCheck (fastF 12) 888 290 s290 tail290 = true) := ⟨by
  rw [tail290, traceCheck, Bool.and_eq_true]
  exact And.intro e290.down v291.down⟩

private def tail289 : List (List ℕ) := s290 :: tail290

private def v289 : PLift (traceCheck (fastF 12) 888 289 s289 tail289 = true) := ⟨by
  rw [tail289, traceCheck, Bool.and_eq_true]
  exact And.intro e289.down v290.down⟩

private def tail288 : List (List ℕ) := s289 :: tail289

private def v288 : PLift (traceCheck (fastF 12) 888 288 s288 tail288 = true) := ⟨by
  rw [tail288, traceCheck, Bool.and_eq_true]
  exact And.intro e288.down v289.down⟩

private def tail287 : List (List ℕ) := s288 :: tail288

private def v287 : PLift (traceCheck (fastF 12) 888 287 s287 tail287 = true) := ⟨by
  rw [tail287, traceCheck, Bool.and_eq_true]
  exact And.intro e287.down v288.down⟩

private def tail286 : List (List ℕ) := s287 :: tail287

private def v286 : PLift (traceCheck (fastF 12) 888 286 s286 tail286 = true) := ⟨by
  rw [tail286, traceCheck, Bool.and_eq_true]
  exact And.intro e286.down v287.down⟩

private def tail285 : List (List ℕ) := s286 :: tail286

private def v285 : PLift (traceCheck (fastF 12) 888 285 s285 tail285 = true) := ⟨by
  rw [tail285, traceCheck, Bool.and_eq_true]
  exact And.intro e285.down v286.down⟩

private def tail284 : List (List ℕ) := s285 :: tail285

private def v284 : PLift (traceCheck (fastF 12) 888 284 s284 tail284 = true) := ⟨by
  rw [tail284, traceCheck, Bool.and_eq_true]
  exact And.intro e284.down v285.down⟩

private def tail283 : List (List ℕ) := s284 :: tail284

private def v283 : PLift (traceCheck (fastF 12) 888 283 s283 tail283 = true) := ⟨by
  rw [tail283, traceCheck, Bool.and_eq_true]
  exact And.intro e283.down v284.down⟩

private def tail282 : List (List ℕ) := s283 :: tail283

private def v282 : PLift (traceCheck (fastF 12) 888 282 s282 tail282 = true) := ⟨by
  rw [tail282, traceCheck, Bool.and_eq_true]
  exact And.intro e282.down v283.down⟩

private def tail281 : List (List ℕ) := s282 :: tail282

private def v281 : PLift (traceCheck (fastF 12) 888 281 s281 tail281 = true) := ⟨by
  rw [tail281, traceCheck, Bool.and_eq_true]
  exact And.intro e281.down v282.down⟩

private def tail280 : List (List ℕ) := s281 :: tail281

private def v280 : PLift (traceCheck (fastF 12) 888 280 s280 tail280 = true) := ⟨by
  rw [tail280, traceCheck, Bool.and_eq_true]
  exact And.intro e280.down v281.down⟩

private def tail279 : List (List ℕ) := s280 :: tail280

private def v279 : PLift (traceCheck (fastF 12) 888 279 s279 tail279 = true) := ⟨by
  rw [tail279, traceCheck, Bool.and_eq_true]
  exact And.intro e279.down v280.down⟩

private def tail278 : List (List ℕ) := s279 :: tail279

private def v278 : PLift (traceCheck (fastF 12) 888 278 s278 tail278 = true) := ⟨by
  rw [tail278, traceCheck, Bool.and_eq_true]
  exact And.intro e278.down v279.down⟩

private def tail277 : List (List ℕ) := s278 :: tail278

private def v277 : PLift (traceCheck (fastF 12) 888 277 s277 tail277 = true) := ⟨by
  rw [tail277, traceCheck, Bool.and_eq_true]
  exact And.intro e277.down v278.down⟩

private def tail276 : List (List ℕ) := s277 :: tail277

private def v276 : PLift (traceCheck (fastF 12) 888 276 s276 tail276 = true) := ⟨by
  rw [tail276, traceCheck, Bool.and_eq_true]
  exact And.intro e276.down v277.down⟩

private def tail275 : List (List ℕ) := s276 :: tail276

private def v275 : PLift (traceCheck (fastF 12) 888 275 s275 tail275 = true) := ⟨by
  rw [tail275, traceCheck, Bool.and_eq_true]
  exact And.intro e275.down v276.down⟩

private def tail274 : List (List ℕ) := s275 :: tail275

private def v274 : PLift (traceCheck (fastF 12) 888 274 s274 tail274 = true) := ⟨by
  rw [tail274, traceCheck, Bool.and_eq_true]
  exact And.intro e274.down v275.down⟩

private def tail273 : List (List ℕ) := s274 :: tail274

private def v273 : PLift (traceCheck (fastF 12) 888 273 s273 tail273 = true) := ⟨by
  rw [tail273, traceCheck, Bool.and_eq_true]
  exact And.intro e273.down v274.down⟩

private def tail272 : List (List ℕ) := s273 :: tail273

private def v272 : PLift (traceCheck (fastF 12) 888 272 s272 tail272 = true) := ⟨by
  rw [tail272, traceCheck, Bool.and_eq_true]
  exact And.intro e272.down v273.down⟩

private def tail271 : List (List ℕ) := s272 :: tail272

private def v271 : PLift (traceCheck (fastF 12) 888 271 s271 tail271 = true) := ⟨by
  rw [tail271, traceCheck, Bool.and_eq_true]
  exact And.intro e271.down v272.down⟩

private def tail270 : List (List ℕ) := s271 :: tail271

private def v270 : PLift (traceCheck (fastF 12) 888 270 s270 tail270 = true) := ⟨by
  rw [tail270, traceCheck, Bool.and_eq_true]
  exact And.intro e270.down v271.down⟩

private def tail269 : List (List ℕ) := s270 :: tail270

private def v269 : PLift (traceCheck (fastF 12) 888 269 s269 tail269 = true) := ⟨by
  rw [tail269, traceCheck, Bool.and_eq_true]
  exact And.intro e269.down v270.down⟩

private def tail268 : List (List ℕ) := s269 :: tail269

private def v268 : PLift (traceCheck (fastF 12) 888 268 s268 tail268 = true) := ⟨by
  rw [tail268, traceCheck, Bool.and_eq_true]
  exact And.intro e268.down v269.down⟩

private def tail267 : List (List ℕ) := s268 :: tail268

private def v267 : PLift (traceCheck (fastF 12) 888 267 s267 tail267 = true) := ⟨by
  rw [tail267, traceCheck, Bool.and_eq_true]
  exact And.intro e267.down v268.down⟩

private def tail266 : List (List ℕ) := s267 :: tail267

private def v266 : PLift (traceCheck (fastF 12) 888 266 s266 tail266 = true) := ⟨by
  rw [tail266, traceCheck, Bool.and_eq_true]
  exact And.intro e266.down v267.down⟩

private def tail265 : List (List ℕ) := s266 :: tail266

private def v265 : PLift (traceCheck (fastF 12) 888 265 s265 tail265 = true) := ⟨by
  rw [tail265, traceCheck, Bool.and_eq_true]
  exact And.intro e265.down v266.down⟩

private def tail264 : List (List ℕ) := s265 :: tail265

private def v264 : PLift (traceCheck (fastF 12) 888 264 s264 tail264 = true) := ⟨by
  rw [tail264, traceCheck, Bool.and_eq_true]
  exact And.intro e264.down v265.down⟩

private def tail263 : List (List ℕ) := s264 :: tail264

private def v263 : PLift (traceCheck (fastF 12) 888 263 s263 tail263 = true) := ⟨by
  rw [tail263, traceCheck, Bool.and_eq_true]
  exact And.intro e263.down v264.down⟩

private def tail262 : List (List ℕ) := s263 :: tail263

private def v262 : PLift (traceCheck (fastF 12) 888 262 s262 tail262 = true) := ⟨by
  rw [tail262, traceCheck, Bool.and_eq_true]
  exact And.intro e262.down v263.down⟩

private def tail261 : List (List ℕ) := s262 :: tail262

private def v261 : PLift (traceCheck (fastF 12) 888 261 s261 tail261 = true) := ⟨by
  rw [tail261, traceCheck, Bool.and_eq_true]
  exact And.intro e261.down v262.down⟩

private def tail260 : List (List ℕ) := s261 :: tail261

private def v260 : PLift (traceCheck (fastF 12) 888 260 s260 tail260 = true) := ⟨by
  rw [tail260, traceCheck, Bool.and_eq_true]
  exact And.intro e260.down v261.down⟩

private def tail259 : List (List ℕ) := s260 :: tail260

private def v259 : PLift (traceCheck (fastF 12) 888 259 s259 tail259 = true) := ⟨by
  rw [tail259, traceCheck, Bool.and_eq_true]
  exact And.intro e259.down v260.down⟩

private def tail258 : List (List ℕ) := s259 :: tail259

private def v258 : PLift (traceCheck (fastF 12) 888 258 s258 tail258 = true) := ⟨by
  rw [tail258, traceCheck, Bool.and_eq_true]
  exact And.intro e258.down v259.down⟩

private def tail257 : List (List ℕ) := s258 :: tail258

private def v257 : PLift (traceCheck (fastF 12) 888 257 s257 tail257 = true) := ⟨by
  rw [tail257, traceCheck, Bool.and_eq_true]
  exact And.intro e257.down v258.down⟩

private def tail256 : List (List ℕ) := s257 :: tail257

private def v256 : PLift (traceCheck (fastF 12) 888 256 s256 tail256 = true) := ⟨by
  rw [tail256, traceCheck, Bool.and_eq_true]
  exact And.intro e256.down v257.down⟩

private def tail255 : List (List ℕ) := s256 :: tail256

private def v255 : PLift (traceCheck (fastF 12) 888 255 s255 tail255 = true) := ⟨by
  rw [tail255, traceCheck, Bool.and_eq_true]
  exact And.intro e255.down v256.down⟩

private def tail254 : List (List ℕ) := s255 :: tail255

private def v254 : PLift (traceCheck (fastF 12) 888 254 s254 tail254 = true) := ⟨by
  rw [tail254, traceCheck, Bool.and_eq_true]
  exact And.intro e254.down v255.down⟩

private def tail253 : List (List ℕ) := s254 :: tail254

private def v253 : PLift (traceCheck (fastF 12) 888 253 s253 tail253 = true) := ⟨by
  rw [tail253, traceCheck, Bool.and_eq_true]
  exact And.intro e253.down v254.down⟩

private def tail252 : List (List ℕ) := s253 :: tail253

private def v252 : PLift (traceCheck (fastF 12) 888 252 s252 tail252 = true) := ⟨by
  rw [tail252, traceCheck, Bool.and_eq_true]
  exact And.intro e252.down v253.down⟩

private def tail251 : List (List ℕ) := s252 :: tail252

private def v251 : PLift (traceCheck (fastF 12) 888 251 s251 tail251 = true) := ⟨by
  rw [tail251, traceCheck, Bool.and_eq_true]
  exact And.intro e251.down v252.down⟩

private def tail250 : List (List ℕ) := s251 :: tail251

private def v250 : PLift (traceCheck (fastF 12) 888 250 s250 tail250 = true) := ⟨by
  rw [tail250, traceCheck, Bool.and_eq_true]
  exact And.intro e250.down v251.down⟩

private def tail249 : List (List ℕ) := s250 :: tail250

private def v249 : PLift (traceCheck (fastF 12) 888 249 s249 tail249 = true) := ⟨by
  rw [tail249, traceCheck, Bool.and_eq_true]
  exact And.intro e249.down v250.down⟩

private def tail248 : List (List ℕ) := s249 :: tail249

private def v248 : PLift (traceCheck (fastF 12) 888 248 s248 tail248 = true) := ⟨by
  rw [tail248, traceCheck, Bool.and_eq_true]
  exact And.intro e248.down v249.down⟩

private def tail247 : List (List ℕ) := s248 :: tail248

private def v247 : PLift (traceCheck (fastF 12) 888 247 s247 tail247 = true) := ⟨by
  rw [tail247, traceCheck, Bool.and_eq_true]
  exact And.intro e247.down v248.down⟩

private def tail246 : List (List ℕ) := s247 :: tail247

private def v246 : PLift (traceCheck (fastF 12) 888 246 s246 tail246 = true) := ⟨by
  rw [tail246, traceCheck, Bool.and_eq_true]
  exact And.intro e246.down v247.down⟩

private def tail245 : List (List ℕ) := s246 :: tail246

private def v245 : PLift (traceCheck (fastF 12) 888 245 s245 tail245 = true) := ⟨by
  rw [tail245, traceCheck, Bool.and_eq_true]
  exact And.intro e245.down v246.down⟩

private def tail244 : List (List ℕ) := s245 :: tail245

private def v244 : PLift (traceCheck (fastF 12) 888 244 s244 tail244 = true) := ⟨by
  rw [tail244, traceCheck, Bool.and_eq_true]
  exact And.intro e244.down v245.down⟩

private def tail243 : List (List ℕ) := s244 :: tail244

private def v243 : PLift (traceCheck (fastF 12) 888 243 s243 tail243 = true) := ⟨by
  rw [tail243, traceCheck, Bool.and_eq_true]
  exact And.intro e243.down v244.down⟩

private def tail242 : List (List ℕ) := s243 :: tail243

private def v242 : PLift (traceCheck (fastF 12) 888 242 s242 tail242 = true) := ⟨by
  rw [tail242, traceCheck, Bool.and_eq_true]
  exact And.intro e242.down v243.down⟩

private def tail241 : List (List ℕ) := s242 :: tail242

private def v241 : PLift (traceCheck (fastF 12) 888 241 s241 tail241 = true) := ⟨by
  rw [tail241, traceCheck, Bool.and_eq_true]
  exact And.intro e241.down v242.down⟩

private def tail240 : List (List ℕ) := s241 :: tail241

private def v240 : PLift (traceCheck (fastF 12) 888 240 s240 tail240 = true) := ⟨by
  rw [tail240, traceCheck, Bool.and_eq_true]
  exact And.intro e240.down v241.down⟩

private def tail239 : List (List ℕ) := s240 :: tail240

private def v239 : PLift (traceCheck (fastF 12) 888 239 s239 tail239 = true) := ⟨by
  rw [tail239, traceCheck, Bool.and_eq_true]
  exact And.intro e239.down v240.down⟩

private def tail238 : List (List ℕ) := s239 :: tail239

private def v238 : PLift (traceCheck (fastF 12) 888 238 s238 tail238 = true) := ⟨by
  rw [tail238, traceCheck, Bool.and_eq_true]
  exact And.intro e238.down v239.down⟩

private def tail237 : List (List ℕ) := s238 :: tail238

private def v237 : PLift (traceCheck (fastF 12) 888 237 s237 tail237 = true) := ⟨by
  rw [tail237, traceCheck, Bool.and_eq_true]
  exact And.intro e237.down v238.down⟩

private def tail236 : List (List ℕ) := s237 :: tail237

private def v236 : PLift (traceCheck (fastF 12) 888 236 s236 tail236 = true) := ⟨by
  rw [tail236, traceCheck, Bool.and_eq_true]
  exact And.intro e236.down v237.down⟩

private def tail235 : List (List ℕ) := s236 :: tail236

private def v235 : PLift (traceCheck (fastF 12) 888 235 s235 tail235 = true) := ⟨by
  rw [tail235, traceCheck, Bool.and_eq_true]
  exact And.intro e235.down v236.down⟩

private def tail234 : List (List ℕ) := s235 :: tail235

private def v234 : PLift (traceCheck (fastF 12) 888 234 s234 tail234 = true) := ⟨by
  rw [tail234, traceCheck, Bool.and_eq_true]
  exact And.intro e234.down v235.down⟩

private def tail233 : List (List ℕ) := s234 :: tail234

private def v233 : PLift (traceCheck (fastF 12) 888 233 s233 tail233 = true) := ⟨by
  rw [tail233, traceCheck, Bool.and_eq_true]
  exact And.intro e233.down v234.down⟩

private def tail232 : List (List ℕ) := s233 :: tail233

private def v232 : PLift (traceCheck (fastF 12) 888 232 s232 tail232 = true) := ⟨by
  rw [tail232, traceCheck, Bool.and_eq_true]
  exact And.intro e232.down v233.down⟩

private def tail231 : List (List ℕ) := s232 :: tail232

private def v231 : PLift (traceCheck (fastF 12) 888 231 s231 tail231 = true) := ⟨by
  rw [tail231, traceCheck, Bool.and_eq_true]
  exact And.intro e231.down v232.down⟩

private def tail230 : List (List ℕ) := s231 :: tail231

private def v230 : PLift (traceCheck (fastF 12) 888 230 s230 tail230 = true) := ⟨by
  rw [tail230, traceCheck, Bool.and_eq_true]
  exact And.intro e230.down v231.down⟩

private def tail229 : List (List ℕ) := s230 :: tail230

private def v229 : PLift (traceCheck (fastF 12) 888 229 s229 tail229 = true) := ⟨by
  rw [tail229, traceCheck, Bool.and_eq_true]
  exact And.intro e229.down v230.down⟩

private def tail228 : List (List ℕ) := s229 :: tail229

private def v228 : PLift (traceCheck (fastF 12) 888 228 s228 tail228 = true) := ⟨by
  rw [tail228, traceCheck, Bool.and_eq_true]
  exact And.intro e228.down v229.down⟩

private def tail227 : List (List ℕ) := s228 :: tail228

private def v227 : PLift (traceCheck (fastF 12) 888 227 s227 tail227 = true) := ⟨by
  rw [tail227, traceCheck, Bool.and_eq_true]
  exact And.intro e227.down v228.down⟩

private def tail226 : List (List ℕ) := s227 :: tail227

private def v226 : PLift (traceCheck (fastF 12) 888 226 s226 tail226 = true) := ⟨by
  rw [tail226, traceCheck, Bool.and_eq_true]
  exact And.intro e226.down v227.down⟩

private def tail225 : List (List ℕ) := s226 :: tail226

private def v225 : PLift (traceCheck (fastF 12) 888 225 s225 tail225 = true) := ⟨by
  rw [tail225, traceCheck, Bool.and_eq_true]
  exact And.intro e225.down v226.down⟩

private def tail224 : List (List ℕ) := s225 :: tail225

private def v224 : PLift (traceCheck (fastF 12) 888 224 s224 tail224 = true) := ⟨by
  rw [tail224, traceCheck, Bool.and_eq_true]
  exact And.intro e224.down v225.down⟩

private def tail223 : List (List ℕ) := s224 :: tail224

private def v223 : PLift (traceCheck (fastF 12) 888 223 s223 tail223 = true) := ⟨by
  rw [tail223, traceCheck, Bool.and_eq_true]
  exact And.intro e223.down v224.down⟩

private def tail222 : List (List ℕ) := s223 :: tail223

private def v222 : PLift (traceCheck (fastF 12) 888 222 s222 tail222 = true) := ⟨by
  rw [tail222, traceCheck, Bool.and_eq_true]
  exact And.intro e222.down v223.down⟩

private def tail221 : List (List ℕ) := s222 :: tail222

private def v221 : PLift (traceCheck (fastF 12) 888 221 s221 tail221 = true) := ⟨by
  rw [tail221, traceCheck, Bool.and_eq_true]
  exact And.intro e221.down v222.down⟩

private def tail220 : List (List ℕ) := s221 :: tail221

private def v220 : PLift (traceCheck (fastF 12) 888 220 s220 tail220 = true) := ⟨by
  rw [tail220, traceCheck, Bool.and_eq_true]
  exact And.intro e220.down v221.down⟩

private def tail219 : List (List ℕ) := s220 :: tail220

private def v219 : PLift (traceCheck (fastF 12) 888 219 s219 tail219 = true) := ⟨by
  rw [tail219, traceCheck, Bool.and_eq_true]
  exact And.intro e219.down v220.down⟩

private def tail218 : List (List ℕ) := s219 :: tail219

private def v218 : PLift (traceCheck (fastF 12) 888 218 s218 tail218 = true) := ⟨by
  rw [tail218, traceCheck, Bool.and_eq_true]
  exact And.intro e218.down v219.down⟩

private def tail217 : List (List ℕ) := s218 :: tail218

private def v217 : PLift (traceCheck (fastF 12) 888 217 s217 tail217 = true) := ⟨by
  rw [tail217, traceCheck, Bool.and_eq_true]
  exact And.intro e217.down v218.down⟩

private def tail216 : List (List ℕ) := s217 :: tail217

private def v216 : PLift (traceCheck (fastF 12) 888 216 s216 tail216 = true) := ⟨by
  rw [tail216, traceCheck, Bool.and_eq_true]
  exact And.intro e216.down v217.down⟩

private def tail215 : List (List ℕ) := s216 :: tail216

private def v215 : PLift (traceCheck (fastF 12) 888 215 s215 tail215 = true) := ⟨by
  rw [tail215, traceCheck, Bool.and_eq_true]
  exact And.intro e215.down v216.down⟩

private def tail214 : List (List ℕ) := s215 :: tail215

private def v214 : PLift (traceCheck (fastF 12) 888 214 s214 tail214 = true) := ⟨by
  rw [tail214, traceCheck, Bool.and_eq_true]
  exact And.intro e214.down v215.down⟩

private def tail213 : List (List ℕ) := s214 :: tail214

private def v213 : PLift (traceCheck (fastF 12) 888 213 s213 tail213 = true) := ⟨by
  rw [tail213, traceCheck, Bool.and_eq_true]
  exact And.intro e213.down v214.down⟩

private def tail212 : List (List ℕ) := s213 :: tail213

private def v212 : PLift (traceCheck (fastF 12) 888 212 s212 tail212 = true) := ⟨by
  rw [tail212, traceCheck, Bool.and_eq_true]
  exact And.intro e212.down v213.down⟩

private def tail211 : List (List ℕ) := s212 :: tail212

private def v211 : PLift (traceCheck (fastF 12) 888 211 s211 tail211 = true) := ⟨by
  rw [tail211, traceCheck, Bool.and_eq_true]
  exact And.intro e211.down v212.down⟩

private def tail210 : List (List ℕ) := s211 :: tail211

private def v210 : PLift (traceCheck (fastF 12) 888 210 s210 tail210 = true) := ⟨by
  rw [tail210, traceCheck, Bool.and_eq_true]
  exact And.intro e210.down v211.down⟩

private def tail209 : List (List ℕ) := s210 :: tail210

private def v209 : PLift (traceCheck (fastF 12) 888 209 s209 tail209 = true) := ⟨by
  rw [tail209, traceCheck, Bool.and_eq_true]
  exact And.intro e209.down v210.down⟩

private def tail208 : List (List ℕ) := s209 :: tail209

private def v208 : PLift (traceCheck (fastF 12) 888 208 s208 tail208 = true) := ⟨by
  rw [tail208, traceCheck, Bool.and_eq_true]
  exact And.intro e208.down v209.down⟩

private def tail207 : List (List ℕ) := s208 :: tail208

private def v207 : PLift (traceCheck (fastF 12) 888 207 s207 tail207 = true) := ⟨by
  rw [tail207, traceCheck, Bool.and_eq_true]
  exact And.intro e207.down v208.down⟩

private def tail206 : List (List ℕ) := s207 :: tail207

private def v206 : PLift (traceCheck (fastF 12) 888 206 s206 tail206 = true) := ⟨by
  rw [tail206, traceCheck, Bool.and_eq_true]
  exact And.intro e206.down v207.down⟩

private def tail205 : List (List ℕ) := s206 :: tail206

private def v205 : PLift (traceCheck (fastF 12) 888 205 s205 tail205 = true) := ⟨by
  rw [tail205, traceCheck, Bool.and_eq_true]
  exact And.intro e205.down v206.down⟩

private def tail204 : List (List ℕ) := s205 :: tail205

private def v204 : PLift (traceCheck (fastF 12) 888 204 s204 tail204 = true) := ⟨by
  rw [tail204, traceCheck, Bool.and_eq_true]
  exact And.intro e204.down v205.down⟩

private def tail203 : List (List ℕ) := s204 :: tail204

private def v203 : PLift (traceCheck (fastF 12) 888 203 s203 tail203 = true) := ⟨by
  rw [tail203, traceCheck, Bool.and_eq_true]
  exact And.intro e203.down v204.down⟩

private def tail202 : List (List ℕ) := s203 :: tail203

private def v202 : PLift (traceCheck (fastF 12) 888 202 s202 tail202 = true) := ⟨by
  rw [tail202, traceCheck, Bool.and_eq_true]
  exact And.intro e202.down v203.down⟩

private def tail201 : List (List ℕ) := s202 :: tail202

private def v201 : PLift (traceCheck (fastF 12) 888 201 s201 tail201 = true) := ⟨by
  rw [tail201, traceCheck, Bool.and_eq_true]
  exact And.intro e201.down v202.down⟩

private def tail200 : List (List ℕ) := s201 :: tail201

private def v200 : PLift (traceCheck (fastF 12) 888 200 s200 tail200 = true) := ⟨by
  rw [tail200, traceCheck, Bool.and_eq_true]
  exact And.intro e200.down v201.down⟩

private def tail199 : List (List ℕ) := s200 :: tail200

private def v199 : PLift (traceCheck (fastF 12) 888 199 s199 tail199 = true) := ⟨by
  rw [tail199, traceCheck, Bool.and_eq_true]
  exact And.intro e199.down v200.down⟩

private def tail198 : List (List ℕ) := s199 :: tail199

private def v198 : PLift (traceCheck (fastF 12) 888 198 s198 tail198 = true) := ⟨by
  rw [tail198, traceCheck, Bool.and_eq_true]
  exact And.intro e198.down v199.down⟩

private def tail197 : List (List ℕ) := s198 :: tail198

private def v197 : PLift (traceCheck (fastF 12) 888 197 s197 tail197 = true) := ⟨by
  rw [tail197, traceCheck, Bool.and_eq_true]
  exact And.intro e197.down v198.down⟩

private def tail196 : List (List ℕ) := s197 :: tail197

private def v196 : PLift (traceCheck (fastF 12) 888 196 s196 tail196 = true) := ⟨by
  rw [tail196, traceCheck, Bool.and_eq_true]
  exact And.intro e196.down v197.down⟩

private def tail195 : List (List ℕ) := s196 :: tail196

private def v195 : PLift (traceCheck (fastF 12) 888 195 s195 tail195 = true) := ⟨by
  rw [tail195, traceCheck, Bool.and_eq_true]
  exact And.intro e195.down v196.down⟩

private def tail194 : List (List ℕ) := s195 :: tail195

private def v194 : PLift (traceCheck (fastF 12) 888 194 s194 tail194 = true) := ⟨by
  rw [tail194, traceCheck, Bool.and_eq_true]
  exact And.intro e194.down v195.down⟩

private def tail193 : List (List ℕ) := s194 :: tail194

private def v193 : PLift (traceCheck (fastF 12) 888 193 s193 tail193 = true) := ⟨by
  rw [tail193, traceCheck, Bool.and_eq_true]
  exact And.intro e193.down v194.down⟩

private def tail192 : List (List ℕ) := s193 :: tail193

private def v192 : PLift (traceCheck (fastF 12) 888 192 s192 tail192 = true) := ⟨by
  rw [tail192, traceCheck, Bool.and_eq_true]
  exact And.intro e192.down v193.down⟩

private def tail191 : List (List ℕ) := s192 :: tail192

private def v191 : PLift (traceCheck (fastF 12) 888 191 s191 tail191 = true) := ⟨by
  rw [tail191, traceCheck, Bool.and_eq_true]
  exact And.intro e191.down v192.down⟩

private def tail190 : List (List ℕ) := s191 :: tail191

private def v190 : PLift (traceCheck (fastF 12) 888 190 s190 tail190 = true) := ⟨by
  rw [tail190, traceCheck, Bool.and_eq_true]
  exact And.intro e190.down v191.down⟩

private def tail189 : List (List ℕ) := s190 :: tail190

private def v189 : PLift (traceCheck (fastF 12) 888 189 s189 tail189 = true) := ⟨by
  rw [tail189, traceCheck, Bool.and_eq_true]
  exact And.intro e189.down v190.down⟩

private def tail188 : List (List ℕ) := s189 :: tail189

private def v188 : PLift (traceCheck (fastF 12) 888 188 s188 tail188 = true) := ⟨by
  rw [tail188, traceCheck, Bool.and_eq_true]
  exact And.intro e188.down v189.down⟩

private def tail187 : List (List ℕ) := s188 :: tail188

private def v187 : PLift (traceCheck (fastF 12) 888 187 s187 tail187 = true) := ⟨by
  rw [tail187, traceCheck, Bool.and_eq_true]
  exact And.intro e187.down v188.down⟩

private def tail186 : List (List ℕ) := s187 :: tail187

private def v186 : PLift (traceCheck (fastF 12) 888 186 s186 tail186 = true) := ⟨by
  rw [tail186, traceCheck, Bool.and_eq_true]
  exact And.intro e186.down v187.down⟩

private def tail185 : List (List ℕ) := s186 :: tail186

private def v185 : PLift (traceCheck (fastF 12) 888 185 s185 tail185 = true) := ⟨by
  rw [tail185, traceCheck, Bool.and_eq_true]
  exact And.intro e185.down v186.down⟩

private def tail184 : List (List ℕ) := s185 :: tail185

private def v184 : PLift (traceCheck (fastF 12) 888 184 s184 tail184 = true) := ⟨by
  rw [tail184, traceCheck, Bool.and_eq_true]
  exact And.intro e184.down v185.down⟩

private def tail183 : List (List ℕ) := s184 :: tail184

private def v183 : PLift (traceCheck (fastF 12) 888 183 s183 tail183 = true) := ⟨by
  rw [tail183, traceCheck, Bool.and_eq_true]
  exact And.intro e183.down v184.down⟩

private def tail182 : List (List ℕ) := s183 :: tail183

private def v182 : PLift (traceCheck (fastF 12) 888 182 s182 tail182 = true) := ⟨by
  rw [tail182, traceCheck, Bool.and_eq_true]
  exact And.intro e182.down v183.down⟩

private def tail181 : List (List ℕ) := s182 :: tail182

private def v181 : PLift (traceCheck (fastF 12) 888 181 s181 tail181 = true) := ⟨by
  rw [tail181, traceCheck, Bool.and_eq_true]
  exact And.intro e181.down v182.down⟩

private def tail180 : List (List ℕ) := s181 :: tail181

private def v180 : PLift (traceCheck (fastF 12) 888 180 s180 tail180 = true) := ⟨by
  rw [tail180, traceCheck, Bool.and_eq_true]
  exact And.intro e180.down v181.down⟩

private def tail179 : List (List ℕ) := s180 :: tail180

private def v179 : PLift (traceCheck (fastF 12) 888 179 s179 tail179 = true) := ⟨by
  rw [tail179, traceCheck, Bool.and_eq_true]
  exact And.intro e179.down v180.down⟩

private def tail178 : List (List ℕ) := s179 :: tail179

private def v178 : PLift (traceCheck (fastF 12) 888 178 s178 tail178 = true) := ⟨by
  rw [tail178, traceCheck, Bool.and_eq_true]
  exact And.intro e178.down v179.down⟩

private def tail177 : List (List ℕ) := s178 :: tail178

private def v177 : PLift (traceCheck (fastF 12) 888 177 s177 tail177 = true) := ⟨by
  rw [tail177, traceCheck, Bool.and_eq_true]
  exact And.intro e177.down v178.down⟩

private def tail176 : List (List ℕ) := s177 :: tail177

private def v176 : PLift (traceCheck (fastF 12) 888 176 s176 tail176 = true) := ⟨by
  rw [tail176, traceCheck, Bool.and_eq_true]
  exact And.intro e176.down v177.down⟩

private def tail175 : List (List ℕ) := s176 :: tail176

private def v175 : PLift (traceCheck (fastF 12) 888 175 s175 tail175 = true) := ⟨by
  rw [tail175, traceCheck, Bool.and_eq_true]
  exact And.intro e175.down v176.down⟩

private def tail174 : List (List ℕ) := s175 :: tail175

private def v174 : PLift (traceCheck (fastF 12) 888 174 s174 tail174 = true) := ⟨by
  rw [tail174, traceCheck, Bool.and_eq_true]
  exact And.intro e174.down v175.down⟩

private def tail173 : List (List ℕ) := s174 :: tail174

private def v173 : PLift (traceCheck (fastF 12) 888 173 s173 tail173 = true) := ⟨by
  rw [tail173, traceCheck, Bool.and_eq_true]
  exact And.intro e173.down v174.down⟩

private def tail172 : List (List ℕ) := s173 :: tail173

private def v172 : PLift (traceCheck (fastF 12) 888 172 s172 tail172 = true) := ⟨by
  rw [tail172, traceCheck, Bool.and_eq_true]
  exact And.intro e172.down v173.down⟩

private def tail171 : List (List ℕ) := s172 :: tail172

private def v171 : PLift (traceCheck (fastF 12) 888 171 s171 tail171 = true) := ⟨by
  rw [tail171, traceCheck, Bool.and_eq_true]
  exact And.intro e171.down v172.down⟩

private def tail170 : List (List ℕ) := s171 :: tail171

private def v170 : PLift (traceCheck (fastF 12) 888 170 s170 tail170 = true) := ⟨by
  rw [tail170, traceCheck, Bool.and_eq_true]
  exact And.intro e170.down v171.down⟩

private def tail169 : List (List ℕ) := s170 :: tail170

private def v169 : PLift (traceCheck (fastF 12) 888 169 s169 tail169 = true) := ⟨by
  rw [tail169, traceCheck, Bool.and_eq_true]
  exact And.intro e169.down v170.down⟩

private def tail168 : List (List ℕ) := s169 :: tail169

private def v168 : PLift (traceCheck (fastF 12) 888 168 s168 tail168 = true) := ⟨by
  rw [tail168, traceCheck, Bool.and_eq_true]
  exact And.intro e168.down v169.down⟩

private def tail167 : List (List ℕ) := s168 :: tail168

private def v167 : PLift (traceCheck (fastF 12) 888 167 s167 tail167 = true) := ⟨by
  rw [tail167, traceCheck, Bool.and_eq_true]
  exact And.intro e167.down v168.down⟩

private def tail166 : List (List ℕ) := s167 :: tail167

private def v166 : PLift (traceCheck (fastF 12) 888 166 s166 tail166 = true) := ⟨by
  rw [tail166, traceCheck, Bool.and_eq_true]
  exact And.intro e166.down v167.down⟩

private def tail165 : List (List ℕ) := s166 :: tail166

private def v165 : PLift (traceCheck (fastF 12) 888 165 s165 tail165 = true) := ⟨by
  rw [tail165, traceCheck, Bool.and_eq_true]
  exact And.intro e165.down v166.down⟩

private def tail164 : List (List ℕ) := s165 :: tail165

private def v164 : PLift (traceCheck (fastF 12) 888 164 s164 tail164 = true) := ⟨by
  rw [tail164, traceCheck, Bool.and_eq_true]
  exact And.intro e164.down v165.down⟩

private def tail163 : List (List ℕ) := s164 :: tail164

private def v163 : PLift (traceCheck (fastF 12) 888 163 s163 tail163 = true) := ⟨by
  rw [tail163, traceCheck, Bool.and_eq_true]
  exact And.intro e163.down v164.down⟩

private def tail162 : List (List ℕ) := s163 :: tail163

private def v162 : PLift (traceCheck (fastF 12) 888 162 s162 tail162 = true) := ⟨by
  rw [tail162, traceCheck, Bool.and_eq_true]
  exact And.intro e162.down v163.down⟩

private def tail161 : List (List ℕ) := s162 :: tail162

private def v161 : PLift (traceCheck (fastF 12) 888 161 s161 tail161 = true) := ⟨by
  rw [tail161, traceCheck, Bool.and_eq_true]
  exact And.intro e161.down v162.down⟩

private def tail160 : List (List ℕ) := s161 :: tail161

private def v160 : PLift (traceCheck (fastF 12) 888 160 s160 tail160 = true) := ⟨by
  rw [tail160, traceCheck, Bool.and_eq_true]
  exact And.intro e160.down v161.down⟩

private def tail159 : List (List ℕ) := s160 :: tail160

private def v159 : PLift (traceCheck (fastF 12) 888 159 s159 tail159 = true) := ⟨by
  rw [tail159, traceCheck, Bool.and_eq_true]
  exact And.intro e159.down v160.down⟩

private def tail158 : List (List ℕ) := s159 :: tail159

private def v158 : PLift (traceCheck (fastF 12) 888 158 s158 tail158 = true) := ⟨by
  rw [tail158, traceCheck, Bool.and_eq_true]
  exact And.intro e158.down v159.down⟩

private def tail157 : List (List ℕ) := s158 :: tail158

private def v157 : PLift (traceCheck (fastF 12) 888 157 s157 tail157 = true) := ⟨by
  rw [tail157, traceCheck, Bool.and_eq_true]
  exact And.intro e157.down v158.down⟩

private def tail156 : List (List ℕ) := s157 :: tail157

private def v156 : PLift (traceCheck (fastF 12) 888 156 s156 tail156 = true) := ⟨by
  rw [tail156, traceCheck, Bool.and_eq_true]
  exact And.intro e156.down v157.down⟩

private def tail155 : List (List ℕ) := s156 :: tail156

private def v155 : PLift (traceCheck (fastF 12) 888 155 s155 tail155 = true) := ⟨by
  rw [tail155, traceCheck, Bool.and_eq_true]
  exact And.intro e155.down v156.down⟩

private def tail154 : List (List ℕ) := s155 :: tail155

private def v154 : PLift (traceCheck (fastF 12) 888 154 s154 tail154 = true) := ⟨by
  rw [tail154, traceCheck, Bool.and_eq_true]
  exact And.intro e154.down v155.down⟩

private def tail153 : List (List ℕ) := s154 :: tail154

private def v153 : PLift (traceCheck (fastF 12) 888 153 s153 tail153 = true) := ⟨by
  rw [tail153, traceCheck, Bool.and_eq_true]
  exact And.intro e153.down v154.down⟩

private def tail152 : List (List ℕ) := s153 :: tail153

private def v152 : PLift (traceCheck (fastF 12) 888 152 s152 tail152 = true) := ⟨by
  rw [tail152, traceCheck, Bool.and_eq_true]
  exact And.intro e152.down v153.down⟩

private def tail151 : List (List ℕ) := s152 :: tail152

private def v151 : PLift (traceCheck (fastF 12) 888 151 s151 tail151 = true) := ⟨by
  rw [tail151, traceCheck, Bool.and_eq_true]
  exact And.intro e151.down v152.down⟩

private def tail150 : List (List ℕ) := s151 :: tail151

private def v150 : PLift (traceCheck (fastF 12) 888 150 s150 tail150 = true) := ⟨by
  rw [tail150, traceCheck, Bool.and_eq_true]
  exact And.intro e150.down v151.down⟩

private def tail149 : List (List ℕ) := s150 :: tail150

private def v149 : PLift (traceCheck (fastF 12) 888 149 s149 tail149 = true) := ⟨by
  rw [tail149, traceCheck, Bool.and_eq_true]
  exact And.intro e149.down v150.down⟩

private def tail148 : List (List ℕ) := s149 :: tail149

private def v148 : PLift (traceCheck (fastF 12) 888 148 s148 tail148 = true) := ⟨by
  rw [tail148, traceCheck, Bool.and_eq_true]
  exact And.intro e148.down v149.down⟩

private def tail147 : List (List ℕ) := s148 :: tail148

private def v147 : PLift (traceCheck (fastF 12) 888 147 s147 tail147 = true) := ⟨by
  rw [tail147, traceCheck, Bool.and_eq_true]
  exact And.intro e147.down v148.down⟩

private def tail146 : List (List ℕ) := s147 :: tail147

private def v146 : PLift (traceCheck (fastF 12) 888 146 s146 tail146 = true) := ⟨by
  rw [tail146, traceCheck, Bool.and_eq_true]
  exact And.intro e146.down v147.down⟩

private def tail145 : List (List ℕ) := s146 :: tail146

private def v145 : PLift (traceCheck (fastF 12) 888 145 s145 tail145 = true) := ⟨by
  rw [tail145, traceCheck, Bool.and_eq_true]
  exact And.intro e145.down v146.down⟩

private def tail144 : List (List ℕ) := s145 :: tail145

private def v144 : PLift (traceCheck (fastF 12) 888 144 s144 tail144 = true) := ⟨by
  rw [tail144, traceCheck, Bool.and_eq_true]
  exact And.intro e144.down v145.down⟩

private def tail143 : List (List ℕ) := s144 :: tail144

private def v143 : PLift (traceCheck (fastF 12) 888 143 s143 tail143 = true) := ⟨by
  rw [tail143, traceCheck, Bool.and_eq_true]
  exact And.intro e143.down v144.down⟩

private def tail142 : List (List ℕ) := s143 :: tail143

private def v142 : PLift (traceCheck (fastF 12) 888 142 s142 tail142 = true) := ⟨by
  rw [tail142, traceCheck, Bool.and_eq_true]
  exact And.intro e142.down v143.down⟩

private def tail141 : List (List ℕ) := s142 :: tail142

private def v141 : PLift (traceCheck (fastF 12) 888 141 s141 tail141 = true) := ⟨by
  rw [tail141, traceCheck, Bool.and_eq_true]
  exact And.intro e141.down v142.down⟩

private def tail140 : List (List ℕ) := s141 :: tail141

private def v140 : PLift (traceCheck (fastF 12) 888 140 s140 tail140 = true) := ⟨by
  rw [tail140, traceCheck, Bool.and_eq_true]
  exact And.intro e140.down v141.down⟩

private def tail139 : List (List ℕ) := s140 :: tail140

private def v139 : PLift (traceCheck (fastF 12) 888 139 s139 tail139 = true) := ⟨by
  rw [tail139, traceCheck, Bool.and_eq_true]
  exact And.intro e139.down v140.down⟩

private def tail138 : List (List ℕ) := s139 :: tail139

private def v138 : PLift (traceCheck (fastF 12) 888 138 s138 tail138 = true) := ⟨by
  rw [tail138, traceCheck, Bool.and_eq_true]
  exact And.intro e138.down v139.down⟩

private def tail137 : List (List ℕ) := s138 :: tail138

private def v137 : PLift (traceCheck (fastF 12) 888 137 s137 tail137 = true) := ⟨by
  rw [tail137, traceCheck, Bool.and_eq_true]
  exact And.intro e137.down v138.down⟩

private def tail136 : List (List ℕ) := s137 :: tail137

private def v136 : PLift (traceCheck (fastF 12) 888 136 s136 tail136 = true) := ⟨by
  rw [tail136, traceCheck, Bool.and_eq_true]
  exact And.intro e136.down v137.down⟩

private def tail135 : List (List ℕ) := s136 :: tail136

private def v135 : PLift (traceCheck (fastF 12) 888 135 s135 tail135 = true) := ⟨by
  rw [tail135, traceCheck, Bool.and_eq_true]
  exact And.intro e135.down v136.down⟩

private def tail134 : List (List ℕ) := s135 :: tail135

private def v134 : PLift (traceCheck (fastF 12) 888 134 s134 tail134 = true) := ⟨by
  rw [tail134, traceCheck, Bool.and_eq_true]
  exact And.intro e134.down v135.down⟩

private def tail133 : List (List ℕ) := s134 :: tail134

private def v133 : PLift (traceCheck (fastF 12) 888 133 s133 tail133 = true) := ⟨by
  rw [tail133, traceCheck, Bool.and_eq_true]
  exact And.intro e133.down v134.down⟩

private def tail132 : List (List ℕ) := s133 :: tail133

private def v132 : PLift (traceCheck (fastF 12) 888 132 s132 tail132 = true) := ⟨by
  rw [tail132, traceCheck, Bool.and_eq_true]
  exact And.intro e132.down v133.down⟩

private def tail131 : List (List ℕ) := s132 :: tail132

private def v131 : PLift (traceCheck (fastF 12) 888 131 s131 tail131 = true) := ⟨by
  rw [tail131, traceCheck, Bool.and_eq_true]
  exact And.intro e131.down v132.down⟩

private def tail130 : List (List ℕ) := s131 :: tail131

private def v130 : PLift (traceCheck (fastF 12) 888 130 s130 tail130 = true) := ⟨by
  rw [tail130, traceCheck, Bool.and_eq_true]
  exact And.intro e130.down v131.down⟩

private def tail129 : List (List ℕ) := s130 :: tail130

private def v129 : PLift (traceCheck (fastF 12) 888 129 s129 tail129 = true) := ⟨by
  rw [tail129, traceCheck, Bool.and_eq_true]
  exact And.intro e129.down v130.down⟩

private def tail128 : List (List ℕ) := s129 :: tail129

private def v128 : PLift (traceCheck (fastF 12) 888 128 s128 tail128 = true) := ⟨by
  rw [tail128, traceCheck, Bool.and_eq_true]
  exact And.intro e128.down v129.down⟩

private def tail127 : List (List ℕ) := s128 :: tail128

private def v127 : PLift (traceCheck (fastF 12) 888 127 s127 tail127 = true) := ⟨by
  rw [tail127, traceCheck, Bool.and_eq_true]
  exact And.intro e127.down v128.down⟩

private def tail126 : List (List ℕ) := s127 :: tail127

private def v126 : PLift (traceCheck (fastF 12) 888 126 s126 tail126 = true) := ⟨by
  rw [tail126, traceCheck, Bool.and_eq_true]
  exact And.intro e126.down v127.down⟩

private def tail125 : List (List ℕ) := s126 :: tail126

private def v125 : PLift (traceCheck (fastF 12) 888 125 s125 tail125 = true) := ⟨by
  rw [tail125, traceCheck, Bool.and_eq_true]
  exact And.intro e125.down v126.down⟩

private def tail124 : List (List ℕ) := s125 :: tail125

private def v124 : PLift (traceCheck (fastF 12) 888 124 s124 tail124 = true) := ⟨by
  rw [tail124, traceCheck, Bool.and_eq_true]
  exact And.intro e124.down v125.down⟩

private def tail123 : List (List ℕ) := s124 :: tail124

private def v123 : PLift (traceCheck (fastF 12) 888 123 s123 tail123 = true) := ⟨by
  rw [tail123, traceCheck, Bool.and_eq_true]
  exact And.intro e123.down v124.down⟩

private def tail122 : List (List ℕ) := s123 :: tail123

private def v122 : PLift (traceCheck (fastF 12) 888 122 s122 tail122 = true) := ⟨by
  rw [tail122, traceCheck, Bool.and_eq_true]
  exact And.intro e122.down v123.down⟩

private def tail121 : List (List ℕ) := s122 :: tail122

private def v121 : PLift (traceCheck (fastF 12) 888 121 s121 tail121 = true) := ⟨by
  rw [tail121, traceCheck, Bool.and_eq_true]
  exact And.intro e121.down v122.down⟩

private def tail120 : List (List ℕ) := s121 :: tail121

private def v120 : PLift (traceCheck (fastF 12) 888 120 s120 tail120 = true) := ⟨by
  rw [tail120, traceCheck, Bool.and_eq_true]
  exact And.intro e120.down v121.down⟩

private def tail119 : List (List ℕ) := s120 :: tail120

private def v119 : PLift (traceCheck (fastF 12) 888 119 s119 tail119 = true) := ⟨by
  rw [tail119, traceCheck, Bool.and_eq_true]
  exact And.intro e119.down v120.down⟩

private def tail118 : List (List ℕ) := s119 :: tail119

private def v118 : PLift (traceCheck (fastF 12) 888 118 s118 tail118 = true) := ⟨by
  rw [tail118, traceCheck, Bool.and_eq_true]
  exact And.intro e118.down v119.down⟩

private def tail117 : List (List ℕ) := s118 :: tail118

private def v117 : PLift (traceCheck (fastF 12) 888 117 s117 tail117 = true) := ⟨by
  rw [tail117, traceCheck, Bool.and_eq_true]
  exact And.intro e117.down v118.down⟩

private def tail116 : List (List ℕ) := s117 :: tail117

private def v116 : PLift (traceCheck (fastF 12) 888 116 s116 tail116 = true) := ⟨by
  rw [tail116, traceCheck, Bool.and_eq_true]
  exact And.intro e116.down v117.down⟩

private def tail115 : List (List ℕ) := s116 :: tail116

private def v115 : PLift (traceCheck (fastF 12) 888 115 s115 tail115 = true) := ⟨by
  rw [tail115, traceCheck, Bool.and_eq_true]
  exact And.intro e115.down v116.down⟩

private def tail114 : List (List ℕ) := s115 :: tail115

private def v114 : PLift (traceCheck (fastF 12) 888 114 s114 tail114 = true) := ⟨by
  rw [tail114, traceCheck, Bool.and_eq_true]
  exact And.intro e114.down v115.down⟩

private def tail113 : List (List ℕ) := s114 :: tail114

private def v113 : PLift (traceCheck (fastF 12) 888 113 s113 tail113 = true) := ⟨by
  rw [tail113, traceCheck, Bool.and_eq_true]
  exact And.intro e113.down v114.down⟩

private def tail112 : List (List ℕ) := s113 :: tail113

private def v112 : PLift (traceCheck (fastF 12) 888 112 s112 tail112 = true) := ⟨by
  rw [tail112, traceCheck, Bool.and_eq_true]
  exact And.intro e112.down v113.down⟩

private def tail111 : List (List ℕ) := s112 :: tail112

private def v111 : PLift (traceCheck (fastF 12) 888 111 s111 tail111 = true) := ⟨by
  rw [tail111, traceCheck, Bool.and_eq_true]
  exact And.intro e111.down v112.down⟩

private def tail110 : List (List ℕ) := s111 :: tail111

private def v110 : PLift (traceCheck (fastF 12) 888 110 s110 tail110 = true) := ⟨by
  rw [tail110, traceCheck, Bool.and_eq_true]
  exact And.intro e110.down v111.down⟩

private def tail109 : List (List ℕ) := s110 :: tail110

private def v109 : PLift (traceCheck (fastF 12) 888 109 s109 tail109 = true) := ⟨by
  rw [tail109, traceCheck, Bool.and_eq_true]
  exact And.intro e109.down v110.down⟩

private def tail108 : List (List ℕ) := s109 :: tail109

private def v108 : PLift (traceCheck (fastF 12) 888 108 s108 tail108 = true) := ⟨by
  rw [tail108, traceCheck, Bool.and_eq_true]
  exact And.intro e108.down v109.down⟩

private def tail107 : List (List ℕ) := s108 :: tail108

private def v107 : PLift (traceCheck (fastF 12) 888 107 s107 tail107 = true) := ⟨by
  rw [tail107, traceCheck, Bool.and_eq_true]
  exact And.intro e107.down v108.down⟩

private def tail106 : List (List ℕ) := s107 :: tail107

private def v106 : PLift (traceCheck (fastF 12) 888 106 s106 tail106 = true) := ⟨by
  rw [tail106, traceCheck, Bool.and_eq_true]
  exact And.intro e106.down v107.down⟩

private def tail105 : List (List ℕ) := s106 :: tail106

private def v105 : PLift (traceCheck (fastF 12) 888 105 s105 tail105 = true) := ⟨by
  rw [tail105, traceCheck, Bool.and_eq_true]
  exact And.intro e105.down v106.down⟩

private def tail104 : List (List ℕ) := s105 :: tail105

private def v104 : PLift (traceCheck (fastF 12) 888 104 s104 tail104 = true) := ⟨by
  rw [tail104, traceCheck, Bool.and_eq_true]
  exact And.intro e104.down v105.down⟩

private def tail103 : List (List ℕ) := s104 :: tail104

private def v103 : PLift (traceCheck (fastF 12) 888 103 s103 tail103 = true) := ⟨by
  rw [tail103, traceCheck, Bool.and_eq_true]
  exact And.intro e103.down v104.down⟩

private def tail102 : List (List ℕ) := s103 :: tail103

private def v102 : PLift (traceCheck (fastF 12) 888 102 s102 tail102 = true) := ⟨by
  rw [tail102, traceCheck, Bool.and_eq_true]
  exact And.intro e102.down v103.down⟩

private def tail101 : List (List ℕ) := s102 :: tail102

private def v101 : PLift (traceCheck (fastF 12) 888 101 s101 tail101 = true) := ⟨by
  rw [tail101, traceCheck, Bool.and_eq_true]
  exact And.intro e101.down v102.down⟩

private def tail100 : List (List ℕ) := s101 :: tail101

private def v100 : PLift (traceCheck (fastF 12) 888 100 s100 tail100 = true) := ⟨by
  rw [tail100, traceCheck, Bool.and_eq_true]
  exact And.intro e100.down v101.down⟩

private def tail99 : List (List ℕ) := s100 :: tail100

private def v99 : PLift (traceCheck (fastF 12) 888 99 s99 tail99 = true) := ⟨by
  rw [tail99, traceCheck, Bool.and_eq_true]
  exact And.intro e99.down v100.down⟩

private def tail98 : List (List ℕ) := s99 :: tail99

private def v98 : PLift (traceCheck (fastF 12) 888 98 s98 tail98 = true) := ⟨by
  rw [tail98, traceCheck, Bool.and_eq_true]
  exact And.intro e98.down v99.down⟩

private def tail97 : List (List ℕ) := s98 :: tail98

private def v97 : PLift (traceCheck (fastF 12) 888 97 s97 tail97 = true) := ⟨by
  rw [tail97, traceCheck, Bool.and_eq_true]
  exact And.intro e97.down v98.down⟩

private def tail96 : List (List ℕ) := s97 :: tail97

private def v96 : PLift (traceCheck (fastF 12) 888 96 s96 tail96 = true) := ⟨by
  rw [tail96, traceCheck, Bool.and_eq_true]
  exact And.intro e96.down v97.down⟩

private def tail95 : List (List ℕ) := s96 :: tail96

private def v95 : PLift (traceCheck (fastF 12) 888 95 s95 tail95 = true) := ⟨by
  rw [tail95, traceCheck, Bool.and_eq_true]
  exact And.intro e95.down v96.down⟩

private def tail94 : List (List ℕ) := s95 :: tail95

private def v94 : PLift (traceCheck (fastF 12) 888 94 s94 tail94 = true) := ⟨by
  rw [tail94, traceCheck, Bool.and_eq_true]
  exact And.intro e94.down v95.down⟩

private def tail93 : List (List ℕ) := s94 :: tail94

private def v93 : PLift (traceCheck (fastF 12) 888 93 s93 tail93 = true) := ⟨by
  rw [tail93, traceCheck, Bool.and_eq_true]
  exact And.intro e93.down v94.down⟩

private def tail92 : List (List ℕ) := s93 :: tail93

private def v92 : PLift (traceCheck (fastF 12) 888 92 s92 tail92 = true) := ⟨by
  rw [tail92, traceCheck, Bool.and_eq_true]
  exact And.intro e92.down v93.down⟩

private def tail91 : List (List ℕ) := s92 :: tail92

private def v91 : PLift (traceCheck (fastF 12) 888 91 s91 tail91 = true) := ⟨by
  rw [tail91, traceCheck, Bool.and_eq_true]
  exact And.intro e91.down v92.down⟩

private def tail90 : List (List ℕ) := s91 :: tail91

private def v90 : PLift (traceCheck (fastF 12) 888 90 s90 tail90 = true) := ⟨by
  rw [tail90, traceCheck, Bool.and_eq_true]
  exact And.intro e90.down v91.down⟩

private def tail89 : List (List ℕ) := s90 :: tail90

private def v89 : PLift (traceCheck (fastF 12) 888 89 s89 tail89 = true) := ⟨by
  rw [tail89, traceCheck, Bool.and_eq_true]
  exact And.intro e89.down v90.down⟩

private def tail88 : List (List ℕ) := s89 :: tail89

private def v88 : PLift (traceCheck (fastF 12) 888 88 s88 tail88 = true) := ⟨by
  rw [tail88, traceCheck, Bool.and_eq_true]
  exact And.intro e88.down v89.down⟩

private def tail87 : List (List ℕ) := s88 :: tail88

private def v87 : PLift (traceCheck (fastF 12) 888 87 s87 tail87 = true) := ⟨by
  rw [tail87, traceCheck, Bool.and_eq_true]
  exact And.intro e87.down v88.down⟩

private def tail86 : List (List ℕ) := s87 :: tail87

private def v86 : PLift (traceCheck (fastF 12) 888 86 s86 tail86 = true) := ⟨by
  rw [tail86, traceCheck, Bool.and_eq_true]
  exact And.intro e86.down v87.down⟩

private def tail85 : List (List ℕ) := s86 :: tail86

private def v85 : PLift (traceCheck (fastF 12) 888 85 s85 tail85 = true) := ⟨by
  rw [tail85, traceCheck, Bool.and_eq_true]
  exact And.intro e85.down v86.down⟩

private def tail84 : List (List ℕ) := s85 :: tail85

private def v84 : PLift (traceCheck (fastF 12) 888 84 s84 tail84 = true) := ⟨by
  rw [tail84, traceCheck, Bool.and_eq_true]
  exact And.intro e84.down v85.down⟩

private def tail83 : List (List ℕ) := s84 :: tail84

private def v83 : PLift (traceCheck (fastF 12) 888 83 s83 tail83 = true) := ⟨by
  rw [tail83, traceCheck, Bool.and_eq_true]
  exact And.intro e83.down v84.down⟩

private def tail82 : List (List ℕ) := s83 :: tail83

private def v82 : PLift (traceCheck (fastF 12) 888 82 s82 tail82 = true) := ⟨by
  rw [tail82, traceCheck, Bool.and_eq_true]
  exact And.intro e82.down v83.down⟩

private def tail81 : List (List ℕ) := s82 :: tail82

private def v81 : PLift (traceCheck (fastF 12) 888 81 s81 tail81 = true) := ⟨by
  rw [tail81, traceCheck, Bool.and_eq_true]
  exact And.intro e81.down v82.down⟩

private def tail80 : List (List ℕ) := s81 :: tail81

private def v80 : PLift (traceCheck (fastF 12) 888 80 s80 tail80 = true) := ⟨by
  rw [tail80, traceCheck, Bool.and_eq_true]
  exact And.intro e80.down v81.down⟩

private def tail79 : List (List ℕ) := s80 :: tail80

private def v79 : PLift (traceCheck (fastF 12) 888 79 s79 tail79 = true) := ⟨by
  rw [tail79, traceCheck, Bool.and_eq_true]
  exact And.intro e79.down v80.down⟩

private def tail78 : List (List ℕ) := s79 :: tail79

private def v78 : PLift (traceCheck (fastF 12) 888 78 s78 tail78 = true) := ⟨by
  rw [tail78, traceCheck, Bool.and_eq_true]
  exact And.intro e78.down v79.down⟩

private def tail77 : List (List ℕ) := s78 :: tail78

private def v77 : PLift (traceCheck (fastF 12) 888 77 s77 tail77 = true) := ⟨by
  rw [tail77, traceCheck, Bool.and_eq_true]
  exact And.intro e77.down v78.down⟩

private def tail76 : List (List ℕ) := s77 :: tail77

private def v76 : PLift (traceCheck (fastF 12) 888 76 s76 tail76 = true) := ⟨by
  rw [tail76, traceCheck, Bool.and_eq_true]
  exact And.intro e76.down v77.down⟩

private def tail75 : List (List ℕ) := s76 :: tail76

private def v75 : PLift (traceCheck (fastF 12) 888 75 s75 tail75 = true) := ⟨by
  rw [tail75, traceCheck, Bool.and_eq_true]
  exact And.intro e75.down v76.down⟩

private def tail74 : List (List ℕ) := s75 :: tail75

private def v74 : PLift (traceCheck (fastF 12) 888 74 s74 tail74 = true) := ⟨by
  rw [tail74, traceCheck, Bool.and_eq_true]
  exact And.intro e74.down v75.down⟩

private def tail73 : List (List ℕ) := s74 :: tail74

private def v73 : PLift (traceCheck (fastF 12) 888 73 s73 tail73 = true) := ⟨by
  rw [tail73, traceCheck, Bool.and_eq_true]
  exact And.intro e73.down v74.down⟩

private def tail72 : List (List ℕ) := s73 :: tail73

private def v72 : PLift (traceCheck (fastF 12) 888 72 s72 tail72 = true) := ⟨by
  rw [tail72, traceCheck, Bool.and_eq_true]
  exact And.intro e72.down v73.down⟩

private def tail71 : List (List ℕ) := s72 :: tail72

private def v71 : PLift (traceCheck (fastF 12) 888 71 s71 tail71 = true) := ⟨by
  rw [tail71, traceCheck, Bool.and_eq_true]
  exact And.intro e71.down v72.down⟩

private def tail70 : List (List ℕ) := s71 :: tail71

private def v70 : PLift (traceCheck (fastF 12) 888 70 s70 tail70 = true) := ⟨by
  rw [tail70, traceCheck, Bool.and_eq_true]
  exact And.intro e70.down v71.down⟩

private def tail69 : List (List ℕ) := s70 :: tail70

private def v69 : PLift (traceCheck (fastF 12) 888 69 s69 tail69 = true) := ⟨by
  rw [tail69, traceCheck, Bool.and_eq_true]
  exact And.intro e69.down v70.down⟩

private def tail68 : List (List ℕ) := s69 :: tail69

private def v68 : PLift (traceCheck (fastF 12) 888 68 s68 tail68 = true) := ⟨by
  rw [tail68, traceCheck, Bool.and_eq_true]
  exact And.intro e68.down v69.down⟩

private def tail67 : List (List ℕ) := s68 :: tail68

private def v67 : PLift (traceCheck (fastF 12) 888 67 s67 tail67 = true) := ⟨by
  rw [tail67, traceCheck, Bool.and_eq_true]
  exact And.intro e67.down v68.down⟩

private def tail66 : List (List ℕ) := s67 :: tail67

private def v66 : PLift (traceCheck (fastF 12) 888 66 s66 tail66 = true) := ⟨by
  rw [tail66, traceCheck, Bool.and_eq_true]
  exact And.intro e66.down v67.down⟩

private def tail65 : List (List ℕ) := s66 :: tail66

private def v65 : PLift (traceCheck (fastF 12) 888 65 s65 tail65 = true) := ⟨by
  rw [tail65, traceCheck, Bool.and_eq_true]
  exact And.intro e65.down v66.down⟩

private def tail64 : List (List ℕ) := s65 :: tail65

private def v64 : PLift (traceCheck (fastF 12) 888 64 s64 tail64 = true) := ⟨by
  rw [tail64, traceCheck, Bool.and_eq_true]
  exact And.intro e64.down v65.down⟩

private def tail63 : List (List ℕ) := s64 :: tail64

private def v63 : PLift (traceCheck (fastF 12) 888 63 s63 tail63 = true) := ⟨by
  rw [tail63, traceCheck, Bool.and_eq_true]
  exact And.intro e63.down v64.down⟩

private def tail62 : List (List ℕ) := s63 :: tail63

private def v62 : PLift (traceCheck (fastF 12) 888 62 s62 tail62 = true) := ⟨by
  rw [tail62, traceCheck, Bool.and_eq_true]
  exact And.intro e62.down v63.down⟩

private def tail61 : List (List ℕ) := s62 :: tail62

private def v61 : PLift (traceCheck (fastF 12) 888 61 s61 tail61 = true) := ⟨by
  rw [tail61, traceCheck, Bool.and_eq_true]
  exact And.intro e61.down v62.down⟩

private def tail60 : List (List ℕ) := s61 :: tail61

private def v60 : PLift (traceCheck (fastF 12) 888 60 s60 tail60 = true) := ⟨by
  rw [tail60, traceCheck, Bool.and_eq_true]
  exact And.intro e60.down v61.down⟩

private def tail59 : List (List ℕ) := s60 :: tail60

private def v59 : PLift (traceCheck (fastF 12) 888 59 s59 tail59 = true) := ⟨by
  rw [tail59, traceCheck, Bool.and_eq_true]
  exact And.intro e59.down v60.down⟩

private def tail58 : List (List ℕ) := s59 :: tail59

private def v58 : PLift (traceCheck (fastF 12) 888 58 s58 tail58 = true) := ⟨by
  rw [tail58, traceCheck, Bool.and_eq_true]
  exact And.intro e58.down v59.down⟩

private def tail57 : List (List ℕ) := s58 :: tail58

private def v57 : PLift (traceCheck (fastF 12) 888 57 s57 tail57 = true) := ⟨by
  rw [tail57, traceCheck, Bool.and_eq_true]
  exact And.intro e57.down v58.down⟩

private def tail56 : List (List ℕ) := s57 :: tail57

private def v56 : PLift (traceCheck (fastF 12) 888 56 s56 tail56 = true) := ⟨by
  rw [tail56, traceCheck, Bool.and_eq_true]
  exact And.intro e56.down v57.down⟩

private def tail55 : List (List ℕ) := s56 :: tail56

private def v55 : PLift (traceCheck (fastF 12) 888 55 s55 tail55 = true) := ⟨by
  rw [tail55, traceCheck, Bool.and_eq_true]
  exact And.intro e55.down v56.down⟩

private def tail54 : List (List ℕ) := s55 :: tail55

private def v54 : PLift (traceCheck (fastF 12) 888 54 s54 tail54 = true) := ⟨by
  rw [tail54, traceCheck, Bool.and_eq_true]
  exact And.intro e54.down v55.down⟩

private def tail53 : List (List ℕ) := s54 :: tail54

private def v53 : PLift (traceCheck (fastF 12) 888 53 s53 tail53 = true) := ⟨by
  rw [tail53, traceCheck, Bool.and_eq_true]
  exact And.intro e53.down v54.down⟩

private def tail52 : List (List ℕ) := s53 :: tail53

private def v52 : PLift (traceCheck (fastF 12) 888 52 s52 tail52 = true) := ⟨by
  rw [tail52, traceCheck, Bool.and_eq_true]
  exact And.intro e52.down v53.down⟩

private def tail51 : List (List ℕ) := s52 :: tail52

private def v51 : PLift (traceCheck (fastF 12) 888 51 s51 tail51 = true) := ⟨by
  rw [tail51, traceCheck, Bool.and_eq_true]
  exact And.intro e51.down v52.down⟩

private def tail50 : List (List ℕ) := s51 :: tail51

private def v50 : PLift (traceCheck (fastF 12) 888 50 s50 tail50 = true) := ⟨by
  rw [tail50, traceCheck, Bool.and_eq_true]
  exact And.intro e50.down v51.down⟩

private def tail49 : List (List ℕ) := s50 :: tail50

private def v49 : PLift (traceCheck (fastF 12) 888 49 s49 tail49 = true) := ⟨by
  rw [tail49, traceCheck, Bool.and_eq_true]
  exact And.intro e49.down v50.down⟩

private def tail48 : List (List ℕ) := s49 :: tail49

private def v48 : PLift (traceCheck (fastF 12) 888 48 s48 tail48 = true) := ⟨by
  rw [tail48, traceCheck, Bool.and_eq_true]
  exact And.intro e48.down v49.down⟩

private def tail47 : List (List ℕ) := s48 :: tail48

private def v47 : PLift (traceCheck (fastF 12) 888 47 s47 tail47 = true) := ⟨by
  rw [tail47, traceCheck, Bool.and_eq_true]
  exact And.intro e47.down v48.down⟩

private def tail46 : List (List ℕ) := s47 :: tail47

private def v46 : PLift (traceCheck (fastF 12) 888 46 s46 tail46 = true) := ⟨by
  rw [tail46, traceCheck, Bool.and_eq_true]
  exact And.intro e46.down v47.down⟩

private def tail45 : List (List ℕ) := s46 :: tail46

private def v45 : PLift (traceCheck (fastF 12) 888 45 s45 tail45 = true) := ⟨by
  rw [tail45, traceCheck, Bool.and_eq_true]
  exact And.intro e45.down v46.down⟩

private def tail44 : List (List ℕ) := s45 :: tail45

private def v44 : PLift (traceCheck (fastF 12) 888 44 s44 tail44 = true) := ⟨by
  rw [tail44, traceCheck, Bool.and_eq_true]
  exact And.intro e44.down v45.down⟩

private def tail43 : List (List ℕ) := s44 :: tail44

private def v43 : PLift (traceCheck (fastF 12) 888 43 s43 tail43 = true) := ⟨by
  rw [tail43, traceCheck, Bool.and_eq_true]
  exact And.intro e43.down v44.down⟩

private def tail42 : List (List ℕ) := s43 :: tail43

private def v42 : PLift (traceCheck (fastF 12) 888 42 s42 tail42 = true) := ⟨by
  rw [tail42, traceCheck, Bool.and_eq_true]
  exact And.intro e42.down v43.down⟩

private def tail41 : List (List ℕ) := s42 :: tail42

private def v41 : PLift (traceCheck (fastF 12) 888 41 s41 tail41 = true) := ⟨by
  rw [tail41, traceCheck, Bool.and_eq_true]
  exact And.intro e41.down v42.down⟩

private def tail40 : List (List ℕ) := s41 :: tail41

private def v40 : PLift (traceCheck (fastF 12) 888 40 s40 tail40 = true) := ⟨by
  rw [tail40, traceCheck, Bool.and_eq_true]
  exact And.intro e40.down v41.down⟩

private def tail39 : List (List ℕ) := s40 :: tail40

private def v39 : PLift (traceCheck (fastF 12) 888 39 s39 tail39 = true) := ⟨by
  rw [tail39, traceCheck, Bool.and_eq_true]
  exact And.intro e39.down v40.down⟩

private def tail38 : List (List ℕ) := s39 :: tail39

private def v38 : PLift (traceCheck (fastF 12) 888 38 s38 tail38 = true) := ⟨by
  rw [tail38, traceCheck, Bool.and_eq_true]
  exact And.intro e38.down v39.down⟩

private def tail37 : List (List ℕ) := s38 :: tail38

private def v37 : PLift (traceCheck (fastF 12) 888 37 s37 tail37 = true) := ⟨by
  rw [tail37, traceCheck, Bool.and_eq_true]
  exact And.intro e37.down v38.down⟩

private def tail36 : List (List ℕ) := s37 :: tail37

private def v36 : PLift (traceCheck (fastF 12) 888 36 s36 tail36 = true) := ⟨by
  rw [tail36, traceCheck, Bool.and_eq_true]
  exact And.intro e36.down v37.down⟩

private def tail35 : List (List ℕ) := s36 :: tail36

private def v35 : PLift (traceCheck (fastF 12) 888 35 s35 tail35 = true) := ⟨by
  rw [tail35, traceCheck, Bool.and_eq_true]
  exact And.intro e35.down v36.down⟩

private def tail34 : List (List ℕ) := s35 :: tail35

private def v34 : PLift (traceCheck (fastF 12) 888 34 s34 tail34 = true) := ⟨by
  rw [tail34, traceCheck, Bool.and_eq_true]
  exact And.intro e34.down v35.down⟩

private def tail33 : List (List ℕ) := s34 :: tail34

private def v33 : PLift (traceCheck (fastF 12) 888 33 s33 tail33 = true) := ⟨by
  rw [tail33, traceCheck, Bool.and_eq_true]
  exact And.intro e33.down v34.down⟩

private def tail32 : List (List ℕ) := s33 :: tail33

private def v32 : PLift (traceCheck (fastF 12) 888 32 s32 tail32 = true) := ⟨by
  rw [tail32, traceCheck, Bool.and_eq_true]
  exact And.intro e32.down v33.down⟩

private def tail31 : List (List ℕ) := s32 :: tail32

private def v31 : PLift (traceCheck (fastF 12) 888 31 s31 tail31 = true) := ⟨by
  rw [tail31, traceCheck, Bool.and_eq_true]
  exact And.intro e31.down v32.down⟩

private def tail30 : List (List ℕ) := s31 :: tail31

private def v30 : PLift (traceCheck (fastF 12) 888 30 s30 tail30 = true) := ⟨by
  rw [tail30, traceCheck, Bool.and_eq_true]
  exact And.intro e30.down v31.down⟩

private def tail29 : List (List ℕ) := s30 :: tail30

private def v29 : PLift (traceCheck (fastF 12) 888 29 s29 tail29 = true) := ⟨by
  rw [tail29, traceCheck, Bool.and_eq_true]
  exact And.intro e29.down v30.down⟩

private def tail28 : List (List ℕ) := s29 :: tail29

private def v28 : PLift (traceCheck (fastF 12) 888 28 s28 tail28 = true) := ⟨by
  rw [tail28, traceCheck, Bool.and_eq_true]
  exact And.intro e28.down v29.down⟩

private def tail27 : List (List ℕ) := s28 :: tail28

private def v27 : PLift (traceCheck (fastF 12) 888 27 s27 tail27 = true) := ⟨by
  rw [tail27, traceCheck, Bool.and_eq_true]
  exact And.intro e27.down v28.down⟩

private def tail26 : List (List ℕ) := s27 :: tail27

private def v26 : PLift (traceCheck (fastF 12) 888 26 s26 tail26 = true) := ⟨by
  rw [tail26, traceCheck, Bool.and_eq_true]
  exact And.intro e26.down v27.down⟩

private def tail25 : List (List ℕ) := s26 :: tail26

private def v25 : PLift (traceCheck (fastF 12) 888 25 s25 tail25 = true) := ⟨by
  rw [tail25, traceCheck, Bool.and_eq_true]
  exact And.intro e25.down v26.down⟩

private def tail24 : List (List ℕ) := s25 :: tail25

private def v24 : PLift (traceCheck (fastF 12) 888 24 s24 tail24 = true) := ⟨by
  rw [tail24, traceCheck, Bool.and_eq_true]
  exact And.intro e24.down v25.down⟩

private def tail23 : List (List ℕ) := s24 :: tail24

private def v23 : PLift (traceCheck (fastF 12) 888 23 s23 tail23 = true) := ⟨by
  rw [tail23, traceCheck, Bool.and_eq_true]
  exact And.intro e23.down v24.down⟩

private def tail22 : List (List ℕ) := s23 :: tail23

private def v22 : PLift (traceCheck (fastF 12) 888 22 s22 tail22 = true) := ⟨by
  rw [tail22, traceCheck, Bool.and_eq_true]
  exact And.intro e22.down v23.down⟩

private def tail21 : List (List ℕ) := s22 :: tail22

private def v21 : PLift (traceCheck (fastF 12) 888 21 s21 tail21 = true) := ⟨by
  rw [tail21, traceCheck, Bool.and_eq_true]
  exact And.intro e21.down v22.down⟩

private def tail20 : List (List ℕ) := s21 :: tail21

private def v20 : PLift (traceCheck (fastF 12) 888 20 s20 tail20 = true) := ⟨by
  rw [tail20, traceCheck, Bool.and_eq_true]
  exact And.intro e20.down v21.down⟩

private def tail19 : List (List ℕ) := s20 :: tail20

private def v19 : PLift (traceCheck (fastF 12) 888 19 s19 tail19 = true) := ⟨by
  rw [tail19, traceCheck, Bool.and_eq_true]
  exact And.intro e19.down v20.down⟩

private def tail18 : List (List ℕ) := s19 :: tail19

private def v18 : PLift (traceCheck (fastF 12) 888 18 s18 tail18 = true) := ⟨by
  rw [tail18, traceCheck, Bool.and_eq_true]
  exact And.intro e18.down v19.down⟩

private def tail17 : List (List ℕ) := s18 :: tail18

private def v17 : PLift (traceCheck (fastF 12) 888 17 s17 tail17 = true) := ⟨by
  rw [tail17, traceCheck, Bool.and_eq_true]
  exact And.intro e17.down v18.down⟩

private def tail16 : List (List ℕ) := s17 :: tail17

private def v16 : PLift (traceCheck (fastF 12) 888 16 s16 tail16 = true) := ⟨by
  rw [tail16, traceCheck, Bool.and_eq_true]
  exact And.intro e16.down v17.down⟩

private def tail15 : List (List ℕ) := s16 :: tail16

private def v15 : PLift (traceCheck (fastF 12) 888 15 s15 tail15 = true) := ⟨by
  rw [tail15, traceCheck, Bool.and_eq_true]
  exact And.intro e15.down v16.down⟩

private def tail14 : List (List ℕ) := s15 :: tail15

private def v14 : PLift (traceCheck (fastF 12) 888 14 s14 tail14 = true) := ⟨by
  rw [tail14, traceCheck, Bool.and_eq_true]
  exact And.intro e14.down v15.down⟩

private def tail13 : List (List ℕ) := s14 :: tail14

private def v13 : PLift (traceCheck (fastF 12) 888 13 s13 tail13 = true) := ⟨by
  rw [tail13, traceCheck, Bool.and_eq_true]
  exact And.intro e13.down v14.down⟩

private def tail12 : List (List ℕ) := s13 :: tail13

private def v12 : PLift (traceCheck (fastF 12) 888 12 s12 tail12 = true) := ⟨by
  rw [tail12, traceCheck, Bool.and_eq_true]
  exact And.intro e12.down v13.down⟩

private def tail11 : List (List ℕ) := s12 :: tail12

private def v11 : PLift (traceCheck (fastF 12) 888 11 s11 tail11 = true) := ⟨by
  rw [tail11, traceCheck, Bool.and_eq_true]
  exact And.intro e11.down v12.down⟩

private def tail10 : List (List ℕ) := s11 :: tail11

private def v10 : PLift (traceCheck (fastF 12) 888 10 s10 tail10 = true) := ⟨by
  rw [tail10, traceCheck, Bool.and_eq_true]
  exact And.intro e10.down v11.down⟩

private def tail9 : List (List ℕ) := s10 :: tail10

private def v9 : PLift (traceCheck (fastF 12) 888 9 s9 tail9 = true) := ⟨by
  rw [tail9, traceCheck, Bool.and_eq_true]
  exact And.intro e9.down v10.down⟩

private def tail8 : List (List ℕ) := s9 :: tail9

private def v8 : PLift (traceCheck (fastF 12) 888 8 s8 tail8 = true) := ⟨by
  rw [tail8, traceCheck, Bool.and_eq_true]
  exact And.intro e8.down v9.down⟩

private def tail7 : List (List ℕ) := s8 :: tail8

private def v7 : PLift (traceCheck (fastF 12) 888 7 s7 tail7 = true) := ⟨by
  rw [tail7, traceCheck, Bool.and_eq_true]
  exact And.intro e7.down v8.down⟩

private def tail6 : List (List ℕ) := s7 :: tail7

private def v6 : PLift (traceCheck (fastF 12) 888 6 s6 tail6 = true) := ⟨by
  rw [tail6, traceCheck, Bool.and_eq_true]
  exact And.intro e6.down v7.down⟩

private def tail5 : List (List ℕ) := s6 :: tail6

private def v5 : PLift (traceCheck (fastF 12) 888 5 s5 tail5 = true) := ⟨by
  rw [tail5, traceCheck, Bool.and_eq_true]
  exact And.intro e5.down v6.down⟩

private def tail4 : List (List ℕ) := s5 :: tail5

private def v4 : PLift (traceCheck (fastF 12) 888 4 s4 tail4 = true) := ⟨by
  rw [tail4, traceCheck, Bool.and_eq_true]
  exact And.intro e4.down v5.down⟩

private def tail3 : List (List ℕ) := s4 :: tail4

private def v3 : PLift (traceCheck (fastF 12) 888 3 s3 tail3 = true) := ⟨by
  rw [tail3, traceCheck, Bool.and_eq_true]
  exact And.intro e3.down v4.down⟩

private def tail2 : List (List ℕ) := s3 :: tail3

private def v2 : PLift (traceCheck (fastF 12) 888 2 s2 tail2 = true) := ⟨by
  rw [tail2, traceCheck, Bool.and_eq_true]
  exact And.intro e2.down v3.down⟩

private def tail1 : List (List ℕ) := s2 :: tail2

private def v1 : PLift (traceCheck (fastF 12) 888 1 s1 tail1 = true) := ⟨by
  rw [tail1, traceCheck, Bool.and_eq_true]
  exact And.intro e1.down v2.down⟩

private def tail0 : List (List ℕ) := s1 :: tail1

private def v0 : PLift (traceCheck (fastF 12) 888 0 s0 tail0 = true) := ⟨by
  rw [tail0, traceCheck, Bool.and_eq_true]
  exact And.intro e0.down v1.down⟩

theorem certified_seed : Seed 12 888 := by
  apply seed_of_trace (ts := tail0)
  · simpa only [fastF_eq] using checkedBound.down
  · have hh := v0.down
    rw [s0_range] at hh
    simpa only [fastF_eq] using hh

theorem certified_remote_zero : ∃ j, tri (liftMany 12 888) ≤ j ∧
    j < tri (liftMany 12 888+1) ∧ r j = 0 := by
  apply canonical_zero_of_seed
  exact seed_lift_many 12 0 888 certified_seed

end A279732Forcing

#print axioms A279732Forcing.certified_seed
#print axioms A279732Forcing.certified_remote_zero
