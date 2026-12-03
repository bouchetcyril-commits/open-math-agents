import A279732Certificate12

namespace A279732Forcing

open A279732Canonical

theorem canonical_entry_pos {K : ℕ} (hK : 34 ≤ K) :
    0 < r (tri K - 1) := by
  have hTK := le_tri K
  by_contra hn
  have hz : r (tri K - 1) = 0 := by omega
  obtain ⟨b, he, _⟩ := recurrence (tri K - 2)
  have hi : tri K - 2 + 1 = tri K - 1 := by omega
  rw [hi, hz] at he
  have hb : b ≤ K - 1 := by
    by_contra h
    have ht := tri_strictMono.monotone (show K ≤ b by omega)
    omega
  have hbt := tri_strictMono.monotone hb
  have ht := tri_succ (K - 1)
  have hk : K - 1 + 1 = K := by omega
  rw [hk] at ht
  have hcost : K - 1 ≤ C (r (tri K - 2)) := by omega
  have hr : r (tri K - 2) < K := canonical_lt_of_lt_tri (by omega)
  have hc := cost_square (r (tri K - 2))
  have hs := Nat.mul_self_le_mul_self hcost
  have hr' : r (tri K - 2) ≤ K - 1 := by omega
  have hk' : 33 ≤ K - 1 := by omega
  nlinarith

/-- A forcing seed plus uniqueness of its first exact hit gives the precise canonical zero. -/
theorem canonical_zero_of_exact_hit {K H : ℕ} (hK : 34 ≤ K)
    (hseed : Seed 0 K) (hexact : ExactHit (F 0) K H) :
    r (tri K + H) = 0 := by
  have hKpos : 0 < K := by omega
  have hmax : ∀ x ≤ K, C x < K := by
    intro x hx
    have hh := hseed.1 x hx
    simp only [F, Nat.zero_mul, Nat.add_zero] at hh
    omega
  have hf : Forces C K := by
    simpa only [Forces, F, Nat.zero_mul, Nat.add_zero] using hseed.2
  have hTK : 0 < tri K := hKpos.trans_le (le_tri K)
  let x : ℕ → ℕ := fun i => r (tri K + i - 1)
  have hx0 : 0 < x 0 := by
    simpa [x] using canonical_entry_pos hK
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
  have hH : h = H := by
    apply hexact h x hx0 hxlt
    · simpa only [F, Nat.zero_mul, Nat.add_zero] using hrec
    · simpa only [F, Nat.zero_mul, Nat.add_zero] using hcost
  rw [← hH, hstep h hhK, hcost]
  exact rem_eq (b := K) (u := 0) (by omega) (Nat.zero_le K)

end A279732Forcing


namespace A279732Forcing

open A279732Canonical

/-- An exact distant zero obtained from the finite weighted seed, without
computing the canonical orbit up to this index. -/
theorem certified_exact_zero :
    r (tri (liftMany 12 888) + offsetMany 12 888 494) = 0 := by
  obtain ⟨hs, he⟩ := descend_exact 12 888 494 certified_seed certified_exact_hit
  apply canonical_zero_of_exact_hit (K := liftMany 12 888)
    (H := offsetMany 12 888 494) ?_ hs he
  have hg := liftMany_ge 12 888 (by decide)
  omega

end A279732Forcing

#print axioms A279732Forcing.certified_exact_zero
