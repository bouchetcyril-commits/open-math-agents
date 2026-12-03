import A279732DecimalZero

namespace A279732BeforeZeroCost
open A279732Canonical A279732Forcing

theorem cost_before_zero {K H : ℕ} (hK : 0 < K) (hH : H < K)
    (hmax : ∀ x ≤ K, C x < K) (hz : r (tri K + H) = 0) :
    C (r (tri K + H - 1)) = H := by
  have hTK := le_tri K
  have hidx : tri K + H - 1 + 1 = tri K + H := by omega
  obtain ⟨b, he, _⟩ := recurrence (tri K + H - 1)
  rw [hidx, hz, Nat.add_zero] at he
  have hr : r (tri K + H - 1) ≤ K := by
    apply canonical_le_of_lt_tri_succ
    rw [tri_succ]
    omega
  have hc := hmax _ hr
  have hb : b ≤ K := by
    by_contra hh
    have ht := tri_strictMono.monotone (show K + 1 ≤ b by omega)
    have hsucc := tri_succ K
    omega
  have hbe : b = K := by
    by_contra hh
    have ht := tri_strictMono.monotone (show b ≤ K - 1 by omega)
    have hsucc := tri_succ (K - 1)
    have hpred : K - 1 + 1 = K := by omega
    rw [hpred] at hsucc
    omega
  rw [hbe] at he
  omega

theorem certified_previous_cost :
    C (r (J_decimal - 1)) = offsetMany 12 888 494 := by
  obtain ⟨hs, _⟩ := descend_exact 12 888 494 certified_seed certified_exact_hit
  have hK : 0 < liftMany 12 888 := seed_pos hs
  have hH : offsetMany 12 888 494 < liftMany 12 888 := by decide +kernel
  have hmax : ∀ x ≤ liftMany 12 888, C x < liftMany 12 888 := by
    intro x hx
    have h := hs.1 x hx
    simp only [F, Nat.zero_mul, Nat.add_zero] at h
    omega
  have hc := cost_before_zero hK hH hmax certified_exact_zero
  exact (congrArg (fun j => C (r (j - 1))) J_decimal_eq).trans hc

end A279732BeforeZeroCost
#print axioms A279732BeforeZeroCost.cost_before_zero
#print axioms A279732BeforeZeroCost.certified_previous_cost
