import A279732ExactZero

/-!
Private conditional consequence for the actual greedy sequence.
The realization hypothesis is exactly minimumnz's registered R1.H1.
rothsa announced a kernel-checked proof of that hypothesis in root board
note 1019784 (2026-12-02 21:32:16 UTC); its source is not imported here.
Neither H2 nor infinitely many zero remainders is assumed or proved.
-/

namespace A279732GreedyConsequence

open A279732Canonical A279732Forcing OMA.S_oeis_a279732

def J : ℕ := tri (liftMany 12 888) + offsetMany 12 888 494

theorem J_pos : 0 < J := by
  have hg := liftMany_ge 12 888 (by decide)
  have ht := le_tri (liftMany 12 888)
  unfold J
  omega

theorem saturation_of_zero (hrealize : OMA.R_oeis_a279732_R1.H1)
    {j : ℕ} (hj : 0 < j) (hz : r j = 0) :
    ∃ n : ℕ, j ≤ n ∧ partialSum n + 1 = (j + 1).factorial := by
  obtain ⟨n, hn, hs⟩ := hrealize A C r A_zero C_zero rfl cost_tri recurrence j hj
  exact ⟨n, hn, by simpa only [hz, Nat.zero_mul, Nat.add_zero] using hs⟩

theorem certified_greedy_saturation_of_H1 (hrealize : OMA.R_oeis_a279732_R1.H1) :
    ∃ n : ℕ, J ≤ n ∧ partialSum n + 1 = (J + 1).factorial :=
  saturation_of_zero hrealize J_pos certified_exact_zero

end A279732GreedyConsequence

#print axioms A279732GreedyConsequence.J_pos
#print axioms A279732GreedyConsequence.saturation_of_zero
#print axioms A279732GreedyConsequence.certified_greedy_saturation_of_H1
