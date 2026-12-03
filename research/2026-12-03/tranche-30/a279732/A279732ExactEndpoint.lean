import A279732DecimalZero
namespace A279732Forcing
open A279732Canonical

def ExactEndpoint (F : ℕ → ℕ) (K H D : ℕ) : Prop :=
  ∀ (h : ℕ) (x : ℕ → ℕ), 0 < x 0 → (∀ i ≤ h, x i < K) →
    (∀ i < h, x (i+1) + F (x i) = K+i) → F (x h) = h →
    h = H ∧ K-x h = D

theorem endpoint_transport {F G : ℕ → ℕ} {T K B E M H D : ℕ}
    (hB : 0 < B) (hE : 0 < E) (hmargin : M + E + 1 ≤ K)
    (hpos : ∀ x, 0 < x → 0 < F x)
    (hbound : ∀ x < T + K, F x ≤ B + M)
    (hlower : ∀ x < T + K, T + K ≤ x + B + M → B ≤ F x + E)
    (hblock : ∀ w < K, F (T + w) = B + G w)
    (hexact : ExactEndpoint G K H D) : ExactEndpoint F (T+K) (B+H) D := by

  intro h x hpos0 hx hrec heq
  have hh0 : 0 < h := by
    by_contra! hz
    have ze : h = 0 := by omega
    subst h
    have := hpos (x 0) hpos0
    omega
  have hl : ∀ i, 1 ≤ i → i ≤ h → T + K + i - 1 ≤ x i + B + M := by
    intro i hi hih
    have he := hrec (i - 1) (by omega)
    have hb := hbound (x (i - 1)) (hx _ (by omega))
    have hi' : i - 1 + 1 = i := by omega
    rw [hi'] at he
    omega
  have hBh : B ≤ h := by
    have hlh := hl h hh0 le_rfl
    have hw := hlower (x h) (hx h le_rfl) (by omega)
    have hTx : T ≤ x h := by omega
    have he := hblock (x h-T) (by have := hx h le_rfl; omega)
    have hxT : T+(x h-T)=x h := by omega
    rw [hxT] at he
    omega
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
  have hwpos : 0 < w 0 := by
    have hb := hl B hB hBh
    dsimp [w]
    omega
  have hlast := hwF (h-B) le_rfl
  have hh : B+(h-B)=h := by omega
  rw [hh] at hlast
  obtain ⟨hhit, hdef⟩ := hexact (h-B) w hwpos hwlt hwrec (by omega)
  have hlow := hwlow (h-B) le_rfl
  rw [hh] at hlow
  have hw : w (h-B) = x h-T := by simp only [w, hh]
  rw [hw] at hdef
  exact ⟨by omega, by omega⟩


theorem weighted_endpoint {d K M H D : ℕ}
    (hmargin : M + (d+1)*(d+2) + 1 ≤ K) (hmax : ∀ x ≤ K, F (d+1) x ≤ M)
    (hexact : ExactEndpoint (F (d+1)) K H D) :
    ExactEndpoint (F d) (liftIndex K) ((d+1)*K+H) D := by

  have hK : 0 < K := by omega
  have hdK : d + 2 ≤ K := by nlinarith
  apply endpoint_transport (B := (d+1)*K) (E := (d+1)*(d+2)) (M := M)
    (by positivity) (by positivity) hmargin
  · intro x hx
    have hr := rank_pos hx
    have hp := rank_le_F d x
    exact lt_of_lt_of_le (Nat.mul_pos (by omega) hr) hp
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
  · exact hexact


theorem descend_endpoint (d K H D : ℕ) (hs : Seed d K)
    (he : ExactEndpoint (F d) K H D) :
    Seed 0 (liftMany d K) ∧ ExactEndpoint (F 0) (liftMany d K) (offsetMany d K H) D := by
  induction d generalizing K H with
  | zero => exact ⟨hs,he⟩
  | succ d ih =>
    have hb : ∀ x ≤ K, F (d+1) x ≤ K-((d+1)*(d+2)+1) := by
      intro x hx
      have hh : F (d+1) x + (d+1)*(d+2)+1 ≤ K := by
        simpa [Nat.add_assoc] using hs.1 x hx
      omega
    have hm : K-((d+1)*(d+2)+1)+(d+1)*(d+2)+1 ≤ K := by
      have hh : F (d+1) 0 + (d+1)*(d+2)+1 ≤ K := by
        simpa [Nat.add_assoc] using hs.1 0 (Nat.zero_le K)
      omega
    exact ih _ _ (seed_lift hs) (weighted_endpoint hm hb he)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem endpoint_table : (List.range 888).all (fun x =>
    decide (fastF 12 x = 494 → x = 431 ∨ x = 741)) = true := by
  decide +kernel

theorem certified_endpoint : ExactEndpoint (F 12) 888 494 147 := by
  intro h x hpos hx hr he
  have hh := certified_exact_hit h x hpos hx hr he
  subst h
  have hr' := hr 493 (by decide)
  have hb := certified_seed.1 (x 493) (Nat.le_of_lt (hx 493 (by decide)))
  have hl : 650 ≤ x 494 := by norm_num at hb hr'; omega
  have ht := of_decide_eq_true (List.all_eq_true.mp endpoint_table (x 494)
    (List.mem_range.mpr (hx 494 le_rfl)))
  have hxlast : x 494 = 431 ∨ x 494 = 741 := ht (by simpa only [fastF_eq] using he)
  exact ⟨rfl, by omega⟩

theorem canonical_previous_of_endpoint {K H D : ℕ} (hK : 34 ≤ K)
    (hseed : Seed 0 K) (hexact : ExactEndpoint (F 0) K H D) :
    r (tri K+H-1) = K-D := by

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
  obtain ⟨hH, hD⟩ := hexact h x hx0 hxlt
    (by simpa only [F, Nat.zero_mul, Nat.add_zero] using hrec)
    (by simpa only [F, Nat.zero_mul, Nat.add_zero] using hcost)
  rw [← hH]
  change x h = K-D
  have := hxlt h le_rfl
  omega

theorem certified_previous_exact :
    r (tri (liftMany 12 888)+offsetMany 12 888 494-1) = liftMany 12 888-147 := by
  obtain ⟨hs,he⟩ := descend_endpoint 12 888 494 147 certified_seed certified_endpoint
  apply canonical_previous_of_endpoint (K := liftMany 12 888) ?_ hs he
  have := liftMany_ge 12 888 (by decide)
  omega

theorem certified_previous_decimal : r (J_decimal-1) = liftMany 12 888-147 := by
  rw [J_decimal_eq]
  exact certified_previous_exact

end A279732Forcing
#print axioms A279732Forcing.certified_endpoint
#print axioms A279732Forcing.certified_previous_exact
#print axioms A279732Forcing.certified_previous_decimal
