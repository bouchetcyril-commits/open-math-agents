import Mathlib.Data.List.Range
import Mathlib.Tactic

/-!
Critère nécessaire et suffisant pour qu'un bloc de A279732 force un retour.
Le coût F est ici quelconque. Pour un point initial donné il suffit de
simuler jusqu'à la borne maximale des coûts. Une égalité arrête le calcul.
Un dépassement fournit un témoin négatif. Aucune trajectoire infinie ni
oracle de décision n'entre dans le test booléen.
-/
namespace A279732Decision

def Barrier (F : ℕ → ℕ) (K h x : ℕ) : Prop :=
  ∀ (n : ℕ) (p : ℕ → ℕ), p 0 = x → (∀ i ≤ n, p i < K) →
    (∀ i < n, p (i+1) + F (p i) = K+h+i) → h+n ≤ F (p n)

private theorem initial {F K h x} (ok : Barrier F K h x) (hx : x < K) : h ≤ F x := by
  have hit := ok 0 (fun _ => x) rfl (fun _ _ => hx) (by intro i hi; omega)
  simpa using hit

private theorem barrier_step {F K h x} (hx : x < K) (hcost : F x ≤ K) :
    Barrier F K h x ↔ h ≤ F x ∧ (h < F x → Barrier F K (h+1) (K+h-F x)) := by
  constructor
  · intro ok
    refine ⟨initial ok hx, ?_⟩
    intro hlt n p hp hstay hrec
    let path : ℕ → ℕ
      | 0 => x
      | i+1 => p i
    have all_lt : ∀ i ≤ n+1, path i < K := by
      intro i hi
      cases i with
      | zero => exact hx
      | succ i => exact hstay i (by omega)
    have step : ∀ i < n+1, path (i+1) + F (path i) = K+h+i := by
      intro i hi
      cases i with
      | zero => change p 0 + F x = K+h+0; omega
      | succ i =>
        change p (i+1) + F (p i) = K+h+(i+1)
        have := hrec i (by omega)
        omega
    have result := ok (n+1) path rfl all_lt step
    change h+(n+1) ≤ F (p n) at result
    omega
  · rintro ⟨hle,tail⟩ n p rfl hstay hrec
    cases n with
    | zero => simpa using hle
    | succ n =>
      have hnext : p 1 + F (p 0) = K+h := by simpa using hrec 0 (by omega)
      have hsmall := hstay 1 (by omega)
      have htail := tail (by omega)
      have start : p 1 = K+h-F (p 0) := by omega
      have result := htail n (fun i => p (i+1)) start
        (fun i hi => hstay (i+1) (by omega)) (by
          intro i hi
          have := hrec (i+1) (by omega)
          omega)
      omega

def walkTest (F : ℕ → ℕ) (K : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, h, x =>
    if h < F x then walkTest F K fuel (h+1) (K+h-F x) else decide (h = F x)

theorem walkTest_iff {F : ℕ → ℕ} {K M : ℕ} (hM : M ≤ K)
    (hbound : ∀ x < K, F x ≤ M) (fuel h x : ℕ) (hstop : fuel+h=M+1) (hx : x<K) :
    walkTest F K fuel h x = true ↔ Barrier F K h x := by
  induction fuel generalizing h x with
  | zero =>
    simp only [walkTest, Bool.false_eq_true, false_iff]
    intro good
    have := initial good hx
    have := hbound x hx
    omega
  | succ fuel ih =>
    rw [barrier_step hx ((hbound x hx).trans hM), walkTest]
    split_ifs with hlt
    · rw [ih (h+1) (K+h-F x) (by omega) (by omega)]
      simp [hlt,hlt.le]
    · simp [hlt]
      omega

def forces (F : ℕ → ℕ) (K : ℕ) : Prop :=
  ∀ (h : ℕ) (x : ℕ → ℕ), (∀ i ≤ h, x i < K) →
    (∀ i < h, x (i+1) + F (x i) = K+i) → h ≤ F (x h)

def blockTest (F : ℕ → ℕ) (K M : ℕ) : Bool :=
  (List.range K).all (walkTest F K (M+1) 0)

theorem blockTest_iff {F : ℕ → ℕ} {K M : ℕ} (hM : M ≤ K)
    (hbound : ∀ x < K, F x ≤ M) : blockTest F K M = true ↔ forces F K := by
  rw [blockTest,List.all_eq_true]
  constructor
  · intro h n p hstay hrec
    have hx := hstay 0 (Nat.zero_le n)
    have ok := (walkTest_iff hM hbound (M+1) 0 (p 0) (by omega) hx).mp
      (h _ (List.mem_range.mpr hx))
    simpa using ok n p rfl hstay (by simpa using hrec)
  · intro good x hx
    apply (walkTest_iff hM hbound (M+1) 0 x (by omega) (List.mem_range.mp hx)).mpr
    intro n p _ hstay hrec
    simpa using good n p hstay (by simpa using hrec)

#print axioms blockTest_iff
end A279732Decision
