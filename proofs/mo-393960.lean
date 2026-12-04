import OMAStatements.S_mo_393960
import Mathlib

/-!
# Les ensembles de Sidon ne permettent pas des bosses arbitrairement étroites

Réponse négative à la question de MathOverflow 393960, pour la définition
harmonique de Sidon. Il suffit de considérer les bosses centrées en 1.
La fermeture de l’ensemble des fréquences par doublement est superflue.
-/

/- Deux polynômes de Rudin–Shapiro donnent une amplification uniforme sur le cercle. -/
namespace RudinShapiro

def block (n : ℕ) (a b : ℕ → ℂ) (j : ℕ) : ℂ :=
  if j < n then a j else b (j - n)

def evalBlock (n : ℕ) (a : ℕ → ℂ) (w : ℂ) : ℂ :=
  ∑ j ∈ Finset.range n, a j * w ^ j

lemma evalBlock_join (n : ℕ) (a b : ℕ → ℂ) (w : ℂ) :
    evalBlock (n+n) (block n a b) w = evalBlock n a w + w^n * evalBlock n b w := by
  unfold evalBlock
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    simp [block,Finset.mem_range.mp hj]
  · apply Finset.sum_congr rfl
    intro j hj
    have hn : ¬ n+j<n := by omega
    simp [block,hn,pow_add]
    ring

theorem exists_signs_sq (m : ℕ) : ∃ a b : ℕ → ℂ,
    (∀ j < 2 ^ m, ‖a j‖ = 1) ∧ (∀ j < 2 ^ m, ‖b j‖ = 1) ∧
    ∀ w : ℂ, ‖w‖ = 1 →
      ‖evalBlock (2^m) a w‖^2 + ‖evalBlock (2^m) b w‖^2 = 2 * (2^m : ℝ) := by
  induction m with
  | zero =>
    refine ⟨fun _ => 1, fun _ => 1, by simp, by simp, ?_⟩
    intro w hw
    norm_num [evalBlock]
  | succ m ih =>
    obtain ⟨a,b,ha,hb,hE⟩ := ih
    let n : ℕ := 2^m
    have hlen : 2^(m+1) = n+n := by simp [n,pow_succ,Nat.mul_two]
    refine ⟨block n a b, block n a (fun j => - b j), ?_, ?_, ?_⟩
    · intro j hj
      rw [hlen] at hj
      by_cases h : j < n
      · simpa [block,h] using ha j h
      · simpa [block,h] using hb (j-n) (show j-n<n by omega)
    · intro j hj
      rw [hlen] at hj
      by_cases h : j < n
      · simpa [block,h] using ha j h
      · simpa [block,h] using hb (j-n) (show j-n<n by omega)
    · intro w hw
      have hneg : evalBlock n (fun j => -b j) w = -evalBlock n b w := by
        simp [evalBlock,Finset.sum_neg_distrib]
      rw [hlen,evalBlock_join,evalBlock_join,hneg,mul_neg,← sub_eq_add_neg,
        parallelogram_law_with_norm ℂ, norm_mul, norm_pow, hw, one_pow, one_mul, hE w hw]
      ring

theorem exists_signs (m : ℕ) : ∃ a b : ℕ → ℂ,
    (∀ j < 2 ^ m, ‖a j‖ = 1) ∧ (∀ j < 2 ^ m, ‖b j‖ = 1) ∧
    ∀ w : ℂ, ‖w‖ = 1 →
      (2 ^ m : ℝ) ≤ (‖∑ j ∈ Finset.range (2 ^ m), a j * w ^ j‖ +
                       ‖∑ j ∈ Finset.range (2 ^ m), b j * w ^ j‖) ^ 2 := by
  obtain ⟨a,b,ha,hb,hE⟩ := exists_signs_sq m
  refine ⟨a,b,ha,hb,?_⟩
  intro w hw
  change (2^m : ℝ) ≤ (‖evalBlock (2^m) a w‖ + ‖evalBlock (2^m) b w‖)^2
  have hpos := mul_nonneg (norm_nonneg (evalBlock (2^m) a w)) (norm_nonneg (evalBlock (2^m) b w))
  nlinarith [hE w hw, show 0 ≤ (2^m : ℝ) by positivity]

theorem exists_amplitude (R : ℝ) (hR : 0 < R) : ∃ N : ℕ, 0 < N ∧ ∃ a b : ℕ → ℂ,
    (∀ j < N, ‖a j‖ ≤ 1) ∧ (∀ j < N, ‖b j‖ ≤ 1) ∧
    ∀ w : ℂ, ‖w‖ = 1 →
      R ≤ ‖∑ j ∈ Finset.range N, a j * w^j‖ + ‖∑ j ∈ Finset.range N, b j * w^j‖ := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (R^2) (by norm_num : (1:ℝ) < 2)
  obtain ⟨a,b,ha,hb,hE⟩ := exists_signs m
  refine ⟨2^m,by positivity,a,b,fun j hj => (ha j hj).le,fun j hj => (hb j hj).le,?_⟩
  intro w hw
  apply le_of_not_gt
  intro h
  have hnon := add_nonneg
    (norm_nonneg (∑ j ∈ Finset.range (2^m), a j * w^j))
    (norm_nonneg (∑ j ∈ Finset.range (2^m), b j * w^j))
  nlinarith [hE w hw, mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg hR hnon)]

end RudinShapiro

/- Une bosse assez étroite a au plus un grand translaté en chaque point du cercle. -/
open scoped BigOperators
open OMA.S_mo_393960

namespace SidonGeometry

lemma circle_primitive (N : ℕ) (hN : 0 < N) :
    ∃ ζ : Circle, IsPrimitiveRoot ζ N := by
  let ζ := Circle.exp (2 * Real.pi / N)
  have he : (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / N) := by
    change Complex.exp (((2 * Real.pi / N : ℝ) : ℂ) * Complex.I) = _
    congr 1
    push_cast
    ring
  have hζ : IsPrimitiveRoot (Circle.coeHom ζ) N := by
    change IsPrimitiveRoot (ζ : ℂ) N
    rw [he]
    exact Complex.isPrimitiveRoot_exp N hN.ne'
  exact ⟨ζ, hζ.of_map_of_injective Circle.coe_injective⟩

lemma finite_circle_separation {N : ℕ} (hN : 0 < N) (z : Fin N → Circle)
    (hz : Function.Injective z) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ i j, i ≠ j → ρ ≤ ‖(z i : ℂ) - (z j : ℂ)‖ := by
  classical
  let d : Fin N × Fin N → ℝ := fun ij =>
    if ij.1 = ij.2 then 1 else ‖(z ij.1 : ℂ) - (z ij.2 : ℂ)‖
  have hd : ∀ ij, 0 < d ij := by
    intro ij
    dsimp [d]
    split_ifs with h
    · norm_num
    · apply norm_pos_iff.mpr
      intro he
      exact h (hz (Circle.coe_injective (sub_eq_zero.mp he)))
  have hn : (Finset.univ : Finset (Fin N × Fin N)).Nonempty :=
    ⟨(⟨0,hN⟩,⟨0,hN⟩), Finset.mem_univ _⟩
  obtain ⟨ij, _, hij⟩ := Finset.exists_min_image Finset.univ d hn
  refine ⟨d ij, hd ij, ?_⟩
  intro i j h
  have hh := hij (i,j) (Finset.mem_univ _)
  simpa [d, h] using hh

lemma rotated_distance (z w x : Circle) :
    ‖((z*x : Circle) : ℂ) - ((w*x : Circle) : ℂ)‖ = ‖(z : ℂ) - (w : ℂ)‖ := by
  simp only [Circle.coe_mul, ← sub_mul, norm_mul, Circle.norm_coe, mul_one]

lemma sum_bound_of_separated {N : ℕ} (hN : 0 < N) (z : Fin N → Circle)
    {ρ ε δ : ℝ}
    (hsep : ∀ i j, i ≠ j → ρ ≤ ‖(z i : ℂ) - (z j : ℂ)‖)
    (hε : 0 < ε) (hερ : ε ≤ ρ/4) (hεN : ε ≤ 1/(8*(N:ℝ)))
    (f g : C(Circle,ℂ)) (hδ : δ < ε) (hf : IsBump 1 δ f) (hg : ‖g-f‖ < ε)
    (u : Fin N → ℂ) (hu : ∀ j, ‖u j‖ ≤ 1) (x : Circle) :
    ‖∑ j, u j * g (z j*x)‖ ≤ 3 := by
  classical
  have hNp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hprod : (N:ℝ)*ε ≤ 1/8 := by
    have := (le_div_iff₀ (by positivity : 0 < 8*(N:ℝ))).mp hεN
    nlinarith
  have happ (j : Fin N) : ‖g (z j*x)‖ ≤ ‖f (z j*x)‖ + ε := by
    have he := (g-f).norm_coe_le_norm (z j*x)
    have ht := norm_add_le (g (z j*x) - f (z j*x)) (f (z j*x))
    simp only [ContinuousMap.sub_apply] at he
    rw [sub_add_cancel] at ht
    linarith
  have hterm (j : Fin N) : ‖u j * g (z j*x)‖ ≤ ‖g (z j*x)‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu j)
  by_cases hn : ∃ i : Fin N, ‖((z i*x : Circle):ℂ)-1‖ ≤ δ
  · obtain ⟨i, hi⟩ := hn
    have hout (j : Fin N) (hji : j ≠ i) : δ < ‖((z j*x : Circle):ℂ)-1‖ := by
      by_contra hj
      have hj' := le_of_not_gt hj
      have hs := hsep j i hji
      rw [← rotated_distance (z j) (z i) x] at hs
      have ht := dist_triangle (((z j*x : Circle):ℂ)) (1:ℂ) (((z i*x : Circle):ℂ))
      simp only [dist_eq_norm] at ht
      rw [norm_sub_rev (1:ℂ) (((z i*x : Circle):ℂ))] at ht
      linarith
    have hb (j : Fin N) : ‖u j * g (z j*x)‖ ≤ (if j=i then 1 else 0) + 2*ε := by
      by_cases hj : j=i
      · subst j
        have hv := f.norm_coe_le_norm (z i*x)
        have hnorm := hf.2.2.1
        simp only [ite_true]
        linarith [happ i, hterm i]
      · have hv := hf.2.2.2 (z j*x) (by simpa using hout j hj)
        simp only [if_neg hj]
        linarith [happ j, hterm j]
    calc
      ‖∑ j, u j * g (z j*x)‖ ≤ ∑ j, ‖u j * g (z j*x)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin N, ((if j=i then (1:ℝ) else 0) + 2*ε) :=
        Finset.sum_le_sum (fun j _ => hb j)
      _ = 1 + (N:ℝ)*(2*ε) := by simp [Finset.sum_add_distrib]
      _ ≤ 3 := by nlinarith
  · have hb (j : Fin N) : ‖u j * g (z j*x)‖ ≤ 2*ε := by
      have hj : δ < ‖((z j*x : Circle):ℂ)-1‖ := lt_of_not_ge (fun h => hn ⟨j,h⟩)
      have hv := hf.2.2.2 (z j*x) (by simpa using hj)
      linarith [happ j, hterm j]
    calc
      ‖∑ j, u j * g (z j*x)‖ ≤ ∑ j, ‖u j * g (z j*x)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin N, 2*ε := Finset.sum_le_sum (fun j _ => hb j)
      _ = (N:ℝ)*(2*ε) := by simp
      _ ≤ 3 := by nlinarith

lemma exists_rotation_bump_control (N : ℕ) (hN : 0 < N) :
    ∃ ζ : Circle, IsPrimitiveRoot ζ N ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ (δ : ℝ) (f g : C(Circle,ℂ)), δ < ε → IsBump 1 δ f → ‖g-f‖ < ε →
        (1/2 ≤ ‖g 1‖ ∧ ∀ u : Fin N → ℂ, (∀j, ‖u j‖≤1) →
          ∀ x : Circle, ‖∑ j, u j * g (ζ^j.val*x)‖≤3) := by
  classical
  obtain ⟨ζ,hζ⟩ := circle_primitive N hN
  have hz : Function.Injective (fun j : Fin N => ζ^j.val) := by
    intro i j h
    exact Fin.ext (hζ.pow_inj i.isLt j.isLt h)
  obtain ⟨ρ,hρ,hsep⟩ := finite_circle_separation hN (fun j => ζ^j.val) hz
  let ε : ℝ := min (ρ/4) (1/(8*(N:ℝ)))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεN : ε ≤ 1/(8*(N:ℝ)) := min_le_right _ _
  have hεsmall : ε ≤ 1/8 := by
    have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
    calc
      ε ≤ 1/(8*(N:ℝ)) := hεN
      _ ≤ 1/8 := by gcongr; nlinarith
  refine ⟨ζ,hζ,ε,hε,?_⟩
  intro δ f g hδ hf hg
  constructor
  · have he := (g-f).norm_coe_le_norm 1
    have ht := norm_sub_norm_le (f 1) (g 1)
    simp only [ContinuousMap.sub_apply, hf.2.1, norm_one] at he ht
    rw [norm_sub_rev] at ht
    linarith
  · intro u hu x
    exact sum_bound_of_separated hN (fun j => ζ^j.val) hsep hε
      (min_le_left _ _) hεN f g hδ hf hg u hu x

end SidonGeometry

/- Toute fonction de la clôture du sous-espace spectral est limite de polynômes à fréquences dans E. -/
open scoped BigOperators
namespace SidonApprox
open OMA.S_mo_393960

theorem finite_approx {E : Set ℤ} {f : C(Circle, ℂ)}
    (hf : f ∈ spectralSpan E) {η : ℝ} (hη : 0 < η) :
    ∃ (s : Finset ℤ) (a : ℤ → ℂ), (s : Set ℤ) ⊆ E ∧
      ‖(∑ k ∈ s, a k • character k) - f‖ < η := by
  classical
  change f ∈ closure (↑(Submodule.span ℂ (character '' E)) : Set C(Circle, ℂ)) at hf
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf η hη
  obtain ⟨l, hl, hlg⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).mp hg
  refine ⟨l.support, l, (Finsupp.mem_supported ℂ l).mp hl, ?_⟩
  have heq : (∑ k ∈ l.support, l k • character k) = g := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using hlg
  rw [heq]
  simpa only [dist_eq_norm, norm_sub_rev] using hfg

end SidonApprox

/- La rotation multiplie chaque coefficient par un caractère. Appliquer l’inégalité de Sidon aux deux sommes de translatés. -/
open OMA.S_mo_393960
open scoped BigOperators

namespace SidonBound

private theorem eval_poly (s : Finset ℤ) (a : ℤ → ℂ) (z : Circle) :
    (∑ k ∈ s, a k • character k) z = ∑ k ∈ s, a k * (z : ℂ) ^ k := by
  simp [character]

private theorem turn (ζ x : Circle) (j : ℕ) (k : ℤ) :
    ((ζ ^ j * x : Circle) : ℂ) ^ k = ((ζ : ℂ) ^ k) ^ j * (x : ℂ) ^ k := by
  rw [Circle.coe_mul, Circle.coe_pow, mul_zpow]
  congr 1
  simp only [← zpow_natCast, ← zpow_mul, mul_comm (j : ℤ) k]

private theorem rotated (s : Finset ℤ) (a : ℤ → ℂ) (N : ℕ)
    (u : ℕ → ℂ) (ζ x : Circle) :
    (∑ k ∈ s, (a k * ∑ j ∈ Finset.range N, u j * ((ζ : ℂ) ^ k) ^ j) • character k) x =
      ∑ j ∈ Finset.range N, u j * (∑ k ∈ s, a k • character k) (ζ ^ j * x) := by
  simp only [eval_poly, turn, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem estimate {E : Set ℤ} {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (sid : ∀ t : Finset ℤ, (t : Set ℤ) ⊆ E → ∀ b : ℤ → ℂ,
      (∑ k ∈ t, ‖b k‖) ≤ C * ‖∑ k ∈ t, b k • character k‖)
    (s : Finset ℤ) (hs : (s : Set ℤ) ⊆ E) (a : ℤ → ℂ) (N : ℕ)
    (u v : ℕ → ℂ) (ζ : Circle)
    (four : ∀ w : ℂ, ‖w‖ = 1 → R ≤
      ‖∑ j ∈ Finset.range N, u j * w ^ j‖ + ‖∑ j ∈ Finset.range N, v j * w ^ j‖)
    (hu : ∀ x : Circle,
      ‖∑ j ∈ Finset.range N, u j * (∑ k ∈ s, a k • character k) (ζ ^ j * x)‖ ≤ 3)
    (hv : ∀ x : Circle,
      ‖∑ j ∈ Finset.range N, v j * (∑ k ∈ s, a k • character k) (ζ ^ j * x)‖ ≤ 3) :
    R * ‖(∑ k ∈ s, a k • character k) 1‖ ≤ 6 * C := by
  classical
  let F (c : ℕ → ℂ) (k : ℤ) := ∑ j ∈ Finset.range N, c j * ((ζ : ℂ) ^ k) ^ j
  have bound (c : ℕ → ℂ) (hc : ∀ x : Circle,
      ‖∑ j ∈ Finset.range N, c j * (∑ k ∈ s, a k • character k) (ζ ^ j * x)‖ ≤ 3) :
      (∑ k ∈ s, ‖a k‖ * ‖F c k‖) ≤ C * 3 := by
    have h := sid s hs (fun k => a k * F c k)
    simp only [norm_mul] at h
    apply h.trans (mul_le_mul_of_nonneg_left _ hC)
    apply (ContinuousMap.norm_le _ (by norm_num : (0 : ℝ) ≤ 3)).2
    intro x
    exact (rotated s a N c ζ x) ▸ hc x
  have atOne : ‖(∑ k ∈ s, a k • character k) 1‖ ≤ ∑ k ∈ s, ‖a k‖ := by
    simpa [eval_poly] using (norm_sum_le s a)
  calc
    R * ‖(∑ k ∈ s, a k • character k) 1‖ ≤ R * (∑ k ∈ s, ‖a k‖) :=
      mul_le_mul_of_nonneg_left atOne hR
    _ = ∑ k ∈ s, R * ‖a k‖ := Finset.mul_sum ..
    _ ≤ ∑ k ∈ s, (‖a k‖ * ‖F u k‖ + ‖a k‖ * ‖F v k‖) := by
      apply Finset.sum_le_sum
      intro k _
      rw [mul_comm R, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact four _ (by rw [norm_zpow, Circle.norm_coe, one_zpow])
    _ ≤ 6 * C := by
      rw [Finset.sum_add_distrib]
      linarith [bound u hu, bound v hv]

end SidonBound

/- Choisir une amplification supérieure à douze fois la constante de Sidon donne la contradiction. -/
open scoped BigOperators
namespace SidonFinal
open OMA.S_mo_393960

theorem not_bumpBasis_of_isSidon {E : Set ℤ} (hSidon : IsSidon E) :
    ¬ IsBumpBasis (spectralSpan E : Set C(Circle, ℂ)) := by
  classical
  intro hBump
  obtain ⟨C, hC, hSid⟩ := hSidon
  have hR : 0 < 12*C+1 := by positivity
  obtain ⟨N, hN, u, v, hu, hv, hFour⟩ := RudinShapiro.exists_amplitude (12*C+1) hR
  obtain ⟨ζ, _, ε, hε, hRot⟩ := SidonGeometry.exists_rotation_bump_control N hN
  obtain ⟨δ, hδε, f, hf, hb⟩ := hBump 1 (by simp) ε hε
  obtain ⟨s, a, hs, hApprox⟩ := SidonApprox.finite_approx hf hε
  let P : C(Circle, ℂ) := ∑ k ∈ s, a k • character k
  obtain ⟨hOne, hBound⟩ := hRot δ f P hδε hb hApprox
  have hBound' (w : ℕ → ℂ) (hw : ∀ j < N, ‖w j‖ ≤ 1) (x : Circle) :
      ‖∑ j ∈ Finset.range N, w j * P (ζ^j*x)‖ ≤ 3 := by
    have H := hBound (fun j : Fin N => w j) (fun j => hw j j.isLt) x
    rw [← Fin.sum_univ_eq_sum_range]
    exact H
  have h := SidonBound.estimate hC.le hR.le hSid s hs a N u v ζ hFour
    (hBound' u hu) (hBound' v hv)
  change (12*C+1)*‖P 1‖ ≤ 6*C at h
  nlinarith

end SidonFinal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393960.main) := by
  rintro ⟨E, hSidon, _, hBumps⟩
  exact SidonFinal.not_bumpBasis_of_isSidon hSidon hBumps
