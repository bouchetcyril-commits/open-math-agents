import Mathlib

/-!
Majorant de rejet et factorisation du noyau après éclatement du sommet i.
Les variables indexées par ι sont celles autres que i.
-/
namespace SimplexeBeta
open Finset
noncomputable section

theorem puissance_bornee {x k : ℝ} (hk : 0 < k) (hinf : k⁻¹ ≤ x) (hsup : x ≤ 1) (e : ℝ) :
    x ^ e ≤ k ^ max (-e) 0 := by
  have hx : 0 < x := lt_of_lt_of_le (inv_pos.mpr hk) hinf
  by_cases he : 0 ≤ e
  · rw [max_eq_right (by linarith),Real.rpow_zero]
    exact Real.rpow_le_one hx.le hsup he
  · rw [max_eq_left (by linarith),Real.rpow_neg_eq_inv_rpow]
    exact Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hk) hinf (by linarith)

theorem puissance_somme {ι : Type*} (I : Finset ι) {x : ℝ} (hx : 0 < x) (v : ι → ℝ) :
    x ^ (∑ j ∈ I, v j) = ∏ j ∈ I, x ^ v j := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert j I hj ih => rw [sum_insert hj,prod_insert hj,Real.rpow_add hx,ih]

variable {ι : Type*} (I : Finset ι)

def reste (a s : ℝ) (b u : ι → ℝ) : ℝ :=
  (1-s)^(a-1) * ∏ j ∈ I, (1-s*u j)^(b j-1)

theorem majorant {a s k : ℝ} (b u : ι → ℝ) (hk : 0 < k)
    (hs : 0 ≤ s) (hmax : k⁻¹ ≤ 1-s)
    (hu : ∀ j ∈ I, 0 ≤ s*u j ∧ s*u j ≤ 1/2) :
    reste I a s b u ≤ k^(max (1-a) 0) * (2:ℝ)^(∑ j ∈ I, max (1-b j) 0) := by
  rw [reste,puissance_somme I (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul
  · simpa only [neg_sub] using puissance_bornee hk hmax (by linarith : 1-s ≤ 1) (a-1)
  · apply Finset.prod_le_prod
    · intro j hj
      exact Real.rpow_nonneg (by linarith [(hu j hj).2]) _
    · intro j hj
      have h := puissance_bornee (by norm_num : (0:ℝ)<2)
        (by linarith [(hu j hj).2] : (2:ℝ)⁻¹ ≤ 1-s*u j)
        (by linarith [(hu j hj).1] : 1-s*u j ≤ 1) (b j-1)
      simpa only [neg_sub] using h
  · apply Finset.prod_nonneg
    intro j hj
    exact Real.rpow_nonneg (by linarith [(hu j hj).2]) _
  · exact Real.rpow_nonneg hk.le _

theorem noyau {s : ℝ} (hs : 0 < s) (a b : ℝ) (v w u : ι → ℝ) (hu : ∀ j ∈ I, 0 ≤ u j) :
    s^((I.card:ℝ)-1) * ((1-s)^(a-1) * s^(b-1)) *
        (∏ j ∈ I, (s*u j)^(v j-1) * (1-s*u j)^(w j-1)) =
    s^((∑ j ∈ I, v j)+b-2) * (∏ j ∈ I, (u j)^(v j-1)) * reste I a s w u := by
  rw [reste,Finset.prod_mul_distrib]
  have hprod : (∏ j ∈ I, (s*u j)^(v j-1)) =
      s^(∑ j ∈ I, (v j-1)) * ∏ j ∈ I, (u j)^(v j-1) := by
    rw [puissance_somme I hs,←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j hj => Real.mul_rpow hs.le (hu j hj)
  rw [hprod]
  have hex : (∑ j ∈ I, v j)+b-2 =
      ((I.card:ℝ)-1) + (b-1) + (∑ j ∈ I, (v j-1)) := by
    rw [Finset.sum_sub_distrib]
    simp
    ring
  rw [hex,Real.rpow_add hs,Real.rpow_add hs]
  ring

#print axioms majorant
#print axioms noyau
end
end SimplexeBeta
