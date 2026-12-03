import Mathlib

/-!
Private coefficient change of variable for the rational diagonal of A275452.
Only formal power series over Q are used; no analytic residue theorem is assumed.
-/

namespace A275452Residue

open PowerSeries Finset
noncomputable section

local notation "PS" => PowerSeries ℚ
local notation "∂" => PowerSeries.derivative ℚ

lemma coeff_X_derivative (f : PS) (n : ℕ) :
    coeff n (X * ∂ f) = (n:ℚ) * coeff n f := by
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [show (X : PS) = X^1 by simp, coeff_X_pow_mul, coeff_derivative]
    push_cast
    ring

lemma residue_kernel (D : PS) (m : ℕ) :
    coeff m ((D⁻¹)^m + X * ∂ D * (D⁻¹)^(m+1)) = if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ m =>
    have hd : X * ∂ ((D⁻¹)^(m+1)) =
        -C ((m+1:ℕ):ℚ) * (X * ∂ D * (D⁻¹)^(m+2)) := by
      rw [derivative_pow,derivative_inv']
      simp only [Nat.add_sub_cancel]
      rw [show ((m+1:ℕ):PS) = C ((m+1:ℕ):ℚ) by simp]
      rw [show m+2 = m+1+1 by omega, pow_succ, pow_succ]
      ring
    have he := congrArg (coeff (m+1)) hd
    rw [coeff_X_derivative] at he
    simp only [neg_mul, map_neg, coeff_C_mul] at he
    have hm : ((m+1:ℕ):ℚ) ≠ 0 := by positivity
    have hz : coeff (m+1) ((D⁻¹)^(m+1)) +
        coeff (m+1) (X * ∂ D * (D⁻¹)^(m+2)) = 0 := by
      apply (mul_eq_zero.mp (show ((m+1:ℕ):ℚ) *
        (coeff (m+1) ((D⁻¹)^(m+1)) +
         coeff (m+1) (X * ∂ D * (D⁻¹)^(m+2))) = 0 by linarith)).resolve_left hm
    simpa only [map_add, Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd,
      Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, if_false] using hz

lemma residue_monomial (D : PS) (hD : constantCoeff D ≠ 0) (k l : ℕ) :
    coeff (k+l) ((X*D)^k * ∂ (X*D) * (D⁻¹)^(k+l+1)) =
      if l = 0 then 1 else 0 := by
  have hDE := PowerSeries.mul_inv_cancel D hD
  have hp : D^k * (D⁻¹)^k = 1 := by rw [←mul_pow,hDE,one_pow]
  have he : (X*D)^k * ∂ (X*D) * (D⁻¹)^(k+l+1) =
      X^k * ((D⁻¹)^l + X * ∂ D * (D⁻¹)^(l+1)) := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one]
    rw [mul_pow, show k+l+1 = k+(l+1) by omega, pow_add]
    calc
      _ = X^k * ((D^k*(D⁻¹)^k)*(D*D⁻¹)*(D⁻¹)^l +
          (D^k*(D⁻¹)^k)*X*∂ D*(D⁻¹)^(l+1)) := by rw [pow_succ]; ring
      _ = _ := by rw [hp,hDE]; ring
  rw [he, Nat.add_comm k l, coeff_X_pow_mul]
  exact residue_kernel D l

theorem coefficient_change (f D : PS) (hD : constantCoeff D ≠ 0) (n : ℕ) :
    coeff n (f.subst (X*D) * ∂ (X*D) * (D⁻¹)^(n+1)) = coeff n f := by
  let U : PS := X*D
  have hU : HasSubst U := HasSubst.of_constantCoeff_zero' (by simp [U])
  let J : PS := ∂ U * (D⁻¹)^(n+1)
  rw [mul_assoc]
  change coeff n (f.subst U * J) = coeff n f
  conv_lhs => rw [f.eq_X_pow_mul_shift_add_trunc (n+1)]
  rw [subst_add hU,subst_mul hU,
    subst_pow hU,subst_X hU,add_mul,map_add]
  have hhigh (g : PS) : coeff n (U^(n+1)*g*J) = 0 := by
    have he : U^(n+1)*g*J = X^(n+1)*(D^(n+1)*g*J) := by dsimp [U]; rw [mul_pow]; ring
    rw [he,coeff_X_pow_mul',if_neg (by omega)]
  rw [hhigh,zero_add]
  have ht : (trunc (n+1) f : PS).subst U =
      ∑ k ∈ range (n+1), C (coeff k f) * U^k := by
    rw [subst_coe hU]
    exact eval₂_trunc_eq_sum_range U C (n+1) f
  rw [ht,Finset.sum_mul,map_sum]
  rw [Finset.sum_eq_single n]
  · rw [mul_assoc,coeff_C_mul]
    have he : coeff n (U^n*J) = 1 := by
      simpa [U,J,mul_assoc] using residue_monomial D hD n 0
    rw [he,mul_one]
  · intro k hk hkn
    have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [mul_assoc,coeff_C_mul]
    have he : coeff n (U^k*J) = 0 := by
      have hl : n-k ≠ 0 := by omega
      have h := residue_monomial D hD k (n-k)
      simpa [U,J,Nat.add_sub_of_le hk',hl,mul_assoc] using h
    rw [he,mul_zero]
  · intro hn
    exact False.elim (hn (mem_range.mpr (Nat.lt_succ_self n)))

lemma cube_injective_at_one {f g : PS} (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) (hpow : f^3 = g^3) : f = g := by
  have hprod : (f-g)*(f^2+f*g+g^2) = 0 := by
    calc
      _ = f^3-g^3 := by ring
      _ = 0 := sub_eq_zero.mpr hpow
  have hnonzero : f^2+f*g+g^2 ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    norm_num [hf,hg] at hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hnonzero)

lemma binomial_cube (r : ℚ) :
    (PowerSeries.binomialSeries ℚ r)^3 = PowerSeries.binomialSeries ℚ (3*r) := by
  rw [show 3*r = (r+r)+r by ring,binomialSeries_add,binomialSeries_add]
  ring

def cubicD : PS := 3+3*X+X^2

lemma cubic_substitution (n : ℕ) (hn : 1 ≤ n) :
    (PowerSeries.binomialSeries ℚ (3*(n:ℚ)-2/3)).subst (X*cubicD) =
      (1+(X:PS))^(9*n-2) := by
  let U : PS := X*cubicD
  have hU0 : constantCoeff U = 0 := by simp [U]
  have hU : HasSubst U := HasSubst.of_constantCoeff_zero' hU0
  let f : PS := PowerSeries.binomialSeries ℚ (3*(n:ℚ)-2/3)
  have hf : constantCoeff (f.subst U) = 1 := by
    have h := constantCoeff_subst_eq_zero hU0 (f-1) (by simp [f])
    rw [subst_sub hU] at h
    have hone : (1:PS).subst U = 1 := by
      rw [←coe_substAlgHom hU,map_one]
    have h' : constantCoeff (f.subst U - (1:PS).subst U) = 0 := h
    rw [map_sub,hone,map_one] at h'
    exact sub_eq_zero.mp h'
  change f.subst U = (1+(X:PS))^(9*n-2)
  apply cube_injective_at_one hf (by simp)
  have hnat : 3*(3*(n:ℚ)-2/3) = ((9*n-2:ℕ):ℚ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hc : f^3 = (1+(X:PS))^(9*n-2) := by
    dsimp [f]
    rw [binomial_cube,hnat,binomialSeries_nat]
  have hbase : 1+U = (1+(X:PS))^3 := by dsimp [U,cubicD]; ring
  calc
    (f.subst U)^3 = (f^3).subst U := (subst_pow hU f 3).symm
    _ = ((1+(X:PS))^(9*n-2)).subst U := by rw [hc]
    _ = (1+U)^(9*n-2) := by
      rw [subst_pow hU,subst_add hU,subst_X hU]
      congr 2
      rw [←coe_substAlgHom hU,map_one]
    _ = ((1+(X:PS))^(9*n-2))^3 := by rw [hbase,←pow_mul,←pow_mul]; congr 1; omega

theorem rational_coefficient (n : ℕ) :
    coeff (2*n) (3*(1+(X:PS))^(9*n)*(cubicD⁻¹)^(2*n+1)) =
      Ring.choose (3*(n:ℚ)-2/3) (2*n) := by
  by_cases hn : n = 0
  · subst n
    norm_num [coeff_zero_eq_constantCoeff,cubicD,Ring.choose_zero_right,map_ofNat]
  have hn1 : 1 ≤ n := by omega
  have hD : constantCoeff cubicD ≠ 0 := by norm_num [cubicD,map_ofNat]
  have h := coefficient_change (PowerSeries.binomialSeries ℚ (3*(n:ℚ)-2/3)) cubicD hD (2*n)
  rw [cubic_substitution n hn1] at h
  have hd3 : ∂ (3:PS) = 0 := (∂).map_natCast 3
  have hd : ∂ (X*cubicD) = 3*(1+(X:PS))^2 := by
    simp only [cubicD,Derivation.leibniz,derivative_X,derivative_pow,map_add,
      hd3,smul_eq_mul]
    norm_num
    ring
  rw [hd] at h
  have he : (1+(X:PS))^(9*n-2)*(3*(1+(X:PS))^2) = (3:PS)*(1+(X:PS))^(9*n) := by
    calc
      _ = 3*((1+(X:PS))^(9*n-2)*(1+(X:PS))^2) := by ring
      _ = _ := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
  simpa only [he,binomialSeries_coeff,smul_eq_mul,mul_one] using h

end
end A275452Residue


namespace A275453Rational

open PowerSeries
noncomputable section
local notation "PS" => PowerSeries ℚ
local notation "∂" => PowerSeries.derivative ℚ

lemma positive_coefficient (k : ℕ) :
    coeff k (3*(1+(X:PS))*(A275452Residue.cubicD⁻¹)^(k+1)) =
      Ring.choose (-1/3:ℚ) k := by
  let D := A275452Residue.cubicD
  let U : PS := X*D
  let f : PS := PowerSeries.binomialSeries ℚ (-1/3:ℚ)
  have hD : constantCoeff D ≠ 0 := by norm_num [D,A275452Residue.cubicD,map_ofNat]
  have hU0 : constantCoeff U = 0 := by simp [U]
  have hU : HasSubst U := HasSubst.of_constantCoeff_zero' hU0
  have hone : PowerSeries.binomialSeries ℚ (1:ℚ) = 1+(X:PS) := by
    simpa using (binomialSeries_nat (R:=ℚ) (A:=ℚ) 1)
  have hc : f^3*(1+(X:PS)) = 1 := by
    dsimp [f]
    rw [A275452Residue.binomial_cube,show 3*(-1/3:ℚ) = -1 by norm_num,
      ←hone,←binomialSeries_add]
    norm_num
  have hbase : 1+U = (1+(X:PS))^3 := by dsimp [U,D,A275452Residue.cubicD];ring
  have hsub : (f.subst U)^3*(1+U) = 1 := by
    have h := congrArg (substAlgHom hU) hc
    simpa only [map_mul,map_pow,map_add,map_one,substAlgHom_X,coe_substAlgHom] using h
  have hf : constantCoeff (f.subst U) = 1 := by
    have h := constantCoeff_subst_eq_zero hU0 (f-1) (by simp [f])
    rw [subst_sub hU] at h
    have h1 : (1:PS).subst U = 1 := by rw [←coe_substAlgHom hU,map_one]
    have h' : constantCoeff (f.subst U - (1:PS).subst U) = 0 := h
    rw [map_sub,h1,map_one] at h'
    exact sub_eq_zero.mp h'
  have hp : f.subst U*(1+(X:PS)) = 1 := by
    apply A275452Residue.cube_injective_at_one (by simp [hf]) (by simp)
    rw [mul_pow,←hbase,hsub,one_pow]
  have hd3 : ∂ (3:PS) = 0 := (∂).map_natCast 3
  have hd : ∂ U = 3*(1+(X:PS))^2 := by
    simp only [U,D,A275452Residue.cubicD,Derivation.leibniz,derivative_X,
      derivative_pow,map_add,hd3,smul_eq_mul]
    norm_num
    ring
  have he : f.subst U * ∂ U = 3*(1+(X:PS)) := by
    rw [hd]
    calc
      _ = 3*(1+(X:PS))*(f.subst U*(1+(X:PS))) := by ring
      _ = _ := by rw [hp,mul_one]
  have h := A275452Residue.coefficient_change f D hD k
  change coeff k (f.subst U*∂ U*(D⁻¹)^(k+1)) = coeff k f at h
  rw [he] at h
  simpa only [D,f,binomialSeries_coeff,smul_eq_mul,mul_one] using h

def cubicDMinus : PS := 3-3*X+X^2

theorem negative_coefficient (k : ℕ) :
    coeff k (3*(1-(X:PS))*(cubicDMinus⁻¹)^(k+1)) =
      Ring.multichoose (1/3:ℚ) k := by
  let D := A275452Residue.cubicD
  let T := rescale (-1:ℚ)
  have hD : constantCoeff D ≠ 0 := by norm_num [D,A275452Residue.cubicD,map_ofNat]
  have hDm : constantCoeff cubicDMinus ≠ 0 := by norm_num [cubicDMinus,map_ofNat]
  have hTD : T D = cubicDMinus := by
    simp only [T,D,A275452Residue.cubicD,map_add,map_mul,map_pow,map_ofNat,rescale_neg_one_X]
    dsimp [cubicDMinus]
    ring
  have hTI : T (D⁻¹) = cubicDMinus⁻¹ := by
    apply (eq_inv_iff_mul_eq_one hDm).mpr
    rw [←hTD,←map_mul,PowerSeries.inv_mul_cancel D hD,map_one]
  have ht : T (3*(1+(X:PS))*(D⁻¹)^(k+1)) =
      3*(1-(X:PS))*(cubicDMinus⁻¹)^(k+1) := by
    simp only [map_mul,map_pow,map_ofNat,map_add,map_one,hTI]
    simp only [T,rescale_neg_one_X,sub_eq_add_neg]
  have h := coeff_rescale (3*(1+(X:PS))*(D⁻¹)^(k+1)) (-1:ℚ) k
  rw [show rescale (-1:ℚ) (3*(1+(X:PS))*(D⁻¹)^(k+1)) =
      3*(1-(X:PS))*(cubicDMinus⁻¹)^(k+1) from ht] at h
  rw [show coeff k (3*(1+(X:PS))*(D⁻¹)^(k+1)) = Ring.choose (-1/3:ℚ) k
    from positive_coefficient k] at h
  rw [h]
  rw [show (-1/3:ℚ) = -(1/3:ℚ) by norm_num,Ring.choose_neg',Units.smul_def,zsmul_eq_mul,
    Int.cast_negOnePow_natCast,←mul_assoc,←mul_pow]
  norm_num

section PolynomialCertificate
variable {R : Type*} [CommRing R]

theorem coefficient_section_three (f0 f1 f2 : PowerSeries R) (n : ℕ) :
    coeff (3*n) (expand 3 (by decide) f0 + X*expand 3 (by decide) f1 +
      X^2*expand 3 (by decide) f2) = coeff n f0 := by
  rw [map_add,map_add,coeff_expand_mul]
  have h1 : coeff (3*n) (X*expand 3 (by decide) f1) = 0 := by
    rw [show (X:PowerSeries R) = X^1 by simp,coeff_X_pow_mul']
    split_ifs with hn
    · apply coeff_expand_of_not_dvd
      rintro ⟨k,hk⟩
      omega
    · rfl
  have h2 : coeff (3*n) (X^2*expand 3 (by decide) f2) = 0 := by
    rw [coeff_X_pow_mul']
    split_ifs with hn
    · apply coeff_expand_of_not_dvd
      rintro ⟨k,hk⟩
      omega
    · rfl
  rw [h1,h2,add_zero,add_zero]

def d0 (x z : R) : R := 27-81*x+x^2-z
def d1 (x : R) : R := -81+36*x
def d2 (x : R) : R := 108-9*x
def b0 (x : R) : R := 27-63*x
def b1 (x : R) : R := -81+21*x
def b2 (x : R) : R := 99-3*x

def sectionQ (x z : R) : R :=
  (d0 x z)^3+x*(d1 x)^3+x^2*(d2 x)^3-3*x*d0 x z*d1 x*d2 x
def sectionP0 (x z : R) : R :=
  ((d0 x z)^2-x*d1 x*d2 x)*b0 x +
  (x*(d1 x)^2-x*d0 x z*d2 x)*b1 x +
  (x^2*(d2 x)^2-x*d0 x z*d1 x)*b2 x
def sectionP1 (x z : R) : R :=
  (x*(d2 x)^2-d0 x z*d1 x)*b0 x +
  ((d0 x z)^2-x*d1 x*d2 x)*b1 x +
  (x*(d1 x)^2-x*d0 x z*d2 x)*b2 x
def sectionP2 (x z : R) : R :=
  ((d1 x)^2-d0 x z*d2 x)*b0 x +
  (x*(d2 x)^2-d0 x z*d1 x)*b1 x +
  ((d0 x z)^2-x*d1 x*d2 x)*b2 x

theorem section_reconstruction (v z : R) :
    ((3-3*v+v^2)^3-z)*
      (sectionP0 (v^3) z+v*sectionP1 (v^3) z+v^2*sectionP2 (v^3) z) =
    3*(1-v)*(3-3*v+v^2)^2*sectionQ (v^3) z := by
  dsimp [sectionP0,sectionP1,sectionP2,sectionQ,d0,d1,d2,b0,b1,b2]
  ring

theorem section_const : sectionP0 (0:R) 0 = 19683 ∧ sectionQ (0:R) 0 = 19683 := by
  norm_num [sectionP0,sectionQ,d0,d1,d2,b0,b1,b2]

end PolynomialCertificate
end
end A275453Rational


/-! Private extension of the cubic change-of-residue identity to parameter 2/3.
It supplies the second numerator U₂=3 in the four cubically spaced cases.
It does not settle the non-equidistant parameters of A275454--A275459. -/
namespace A275453Rational

open PowerSeries
noncomputable section
local notation "PS" => PowerSeries ℚ
local notation "∂" => PowerSeries.derivative ℚ

lemma positive_coefficient_two_thirds (k : ℕ) :
    coeff k (3*(A275452Residue.cubicD⁻¹)^(k+1)) =
      Ring.choose (-2/3:ℚ) k := by
  let D := A275452Residue.cubicD
  let U : PS := X*D
  let f : PS := PowerSeries.binomialSeries ℚ (-2/3:ℚ)
  have hD : constantCoeff D ≠ 0 := by norm_num [D,A275452Residue.cubicD,map_ofNat]
  have hU0 : constantCoeff U = 0 := by simp [U]
  have hU : HasSubst U := HasSubst.of_constantCoeff_zero' hU0
  have htwo : PowerSeries.binomialSeries ℚ (2:ℚ) = (1+(X:PS))^2 := by
    simpa using (binomialSeries_nat (R:=ℚ) (A:=ℚ) 2)
  have hc : f^3*(1+(X:PS))^2 = 1 := by
    dsimp [f]
    rw [A275452Residue.binomial_cube,show 3*(-2/3:ℚ) = -2 by norm_num,
      ←htwo,←binomialSeries_add]
    norm_num
  have hbase : 1+U = (1+(X:PS))^3 := by dsimp [U,D,A275452Residue.cubicD];ring
  have hsub : (f.subst U)^3*(1+U)^2 = 1 := by
    have h := congrArg (substAlgHom hU) hc
    simpa only [map_mul,map_pow,map_add,map_one,substAlgHom_X,coe_substAlgHom] using h
  have hf : constantCoeff (f.subst U) = 1 := by
    have h := constantCoeff_subst_eq_zero hU0 (f-1) (by simp [f])
    rw [subst_sub hU] at h
    have h1 : (1:PS).subst U = 1 := by rw [←coe_substAlgHom hU,map_one]
    have h' : constantCoeff (f.subst U - (1:PS).subst U) = 0 := h
    rw [map_sub,h1,map_one] at h'
    exact sub_eq_zero.mp h'
  have hp : f.subst U*(1+(X:PS))^2 = 1 := by
    apply A275452Residue.cube_injective_at_one (by simp [hf]) (by simp)
    calc
      _ = (f.subst U)^3*((1+(X:PS))^3)^2 := by ring
      _ = (f.subst U)^3*(1+U)^2 := by rw [hbase]
      _ = _ := by simpa using hsub
  have hd3 : ∂ (3:PS) = 0 := (∂).map_natCast 3
  have hd : ∂ U = 3*(1+(X:PS))^2 := by
    simp only [U,D,A275452Residue.cubicD,Derivation.leibniz,derivative_X,
      derivative_pow,map_add,hd3,smul_eq_mul]
    norm_num
    ring
  have he : f.subst U * ∂ U = 3 := by
    rw [hd]
    calc
      _ = 3*(f.subst U*(1+(X:PS))^2) := by ring
      _ = _ := by rw [hp,mul_one]
  have h := A275452Residue.coefficient_change f D hD k
  change coeff k (f.subst U*∂ U*(D⁻¹)^(k+1)) = coeff k f at h
  rw [he] at h
  simpa only [D,f,binomialSeries_coeff,smul_eq_mul,mul_one] using h

theorem negative_coefficient_two_thirds (k : ℕ) :
    coeff k (3*(cubicDMinus⁻¹)^(k+1)) = Ring.multichoose (2/3:ℚ) k := by
  let D := A275452Residue.cubicD
  let T := rescale (-1:ℚ)
  have hD : constantCoeff D ≠ 0 := by norm_num [D,A275452Residue.cubicD,map_ofNat]
  have hDm : constantCoeff cubicDMinus ≠ 0 := by norm_num [cubicDMinus,map_ofNat]
  have hTD : T D = cubicDMinus := by
    simp only [T,D,A275452Residue.cubicD,map_add,map_mul,map_pow,map_ofNat,rescale_neg_one_X]
    dsimp [cubicDMinus]
    ring
  have hTI : T (D⁻¹) = cubicDMinus⁻¹ := by
    apply (eq_inv_iff_mul_eq_one hDm).mpr
    rw [←hTD,←map_mul,PowerSeries.inv_mul_cancel D hD,map_one]
  have ht : T (3*(D⁻¹)^(k+1)) = 3*(cubicDMinus⁻¹)^(k+1) := by
    simp only [map_mul,map_pow,map_ofNat,hTI]
  have h := coeff_rescale (3*(D⁻¹)^(k+1)) (-1:ℚ) k
  rw [show rescale (-1:ℚ) (3*(D⁻¹)^(k+1)) = 3*(cubicDMinus⁻¹)^(k+1) from ht] at h
  rw [show coeff k (3*(D⁻¹)^(k+1)) = Ring.choose (-2/3:ℚ) k
    from positive_coefficient_two_thirds k] at h
  rw [h]
  rw [show (-2/3:ℚ) = -(2/3:ℚ) by norm_num,Ring.choose_neg',Units.smul_def,zsmul_eq_mul,
    Int.cast_negOnePow_natCast,←mul_assoc,←mul_pow]
  norm_num

end
end A275453Rational

#print axioms A275453Rational.negative_coefficient_two_thirds
