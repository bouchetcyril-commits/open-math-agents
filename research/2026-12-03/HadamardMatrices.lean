import Mathlib

namespace DiagonalesRationnelles
open Matrix
open scoped Kronecker
noncomputable section
variable {R : Type*} [CommRing R]
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

def serie (A : Matrix m m R) : Matrix m m (PowerSeries R) :=
  Matrix.of fun i j => PowerSeries.mk fun k => (A^k) i j

def crayon (A : Matrix m m R) : Matrix m m (Polynomial R) :=
  1 - (Polynomial.X : Polynomial R) • A.map Polynomial.C

theorem kronecker_puissance (A : Matrix m m R) (B : Matrix n n R) (k : ℕ) :
    (A ⊗ₖ B)^k = (A^k) ⊗ₖ (B^k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact (Matrix.kroneckerMap_one_one _ zero_mul mul_zero (one_mul 1)).symm
  | succ k ih => rw [pow_succ,pow_succ,pow_succ,ih,Matrix.mul_kronecker_mul]

theorem coeff_produit (A : Matrix m m R) (B : Matrix n n R)
    (i j : m) (u v : n) (k : ℕ) :
    PowerSeries.coeff k (serie (A ⊗ₖ B) (i,u) (j,v)) =
      (PowerSeries.coeff k (serie A i j))*(PowerSeries.coeff k (serie B u v)) := by
  simp [serie,kronecker_puissance]

theorem crayon_serie (A : Matrix m m R) :
    ((Polynomial.coeToPowerSeries.ringHom : Polynomial R →+* PowerSeries R).mapMatrix (crayon A)) *
      serie A = 1 := by
  let f : Polynomial R →+* PowerSeries R := Polynomial.coeToPowerSeries.ringHom
  have he : f.mapMatrix (crayon A) = 1 - (PowerSeries.X : PowerSeries R) • A.map PowerSeries.C := by
    ext i j
    simp [crayon,RingHom.mapMatrix_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
      apply_ite,f]
    exact mul_comm _ _
  change f.mapMatrix (crayon A) * _ = _
  rw [he,sub_mul,one_mul,Matrix.smul_mul]
  ext i j k
  rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,map_sub]
  cases k with
  | zero =>
    simp [serie,PowerSeries.coeff_zero_X_mul,Matrix.one_apply]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul,Matrix.mul_apply,map_sum]
    simp only [Matrix.map_apply,PowerSeries.coeff_C_mul,serie,Matrix.of_apply,PowerSeries.coeff_mk]
    rw [pow_succ',Matrix.mul_apply,sub_self]
    by_cases h : i=j <;> simp [Matrix.one_apply,h]

theorem quotient (A : Matrix m m R) (i j : m) :
    ∃ P Q : Polynomial R, Q.coeff 0 = 1 ∧
      (Q : PowerSeries R) * serie A i j = (P : PowerSeries R) := by
  let M := crayon A
  let f : Polynomial R →+* PowerSeries R := Polynomial.coeToPowerSeries.ringHom
  refine ⟨M.adjugate i j,M.det,?_,?_⟩
  · have hm : (Polynomial.evalRingHom (0:R)).mapMatrix M = 1 := by
      ext k l
      by_cases h : k=l <;> simp [M,crayon,RingHom.mapMatrix_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,h]
    calc
      M.det.coeff 0 = (Polynomial.evalRingHom (0:R)) M.det := Polynomial.coeff_zero_eq_eval_zero M.det
      _ = ((Polynomial.evalRingHom (0:R)).mapMatrix M).det := (Polynomial.evalRingHom (0:R)).map_det M
      _ = 1 := by rw [hm,Matrix.det_one]
  · have h := congrArg (fun U => (f.mapMatrix M).adjugate * U) (crayon_serie A)
    change (f.mapMatrix M).adjugate * (f.mapMatrix M * serie A) = _ at h
    rw [←mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,one_mul,mul_one] at h
    have hh := congrArg (fun U : Matrix m m (PowerSeries R) => U i j) h
    rw [←RingHom.map_det,←RingHom.map_adjugate] at hh
    exact hh

end
end DiagonalesRationnelles
#print axioms DiagonalesRationnelles.quotient
#print axioms DiagonalesRationnelles.coeff_produit
