import Mathlib

namespace SimplexeJacobien
open Matrix Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev E (ι : Type*) := Unit ⊕ ι

/-- Première carte : (s,u) donne (s, (s u_j)_j). -/
def jac1 (s : ℝ) (u : ι → ℝ) : Matrix (E ι) (E ι) ℝ :=
  fromBlocks (1 : Matrix Unit Unit ℝ) 0 (Matrix.of fun j _ => u j) (diagonal fun _ => s)

/-- Deuxième carte : remplacer s par la coordonnée restante s−Σ q_j. -/
def jac2 : Matrix (E ι) (E ι) ℝ :=
  fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.of fun _ _ => -1) 0 (1 : Matrix ι ι ℝ)

theorem determinant (s : ℝ) (u : ι → ℝ) :
    ((jac2 : Matrix (E ι) (E ι) ℝ) * jac1 s u).det = s^(Fintype.card ι) := by
  rw [Matrix.det_mul,jac1,jac2,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fromBlocks_zero₁₂]
  simp [Matrix.det_diagonal]

def direction (ds : ℝ) (du : ι → ℝ) : E ι → ℝ := Sum.elim (fun _ => ds) du

theorem action1 (s ds : ℝ) (u du : ι → ℝ) :
    (jac1 s u) *ᵥ direction ds du = direction ds (fun j => ds*u j+s*du j) := by
  ext i
  cases i with
  | inl i => simp [jac1,direction,Matrix.fromBlocks_mulVec]
  | inr j =>
    simp [jac1,direction,Matrix.mulVec,dotProduct,Matrix.diagonal,mul_ite,mul_comm]

theorem action2 (ds : ℝ) (dq : ι → ℝ) :
    jac2 *ᵥ direction ds dq = direction (ds-∑ j, dq j) dq := by
  ext i
  cases i with
  | inl i => simp [jac2,direction,Matrix.mulVec,dotProduct,sub_eq_add_neg]
  | inr j => simp [jac2,direction,Matrix.fromBlocks_mulVec]

def carte (s : ℝ) (u : ι → ℝ) : E ι → ℝ :=
  direction (s-∑ j, s*u j) (fun j => s*u j)

theorem derivee_carte {s : ℝ → ℝ} {u : ι → ℝ → ℝ} {x ds : ℝ} {du : ι → ℝ}
    (hs : HasDerivAt s ds x) (hu : ∀ j, HasDerivAt (u j) (du j) x) (i : E ι) :
    HasDerivAt (fun y => carte (s y) (fun j => u j y) i)
      ((((jac2 : Matrix (E ι) (E ι) ℝ) * jac1 (s x) (fun j => u j x)) *ᵥ direction ds du) i) x := by
  rw [←Matrix.mulVec_mulVec,action1,action2]
  have h (j : ι) : HasDerivAt (fun y => s y*u j y) (ds*u j x+s x*du j) x := hs.mul (hu j)
  cases i with
  | inl i => exact hs.sub (HasDerivAt.fun_sum fun j _ => h j)
  | inr j => exact h j

#print axioms derivee_carte
#print axioms determinant
end
end SimplexeJacobien
