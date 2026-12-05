import OMAStatements.S_mo_164933
import Mathlib

open scoped Matrix Kronecker
open OMA.S_mo_164933

theorem OMA.solution : type_of% @OMA.S_mo_164933.main := by
  intro n p X S y hX hS
  have h11 : ∀ m : ℕ, (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
    intro m
    ext i j
    obtain ⟨a, b⟩ := i
    obtain ⟨c, d⟩ := j
    by_cases h1 : a = c <;> by_cases h2 : b = d <;>
      simp [Matrix.kronecker_apply, Matrix.one_apply, h1, h2, Prod.ext_iff]
  have hD : stackedDesign X = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ X := rfl
  have hT : (stackedDesign X)ᵀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Xᵀ := by
    ext i j
    obtain ⟨a, b⟩ := i
    obtain ⟨c, d⟩ := j
    simp [stackedDesign, Matrix.kronecker_apply, Matrix.one_apply, eq_comm]
  have hW : (stackedCov (n := n) S)⁻¹ = S⁻¹ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    unfold stackedCov
    apply Matrix.inv_eq_left_inv
    simp only [← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul S hS, Matrix.one_mul, h11 n]
  have hA : (stackedDesign X)ᵀ * (stackedCov (n := n) S)⁻¹ * stackedDesign X
      = S⁻¹ ⊗ₖ (Xᵀ * X) := by
    rw [hT, hW, hD]
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hB : (S⁻¹ ⊗ₖ (Xᵀ * X))⁻¹ = S ⊗ₖ (Xᵀ * X)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    simp only [← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul S hS,
      Matrix.mul_nonsing_inv (Xᵀ * X) hX, h11 p]
  have hC : (stackedDesign X)ᵀ * (stackedCov (n := n) S)⁻¹ = S⁻¹ ⊗ₖ Xᵀ := by
    rw [hT, hW]
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hcov : glsCov X S = S ⊗ₖ (Xᵀ * X)⁻¹ := by
    simp only [glsCov]
    rw [hA, hB]
  have hEst : ((stackedDesign X)ᵀ * (stackedCov (n := n) S)⁻¹ * stackedDesign X)⁻¹
      * (stackedDesign X)ᵀ * (stackedCov (n := n) S)⁻¹
      = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ ((Xᵀ * X)⁻¹ * Xᵀ) := by
    rw [hA, hB, Matrix.mul_assoc, hC]
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv S hS]
  have hgls : glsEstimate X S y
      = ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ ((Xᵀ * X)⁻¹ * Xᵀ)).mulVec y := by
    simp only [glsEstimate]
    rw [hEst]
  have hmv : ∀ (k : Fin 2) (j : Fin p),
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ ((Xᵀ * X)⁻¹ * Xᵀ)).mulVec y (k, j)
        = ((Xᵀ * X)⁻¹ * Xᵀ).mulVec (fun i => y (k, i)) j := by
    intro k j
    fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kronecker_apply, Matrix.one_apply, ite_mul]
  refine ⟨?_, ?_⟩
  · intro k j
    rw [hgls]
    exact hmv k j
  · intro k j₁ j₂
    rw [hcov]
    simp [Matrix.kronecker_apply]
