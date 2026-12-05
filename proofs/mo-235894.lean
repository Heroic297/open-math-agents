import OMAStatements.S_mo_235894
import Mathlib

open Polynomial Polynomial.Chebyshev

theorem OMA.solution : type_of% @OMA.S_mo_235894.main := by
  intro n a θ
  rw [Polynomial.eval_finset_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.Chebyshev.T_real_cos]
  norm_cast
