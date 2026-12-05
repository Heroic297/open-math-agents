import OMAStatements.S_mo_219262
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_219262.main := by
  intro N d ζ hN hd
  have h1 : ∑ k ∈ Finset.range N, ζ ^ (d * k) = ∑ k ∈ Finset.range N, (ζ ^ d) ^ k := by
    apply Finset.sum_congr rfl
    intro k _
    rw [← pow_mul]
  rw [h1]
  have hw : (ζ ^ d) ^ N = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hN, one_pow]
  rw [geom_sum_eq hd, hw, sub_self, zero_div]
