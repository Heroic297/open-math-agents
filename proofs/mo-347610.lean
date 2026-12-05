import OMAStatements.S_mo_347610
import Mathlib

lemma three_pow_expand (n : ℕ) :
    (3:ℕ)^n = ∑ k ∈ Finset.range (n+1), Nat.choose n k * 2^(n-k) := by
  rw [show (3:ℕ) = 1 + 2 by norm_num, add_pow]
  apply Finset.sum_congr rfl
  intro k _
  simp only [one_pow, one_mul, Nat.cast_id]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_347610.main := by
  intro n
  have hmn : n / 3 ≤ n := Nat.div_le_self n 3
  have h3 := three_pow_expand n
  have hA : 2^(n - n/3) * (∑ k ∈ Finset.range (n/3+1), Nat.choose n k)
      ≤ ∑ k ∈ Finset.range (n/3+1), Nat.choose n k * 2^(n-k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hkm : k ≤ n/3 := by
      simp only [Finset.mem_range] at hk
      omega
    have hp : 2^(n - n/3) ≤ 2^(n-k) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2^(n - n/3) * Nat.choose n k = Nat.choose n k * 2^(n - n/3) := mul_comm _ _
      _ ≤ Nat.choose n k * 2^(n-k) := Nat.mul_le_mul (le_refl _) hp
  calc 2^(n - n/3) * (∑ k ∈ Finset.range (n/3+1), Nat.choose n k)
      ≤ ∑ k ∈ Finset.range (n/3+1), Nat.choose n k * 2^(n-k) := hA
    _ ≤ ∑ k ∈ Finset.range (n+1), Nat.choose n k * 2^(n-k) := by
      apply Finset.sum_le_sum_of_subset
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    _ = 3^n := h3.symm
