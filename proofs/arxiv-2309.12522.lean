import OMAStatements.S_arxiv_2309_12522
import Mathlib

theorem oma_aux_binom (b : ℝ) (hb : 0 < b) (m : ℕ) (hm : 1 ≤ m) :
    b ^ (m + 1) + ((m : ℝ) + 1) * b ^ m < (b + 1) ^ (m + 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    norm_num
    nlinarith
  | succ m hm ih =>
    have h1 := mul_lt_mul_of_pos_right ih (show (0:ℝ) < b + 1 by linarith)
    have h2 : 0 < ((m : ℝ) + 1) * b ^ m := by positivity
    rw [pow_succ (b + 1) (m + 1)]
    refine lt_trans ?_ h1
    have e : (b ^ (m + 1) + ((m : ℝ) + 1) * b ^ m) * (b + 1)
        = b ^ (m + 1 + 1) + (((m + 1 : ℕ) : ℝ) + 1) * b ^ (m + 1)
          + ((m : ℝ) + 1) * b ^ m := by
      push_cast
      ring
    rw [e]
    linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_12522.main := by
  intro n r h1 h2 h3
  have hn2 : (2 : ℝ) < n := by linarith
  have hn : 2 < n := by exact_mod_cast hn2
  have hr : (0 : ℝ) < r := by linarith
  have hr0 : (r : ℝ) ≠ 0 := ne_of_gt hr
  have hd : (r : ℝ) ^ (n - 1) * (1 / (r : ℝ)) ^ (n - 2) = r := by
    have e1 : n - 1 = (n - 2) + 1 := by omega
    rw [e1, pow_succ, mul_right_comm, ← mul_pow, mul_one_div_cancel hr0, one_pow, one_mul]
  unfold OMA.S_arxiv_2309_12522.k
  rw [hd]
  set a : ℝ := (n : ℝ) / r with ha
  have har : a * r = n := by
    rw [ha]
    field_simp
  have ha1 : 1 < a := by
    rw [ha, lt_div_iff₀ hr]
    linarith
  have ha2 : a < 2 := by
    rw [ha, div_lt_iff₀ hr]
    linarith
  have ha0 : 0 < a := by linarith
  have hb : 0 < a - 1 := by linarith
  have hD : 0 < a ^ n - (a - 1) ^ n := by
    have : (a - 1) ^ n < a ^ n :=
      pow_lt_pow_left₀ (by linarith) (le_of_lt hb) (by omega)
    linarith
  have hkey : (a - 1) ^ n * ((n : ℝ) + a) < a ^ (n + 1) := by
    have h := oma_aux_binom (a - 1) hb n (by omega)
    have e : a - 1 + 1 = a := by ring
    rw [e] at h
    have e2 : (a - 1) ^ (n + 1) + ((n : ℝ) + 1) * (a - 1) ^ n
        = (a - 1) ^ n * ((n : ℝ) + a) := by
      rw [pow_succ]
      ring
    rw [e2] at h
    exact h
  have hmain : 2 * (r : ℝ) * (a ^ (n + 1) - (a - 1) ^ (n + 1))
      + (a ^ (n + 1) - (a + n) * (a - 1) ^ n)
      < 2 * ((n : ℝ) + 1) * (a ^ n - (a - 1) ^ n) := by
    have hid : a * (2 * (r : ℝ) * (a ^ (n + 1) - (a - 1) ^ (n + 1))
        + (a ^ (n + 1) - (a + n) * (a - 1) ^ n)
        - 2 * ((n : ℝ) + 1) * (a ^ n - (a - 1) ^ n))
        = (2 - a) * ((a - 1) ^ n * ((n : ℝ) + a) - a ^ (n + 1)) := by
      rw [pow_succ a n, pow_succ (a - 1) n]
      linear_combination (2 * (a ^ n * a - (a - 1) ^ n * (a - 1))) * har
    have hneg : (2 - a) * ((a - 1) ^ n * ((n : ℝ) + a) - a ^ (n + 1)) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    rw [← hid] at hneg
    by_contra hc
    have := mul_nonneg (le_of_lt ha0) (sub_nonneg.mpr (not_lt.mp hc))
    linarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcomb : (a ^ (n + 1) - (a - 1) ^ (n + 1)) / (((n : ℝ) + 1) * (a ^ n - (a - 1) ^ n)) * (r : ℝ)
      + (a ^ (n + 1) - (a + n) * (a - 1) ^ n) / (2 * ((n : ℝ) + 1) * (a ^ n - (a - 1) ^ n))
      = (2 * (r : ℝ) * (a ^ (n + 1) - (a - 1) ^ (n + 1))
          + (a ^ (n + 1) - (a + n) * (a - 1) ^ n))
        / (2 * ((n : ℝ) + 1) * (a ^ n - (a - 1) ^ n)) := by
    have hD0 := ne_of_gt hD
    have hn10 := ne_of_gt hn1
    field_simp
  rw [hcomb, div_lt_one (mul_pos (mul_pos two_pos hn1) hD)]
  exact hmain
