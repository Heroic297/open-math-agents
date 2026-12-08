import OMAStatements.S_mo_340060
import Mathlib

open ArithmeticFunction

lemma oma_mu_le (k : ℕ) : |((moebius k : ℤ) : ℝ)| ≤ 1 := by
  have h : |moebius k| ≤ 1 := abs_moebius_le_one
  exact_mod_cast h

lemma oma_exp (y : ℝ) : HasSum (fun n : ℕ => y ^ n / (n.factorial : ℝ)) (Real.exp y) := by
  rw [Real.exp_eq_exp_ℝ]
  first
    | exact NormedSpace.expSeries_div_hasSum_exp y
    | exact NormedSpace.expSeries_div_hasSum_exp ℝ y

lemma oma_zeta (n : ℕ) :
    (riemannZeta (2 * ((n : ℂ) + 1))).re
      = (∑' k : ℕ, ((moebius k : ℤ) : ℝ) / (k : ℝ) ^ (2 * n + 2))⁻¹ := by
  have hs : (2 * ((n : ℂ) + 1)) = ((2 * n + 2 : ℕ) : ℂ) := by
    push_cast; ring
  rw [hs]
  have h1 : 1 < (((2 * n + 2 : ℕ) : ℂ)).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < 2 * n + 2)
  have hmul := LSeries_zeta_mul_Lseries_moebius h1
  rw [LSeries_zeta_eq_riemannZeta h1] at hmul
  have hL : LSeries (fun k => ((moebius k : ℤ) : ℂ)) ((2 * n + 2 : ℕ) : ℂ)
      = ((∑' k : ℕ, ((moebius k : ℤ) : ℝ) / (k : ℝ) ^ (2 * n + 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold LSeries
    refine tsum_congr (fun k => ?_)
    rcases eq_or_ne k 0 with hk | hk
    · subst hk
      simp
    · rw [LSeries.term_of_ne_zero hk, Complex.cpow_natCast]
      push_cast
      ring
  rw [hL] at hmul
  have h2 := eq_inv_of_mul_eq_one_left hmul
  rw [h2, ← Complex.ofReal_inv, Complex.ofReal_re]

theorem OMA.solution : type_of% @OMA.S_mo_340060.main := by
  intro x
  have hsq : Summable (fun k : ℕ => 1 / (k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hy : ∀ k : ℕ, |(-x / (k : ℝ) ^ 2)| ≤ |x| := by
    intro k
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp
    · have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ h1
      rw [abs_div, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2)]
      exact div_le_self (abs_nonneg x) h2
  have ha : ∀ k : ℕ, |((moebius k : ℤ) : ℝ) / (k : ℝ) ^ 2| ≤ 1 / (k : ℝ) ^ 2 := by
    intro k
    rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2)]
    exact div_le_div_of_nonneg_right (oma_mu_le k) (by positivity)
  have hS : Summable (fun k : ℕ => ((moebius k : ℤ) : ℝ) / (k : ℝ) ^ 2
      * Real.exp (-x / (k : ℝ) ^ 2)) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => 1 / (k : ℝ) ^ 2 * Real.exp |x|)
      (hsq.mul_right _) (fun k => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    exact mul_le_mul (ha k) (Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hy k)))
      (Real.exp_pos _).le (by positivity)
  refine ⟨hS, ?_⟩
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ × ℕ → ℝ, F = fun p =>
      (-x) * (((moebius p.2 : ℤ) : ℝ) / (p.2 : ℝ) ^ 2)
        * ((-x / (p.2 : ℝ) ^ 2) ^ p.1 / (p.1.factorial : ℝ)) := ⟨_, rfl⟩
  have hF : Summable F := by
    have hg : Summable (fun p : ℕ × ℕ =>
        (|x| * (|x| ^ p.1 / (p.1.factorial : ℝ))) * (1 / (p.2 : ℝ) ^ 2)) :=
      Summable.mul_of_nonneg (f := fun n : ℕ => |x| * (|x| ^ n / (n.factorial : ℝ)))
        (g := fun k : ℕ => 1 / (k : ℝ) ^ 2)
        ((Real.summable_pow_div_factorial |x|).mul_left |x|) hsq
        (fun n => by positivity) (fun k => by positivity)
    refine Summable.of_norm_bounded hg (fun p => ?_)
    obtain ⟨n, k⟩ := p
    simp only [hFdef]
    have h3 : |(-x / (k : ℝ) ^ 2) ^ n / (n.factorial : ℝ)| ≤ |x| ^ n / (n.factorial : ℝ) := by
      rw [abs_div, abs_pow, Nat.abs_cast]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hy k) n)
        (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg]
    calc |x| * |((moebius k : ℤ) : ℝ) / (k : ℝ) ^ 2|
          * |(-x / (k : ℝ) ^ 2) ^ n / (n.factorial : ℝ)|
        ≤ |x| * (1 / (k : ℝ) ^ 2) * (|x| ^ n / (n.factorial : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (ha k) (abs_nonneg _)) h3
            (abs_nonneg _) (by positivity)
      _ = (|x| * (|x| ^ n / (n.factorial : ℝ))) * (1 / (k : ℝ) ^ 2) := by ring
  have hcol : ∀ k : ℕ, HasSum (fun n : ℕ => F (n, k))
      ((-x) * (((moebius k : ℤ) : ℝ) / (k : ℝ) ^ 2 * Real.exp (-x / (k : ℝ) ^ 2))) := by
    intro k
    have h := (oma_exp (-x / (k : ℝ) ^ 2)).mul_left
      ((-x) * (((moebius k : ℤ) : ℝ) / (k : ℝ) ^ 2))
    rw [← mul_assoc]
    simpa only [hFdef] using h
  have hswap : HasSum (fun p : ℕ × ℕ => F (p.2, p.1)) (∑' p, F p) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hF.hasSum
  have h4 := hswap.prod_fiberwise hcol
  have h5 := h4.unique (hS.hasSum.mul_left (-x))
  have hrow : ∀ n : ℕ, HasSum (fun k : ℕ => F (n, k))
      ((-1 : ℝ) ^ (n + 1) * x ^ (n + 1) /
        ((riemannZeta (2 * ((n : ℂ) + 1))).re * Real.Gamma ((n : ℝ) + 1))) := by
    intro n
    have hsum : Summable (fun k : ℕ => ((moebius k : ℤ) : ℝ) / (k : ℝ) ^ (2 * n + 2)) := by
      refine Summable.of_norm_bounded (g := fun k : ℕ => 1 / (k : ℝ) ^ (2 * n + 2))
        (Real.summable_one_div_nat_pow.mpr (by omega)) (fun k => ?_)
      rw [Real.norm_eq_abs, abs_div,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (2 * n + 2))]
      exact div_le_div_of_nonneg_right (oma_mu_le k) (by positivity)
    have h := hsum.hasSum.mul_left ((-x) ^ (n + 1) / (n.factorial : ℝ))
    have hval : (-1 : ℝ) ^ (n + 1) * x ^ (n + 1) /
        ((riemannZeta (2 * ((n : ℂ) + 1))).re * Real.Gamma ((n : ℝ) + 1))
        = (-x) ^ (n + 1) / (n.factorial : ℝ)
          * ∑' k : ℕ, ((moebius k : ℤ) : ℝ) / (k : ℝ) ^ (2 * n + 2) := by
      rw [oma_zeta n, Real.Gamma_nat_eq_factorial, ← mul_pow, neg_one_mul,
        div_eq_mul_inv, mul_inv, inv_inv]
      ring
    rw [hval]
    have hfun : (fun k : ℕ => F (n, k)) = fun k : ℕ =>
        (-x) ^ (n + 1) / (n.factorial : ℝ)
          * (((moebius k : ℤ) : ℝ) / (k : ℝ) ^ (2 * n + 2)) := by
      funext k
      simp only [hFdef]
      rw [div_pow, ← pow_mul, pow_add (k : ℝ) (2 * n) 2, pow_succ (-x) n]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [hfun]
    exact h
  have h6 := hF.hasSum.prod_fiberwise hrow
  rw [h5] at h6
  exact h6
