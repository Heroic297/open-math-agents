import OMAStatements.S_mo_224713
import Mathlib

lemma oma_exp_nat_eq (a : ℝ) (n : ℕ) :
    Real.exp (-a * (n:ℝ)) = Real.exp (-a) ^ n := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

lemma oma_term_norm_le (a : ℝ) (s : ℂ) (hs : 0 < s.re) (n : ℕ) :
    ‖(Real.exp (-a * (n:ℝ)) : ℂ) * ((n:ℂ) + 1) ^ (-s)‖ ≤ Real.exp (-a * (n:ℝ)) := by
  have hpos : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have h : ((n:ℂ) + 1) = (((n:ℝ) + 1 : ℝ) : ℂ) := by norm_cast
  have hc : ‖((n:ℂ) + 1) ^ (-s)‖ ≤ 1 := by
    rw [h, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · have : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
      linarith
    · linarith
  have h0 : 0 ≤ Real.exp (-a * (n:ℝ)) := (Real.exp_pos _).le
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-a * (n:ℝ)) * ‖((n:ℂ) + 1) ^ (-s)‖
        ≤ Real.exp (-a * (n:ℝ)) * 1 := mul_le_mul_of_nonneg_left hc h0
    _ = Real.exp (-a * (n:ℝ)) := mul_one _

theorem OMA.solution : type_of% @OMA.S_mo_224713.main := by
  intro a ha s hs
  have hq0 : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
  have hq1 : Real.exp (-a) < 1 := by
    have h := Real.exp_lt_exp.mpr (show -a < 0 by linarith)
    rwa [Real.exp_zero] at h
  have hgeom : Summable (fun n : ℕ => Real.exp (-a) ^ n) :=
    summable_geometric_of_lt_one hq0 hq1
  have hg : Summable (fun n : ℕ => Real.exp (-a * (n:ℝ))) := by
    simp only [oma_exp_nat_eq]
    exact hgeom
  have hsn : Summable (fun n : ℕ => ‖(Real.exp (-a * (n:ℝ)) : ℂ) * ((n:ℂ) + 1) ^ (-s)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => oma_term_norm_le a s hs n) hg
  have hsum : Summable (fun n : ℕ => (Real.exp (-a * (n:ℝ)) : ℂ) * ((n:ℂ) + 1) ^ (-s)) :=
    Summable.of_norm hsn
  have hsplit : (∑' n : ℕ, (Real.exp (-a * (n:ℝ)) : ℂ) * ((n:ℂ) + 1) ^ (-s)) - 1
      = ∑' n : ℕ, (Real.exp (-a * ((n+1 : ℕ):ℝ)) : ℂ) * (((n+1 : ℕ):ℂ) + 1) ^ (-s) := by
    rw [hsum.tsum_eq_zero_add]
    simp
  have hsn_tail : Summable (fun n : ℕ =>
      ‖(Real.exp (-a * ((n+1 : ℕ):ℝ)) : ℂ) * (((n+1 : ℕ):ℂ) + 1) ^ (-s)‖) :=
    (summable_nat_add_iff 1).mpr hsn
  have hgeom_tail : Summable (fun n : ℕ => Real.exp (-a) ^ (n+1)) :=
    (summable_nat_add_iff 1).mpr hgeom
  have hgs : ∑' n : ℕ, Real.exp (-a) ^ (n+1) = Real.exp (-a) / (1 - Real.exp (-a)) := by
    simp only [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hq0 hq1]
    ring
  have hT : ‖∑' n : ℕ, (Real.exp (-a * ((n+1 : ℕ):ℝ)) : ℂ) * (((n+1 : ℕ):ℂ) + 1) ^ (-s)‖
      ≤ Real.exp (-a) / (1 - Real.exp (-a)) := by
    rw [← hgs]
    calc _ ≤ ∑' n : ℕ, ‖(Real.exp (-a * ((n+1 : ℕ):ℝ)) : ℂ) * (((n+1 : ℕ):ℂ) + 1) ^ (-s)‖ :=
          norm_tsum_le_tsum_norm hsn_tail
      _ ≤ ∑' n : ℕ, Real.exp (-a) ^ (n+1) :=
          Summable.tsum_le_tsum
            (fun n => (oma_term_norm_le a s hs (n+1)).trans (le_of_eq (oma_exp_nat_eq a (n+1))))
            hsn_tail hgeom_tail
  have hbound : ‖(∑' n : ℕ, (Real.exp (-a * (n:ℝ)) : ℂ) * ((n:ℂ) + 1) ^ (-s)) - 1‖
      ≤ Real.exp (-a) / (1 - Real.exp (-a)) := by
    rw [hsplit]
    exact hT
  refine ⟨hsum, hbound, ?_⟩
  intro hlog
  have h2 : (2:ℝ) < Real.exp a := by
    have h' := Real.exp_lt_exp.mpr hlog
    rwa [Real.exp_log (by norm_num : (0:ℝ) < 2)] at h'
  have hinv : Real.exp (-a) * Real.exp a = 1 := by
    rw [← Real.exp_add]
    simp
  have hq2 : Real.exp (-a) < 1/2 := by
    nlinarith [mul_pos (sub_pos.mpr h2) (Real.exp_pos (-a)), hinv]
  have hdivlt : Real.exp (-a) / (1 - Real.exp (-a)) < 1 := by
    rw [div_lt_one (by linarith : (0:ℝ) < 1 - Real.exp (-a))]
    linarith
  have hlt := lt_of_le_of_lt hbound hdivlt
  intro h0
  rw [h0, zero_sub, norm_neg, norm_one] at hlt
  exact lt_irrefl _ hlt
