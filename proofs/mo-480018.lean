import OMAStatements.S_mo_480018
import Mathlib

open MeasureTheory Set

lemma oma_f_le_one (t : ℝ) (ht : 0 < t) (h1 : t ≤ 1) : |Real.sin t ^ 3 / t ^ 2| ≤ 1 := by
  have hs : |Real.sin t| ≤ t := by
    have := Real.abs_sin_le_abs (x := t)
    rwa [abs_of_pos ht] at this
  rw [abs_div, abs_pow, abs_of_pos (pow_pos ht 2), div_le_one (pow_pos ht 2)]
  have h3 : |Real.sin t| ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hs 3
  have h4 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one ht.le h1 (by norm_num)
  exact h3.trans h4

lemma oma_f_int : IntegrableOn (fun t : ℝ => Real.sin t ^ 3 / t ^ 2) (Ioi 0) := by
  have hg : IntegrableOn (fun t : ℝ => 2 * (1 + t ^ 2)⁻¹) (Ioi 0) :=
    (integrable_inv_one_add_sq.const_mul 2).integrableOn
  refine Integrable.mono' hg ?_ ?_
  · exact (Measurable.aestronglyMeasurable (by fun_prop))
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall ?_)
    intro t ht
    have ht0 : 0 < t := ht
    rw [Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    rcases le_total t 1 with h | h
    · have h1 := oma_f_le_one t ht0 h
      have h2 : t ^ 2 ≤ 1 := pow_le_one₀ ht0.le h
      nlinarith [abs_nonneg (Real.sin t ^ 3 / t ^ 2)]
    · have h1 : |Real.sin t ^ 3 / t ^ 2| ≤ 1 / t ^ 2 := by
        rw [abs_div, abs_pow, abs_of_pos (pow_pos ht0 2)]
        gcongr
        exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one t)
      have h2 : 1 / t ^ 2 * (1 + t ^ 2) ≤ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have : 1 ≤ t ^ 2 := one_le_pow₀ h
        linarith
      exact le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) h2

lemma oma_g_int (e : ℝ) (he : 0 < e) :
    IntegrableOn (fun t : ℝ => Real.sin t / t ^ 2) (Ioi e) := by
  have hg : IntegrableOn (fun t : ℝ => (1 + 1 / e ^ 2) * (1 + t ^ 2)⁻¹) (Ioi e) :=
    (integrable_inv_one_add_sq.const_mul _).integrableOn
  refine Integrable.mono' hg ?_ ?_
  · exact (Measurable.aestronglyMeasurable (by fun_prop))
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall ?_)
    intro t ht
    have hte : e < t := ht
    have ht0 : 0 < t := he.trans hte
    rw [Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have h1 : |Real.sin t / t ^ 2| ≤ 1 / t ^ 2 := by
      rw [abs_div, abs_of_pos (pow_pos ht0 2)]
      gcongr
      exact Real.abs_sin_le_one t
    have h2 : 1 / t ^ 2 * (1 + t ^ 2) ≤ 1 + 1 / e ^ 2 := by
      have h3 : 1 / t ^ 2 ≤ 1 / e ^ 2 := by gcongr
      have h4 : 1 / t ^ 2 * (1 + t ^ 2) = 1 / t ^ 2 + 1 := by
        field_simp
      rw [h4]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) h2

lemma oma_key (e : ℝ) (he : 0 < e) :
    ∫ t in Ioi e, Real.sin t ^ 3 / t ^ 2
      = 3 / 4 * ∫ t in e..(3 * e), Real.sin t / t ^ 2 := by
  have h3e : 0 < 3 * e := by positivity
  have hg := oma_g_int e he
  have hg3 := oma_g_int (3 * e) h3e
  have hc : IntegrableOn (fun t : ℝ => Real.sin (3 * t) / (3 * t) ^ 2) (Ioi e) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => Real.sin t / t ^ 2) e
      (by norm_num : (0:ℝ) < 3)).2 hg3
  have hsub : ∫ t in Ioi e, Real.sin (3 * t) / (3 * t) ^ 2
      = (3:ℝ)⁻¹ * ∫ t in Ioi (3 * e), Real.sin t / t ^ 2 := by
    have := integral_comp_mul_left_Ioi (fun t : ℝ => Real.sin t / t ^ 2) e
      (by norm_num : (0:ℝ) < 3)
    simpa only [smul_eq_mul] using this
  have heq : ∫ t in Ioi e, Real.sin t ^ 3 / t ^ 2
      = ∫ t in Ioi e, (3 / 4 * (Real.sin t / t ^ 2)
          - 9 / 4 * (Real.sin (3 * t) / (3 * t) ^ 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht
    have ht0 : t ≠ 0 := (he.trans ht).ne'
    simp only [Real.sin_three_mul]
    field_simp
    ring
  have hadd := intervalIntegral.integral_interval_add_Ioi hg hg3
  rw [heq, integral_sub (hg.const_mul _) (hc.const_mul _), integral_const_mul,
    integral_const_mul, hsub, ← hadd]
  ring

lemma oma_approx (e : ℝ) (he : 0 < e) (h1 : 3 * e ≤ 1) :
    |(∫ t in e..(3 * e), Real.sin t / t ^ 2) - Real.log 3| ≤ 2 * e := by
  have hle : e ≤ 3 * e := by linarith
  have h3e : 0 < 3 * e := by positivity
  have hmem : ∀ t ∈ uIcc e (3 * e), 0 < t := by
    intro t ht
    rw [uIcc_of_le hle] at ht
    exact lt_of_lt_of_le he ht.1
  have hi1 : IntervalIntegrable (fun t : ℝ => Real.sin t / t ^ 2) volume e (3 * e) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine Real.continuous_sin.continuousOn.div (continuous_pow 2).continuousOn ?_
    intro t ht
    exact pow_ne_zero _ (hmem t ht).ne'
  have hi2 : IntervalIntegrable (fun t : ℝ => 1 / t) volume e (3 * e) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div continuousOn_id ?_
    intro t ht
    exact (hmem t ht).ne'
  have hlog : ∫ t in e..(3 * e), 1 / t = Real.log 3 := by
    rw [integral_one_div_of_pos he h3e]
    congr 1
    field_simp
  rw [← hlog, ← intervalIntegral.integral_sub hi1 hi2, ← Real.norm_eq_abs]
  have hb : ∀ t ∈ uIoc e (3 * e), ‖Real.sin t / t ^ 2 - 1 / t‖ ≤ 1 := by
    intro t ht
    rw [uIoc_of_le hle] at ht
    have ht0 : 0 < t := he.trans ht.1
    have ht1 : t ≤ 1 := ht.2.trans h1
    have hab : |t| ≤ 1 := by rwa [abs_of_pos ht0]
    have hs := Real.sin_bound hab
    try rw [abs_of_pos ht0] at hs
    have h2 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
    have h4 : t ^ 4 ≤ t ^ 2 := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
    have h7 : t ^ 5 ≤ t ^ 2 := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
    have h5 : 0 ≤ t ^ 3 := by positivity
    have h6 : 0 ≤ t ^ 4 := by positivity
    have h8 : 0 ≤ t ^ 5 := by positivity
    have h9 : 0 ≤ t ^ 2 := by positivity
    have hst : |Real.sin t - t| ≤ t ^ 2 := by
      obtain ⟨a, b⟩ := abs_le.1 hs
      rw [abs_le]
      constructor <;> linarith
    have heq : Real.sin t / t ^ 2 - 1 / t = (Real.sin t - t) / t ^ 2 := by
      field_simp
    rw [heq, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos ht0 2),
      div_le_one (pow_pos ht0 2)]
    exact hst
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have habs : |3 * e - e| = 2 * e := by
    rw [abs_of_nonneg (by linarith)]
    ring
  rw [habs, one_mul] at this
  exact this

theorem OMA.solution : type_of% @OMA.S_mo_480018.main := by
  refine ⟨oma_f_int, ?_⟩
  have hmain : ∀ e : ℝ, 0 < e → 3 * e ≤ 1 →
      |(∫ t in Ioi (0:ℝ), Real.sin t ^ 3 / t ^ 2) - 3 / 4 * Real.log 3| ≤ 3 * e := by
    intro e he h1
    have hf := oma_f_int
    have hfe : IntegrableOn (fun t : ℝ => Real.sin t ^ 3 / t ^ 2) (Ioi e) :=
      hf.mono_set (Ioi_subset_Ioi he.le)
    have hsplit := intervalIntegral.integral_interval_add_Ioi hf hfe
    have hsmall : ‖∫ t in (0:ℝ)..e, Real.sin t ^ 3 / t ^ 2‖ ≤ 1 * |e - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
      intro t ht
      rw [uIoc_of_le he.le] at ht
      rw [Real.norm_eq_abs]
      exact oma_f_le_one t ht.1 (by linarith [ht.2])
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos he, one_mul] at hsmall
    have happ := oma_approx e he h1
    rw [← hsplit, oma_key e he]
    obtain ⟨a, b⟩ := abs_le.1 hsmall
    obtain ⟨c, d⟩ := abs_le.1 happ
    rw [abs_le]
    constructor <;> linarith
  have hzero : |(∫ t in Ioi (0:ℝ), Real.sin t ^ 3 / t ^ 2) - 3 / 4 * Real.log 3| ≤ 0 := by
    refine le_of_forall_pos_le_add ?_
    intro d hd
    have he : 0 < min (d / 3) (1 / 3) := lt_min (by positivity) (by norm_num)
    have h1 := min_le_left (d / 3) (1 / 3 : ℝ)
    have h2 := min_le_right (d / 3) (1 / 3 : ℝ)
    have := hmain _ he (by linarith)
    linarith
  have := abs_nonpos_iff.1 hzero
  linarith
