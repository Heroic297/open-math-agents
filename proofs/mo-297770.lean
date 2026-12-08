import OMAStatements.S_mo_297770
import Mathlib

open MeasureTheory Filter Topology Polynomial

noncomputable def omaNu : Measure ℝ :=
  (ENNReal.ofReal Real.pi)⁻¹ • volume.restrict (Set.Ioc 0 Real.pi)

noncomputable def omaMu : Measure ℝ := Measure.map Real.cos omaNu

noncomputable def omaC (n : ℕ) : ℝ := if n = 0 then 1 else Real.sqrt 2

noncomputable def omaPhi (n : ℕ) : Polynomial ℝ :=
  Polynomial.C (omaC n) * Polynomial.Chebyshev.T ℝ (n : ℤ)

lemma omaC_ne (n : ℕ) : omaC n ≠ 0 := by
  unfold omaC
  split_ifs
  · exact one_ne_zero
  · positivity

lemma omaC_le (n : ℕ) : |omaC n| ≤ Real.sqrt 2 := by
  unfold omaC
  split_ifs
  · rw [abs_one]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]

lemma omaPhi_cos (n : ℕ) (θ : ℝ) :
    (omaPhi n).eval (Real.cos θ) = omaC n * Real.cos (n * θ) := by
  unfold omaPhi
  rw [eval_mul, eval_C, Polynomial.Chebyshev.T_real_cos]
  push_cast
  rfl

lemma omaInt (F : ℝ → ℝ) (hF : Continuous F) :
    ∫ x, F x ∂omaMu = Real.pi⁻¹ * ∫ θ in (0:ℝ)..Real.pi, F (Real.cos θ) := by
  unfold omaMu omaNu
  rw [integral_map Real.measurable_cos.aemeasurable hF.aestronglyMeasurable,
    integral_smul_measure, intervalIntegral.integral_of_le Real.pi_pos.le,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul]

lemma omaIntegrable (F : ℝ → ℝ) (hF : Continuous F) : Integrable F omaMu := by
  unfold omaMu
  rw [integrable_map_measure hF.aestronglyMeasurable Real.measurable_cos.aemeasurable]
  unfold omaNu
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.2 (by simp [Real.pi_pos]))
  exact (hF.comp Real.continuous_cos).integrableOn_Ioc

lemma omaCosInt (k : ℤ) :
    ∫ θ in (0:ℝ)..Real.pi, Real.cos (k * θ) = if k = 0 then Real.pi else 0 := by
  split_ifs with h
  · subst h
    simp
  · have hk : (k:ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hk, integral_cos]
    simp [Real.sin_int_mul_pi]

lemma omaOrth (i j : ℕ) :
    ∫ x, (omaPhi i).eval x * (omaPhi j).eval x ∂omaMu = if i = j then 1 else 0 := by
  have hc : Continuous (fun x : ℝ => (omaPhi i).eval x * (omaPhi j).eval x) :=
    (omaPhi i).continuous.mul (omaPhi j).continuous
  rw [omaInt (fun x : ℝ => (omaPhi i).eval x * (omaPhi j).eval x) hc]
  have h1 : ∀ θ : ℝ, (omaPhi i).eval (Real.cos θ) * (omaPhi j).eval (Real.cos θ)
      = (omaC i * omaC j / 2) * (Real.cos ((((i:ℤ) - j : ℤ) : ℝ) * θ)
        + Real.cos ((((i:ℤ) + j : ℤ) : ℝ) * θ)) := by
    intro θ
    rw [omaPhi_cos, omaPhi_cos]
    push_cast
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]
    ring
  simp only [h1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), omaCosInt, omaCosInt]
  have hpi := Real.pi_ne_zero
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = 0
    · subst hi
      have h2 : ((0:ℕ):ℤ) + ((0:ℕ):ℤ) = 0 := by simp
      have h3 : omaC 0 = 1 := by simp [omaC]
      rw [if_pos (sub_self _), if_pos h2, if_pos rfl, h3]
      field_simp <;> ring
    · have h2 : ¬ ((i:ℤ) + i = 0) := by omega
      have h3 : omaC i * omaC i = 2 := by
        simp only [omaC, if_neg hi]
        exact Real.mul_self_sqrt (by norm_num)
      rw [if_pos (sub_self _), if_neg h2, if_pos rfl, h3]
      field_simp <;> ring
  · have h2 : ¬ ((i:ℤ) - j = 0) := by omega
    have h3 : ¬ ((i:ℤ) + j = 0) := by omega
    rw [if_neg h2, if_neg h3, if_neg hij]
    simp

lemma omaAC : omaMu ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  unfold omaMu omaNu
  rw [Measure.map_apply Real.measurable_cos hs, Measure.smul_apply,
    Measure.restrict_apply (Real.measurable_cos hs)]
  have hsub : Real.cos ⁻¹' s ∩ Set.Ioc 0 Real.pi ⊆
      Real.arccos '' (s ∩ Set.Ioo (-1) 1) ∪ {Real.pi} := by
    rintro θ ⟨hθs, hθ0, hθπ⟩
    rcases eq_or_lt_of_le hθπ with h | h
    · exact Or.inr h
    · refine Or.inl ⟨Real.cos θ, ⟨hθs, ?_, ?_⟩, Real.arccos_cos hθ0.le hθπ⟩
      · have := Real.cos_lt_cos_of_nonneg_of_le_pi hθ0.le le_rfl h
        rwa [Real.cos_pi] at this
      · have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθπ hθ0
        rwa [Real.cos_zero] at this
  have himg : volume (Real.arccos '' (s ∩ Set.Ioo (-1) 1)) = 0 := by
    apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    · intro x hx
      refine (Real.differentiableAt_arccos.2 ⟨?_, ?_⟩).differentiableWithinAt
      · exact ne_of_gt hx.2.1
      · exact ne_of_lt hx.2.2
    · exact measure_mono_null Set.inter_subset_left h0
  have : volume (Real.cos ⁻¹' s ∩ Set.Ioc 0 Real.pi) = 0 :=
    measure_mono_null hsub (measure_union_null himg Real.volume_singleton)
  rw [this, smul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_297770.main := by
  have hprob : IsProbabilityMeasure omaMu := by
    constructor
    unfold omaMu omaNu
    rw [Measure.map_apply Real.measurable_cos MeasurableSet.univ, Set.preimage_univ,
      Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top
  refine ⟨omaMu, omaPhi, hprob, omaAC, ?_, ?_, omaOrth, expNegInvGlue,
    fun m => expNegInvGlue.contDiff, ?_⟩
  · unfold omaMu
    rw [Measure.map_apply Real.measurable_cos measurableSet_Icc.compl]
    have : Real.cos ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ = ∅ := by
      ext θ
      simp [Real.neg_one_le_cos, Real.cos_le_one]
    rw [this, measure_empty]
  · intro n
    unfold omaPhi
    rw [natDegree_C_mul (omaC_ne n), Polynomial.Chebyshev.natDegree_T]
    simp
  · intro C r hr hbound
    have hg : Continuous expNegInvGlue :=
      (expNegInvGlue.contDiff (n := 0)).continuous
    obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun i => ∫ y, expNegInvGlue y * (omaPhi i).eval y ∂omaMu :=
      ⟨_, rfl⟩
    obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ → ℝ, S = fun p x => ∑ i ∈ Finset.range p, a i * (omaPhi i).eval x :=
      ⟨_, rfl⟩
    have hScont : ∀ p, Continuous (S p) := by
      intro p
      rw [hS]
      exact continuous_finset_sum _ fun i _ => continuous_const.mul (omaPhi i).continuous
    obtain ⟨E, hE⟩ : ∃ E : ℕ → ℝ, E = fun p => ∫ x, (expNegInvGlue x - S p x) ^ 2 ∂omaMu :=
      ⟨_, rfl⟩
    have hEle : ∀ p, E p ≤ C * (1 / r) ^ p := by
      intro p
      have := hbound p
      simp only [hE, hS, ha]
      exact this
    have hEnn : ∀ p, 0 ≤ E p := by
      intro p
      rw [hE]
      exact integral_nonneg fun x => sq_nonneg _
    have hstep : ∀ p, E (p+1) = E p - (a p)^2 := by
      intro p
      have hφ := (omaPhi p).continuous
      have he : Continuous fun x => expNegInvGlue x - S p x := hg.sub (hScont p)
      have hcross : ∫ x, (expNegInvGlue x - S p x) * (omaPhi p).eval x ∂omaMu = a p := by
        have h1 : ∫ x, S p x * (omaPhi p).eval x ∂omaMu = 0 := by
          simp only [hS, Finset.sum_mul, mul_assoc]
          rw [integral_finset_sum]
          · refine Finset.sum_eq_zero fun i hi => ?_
            have hne : i ≠ p := (Finset.mem_range.1 hi).ne
            rw [integral_const_mul, omaOrth, if_neg hne, mul_zero]
          · intro i _
            exact omaIntegrable _ (continuous_const.mul ((omaPhi i).continuous.mul hφ))
        simp only [sub_mul]
        rw [integral_sub, h1, sub_zero, ha]
        · exact omaIntegrable _ (hg.mul hφ)
        · exact omaIntegrable _ ((hScont p).mul hφ)
      have hexp : ∀ x, (expNegInvGlue x - S (p+1) x)^2
          = (expNegInvGlue x - S p x)^2
            - (2 * a p) * ((expNegInvGlue x - S p x) * (omaPhi p).eval x)
            + (a p)^2 * ((omaPhi p).eval x * (omaPhi p).eval x) := by
        intro x
        have : S (p+1) x = S p x + a p * (omaPhi p).eval x := by
          simp only [hS, Finset.sum_range_succ]
        rw [this]
        ring
      have i1 : Integrable (fun x => (expNegInvGlue x - S p x)^2) omaMu :=
        omaIntegrable _ (he.pow 2)
      have i2 : Integrable (fun x => (2 * a p) * ((expNegInvGlue x - S p x) * (omaPhi p).eval x))
          omaMu := omaIntegrable _ (continuous_const.mul (he.mul hφ))
      have i3 : Integrable (fun x => (a p)^2 * ((omaPhi p).eval x * (omaPhi p).eval x))
          omaMu := omaIntegrable _ (continuous_const.mul (hφ.mul hφ))
      have i12 : Integrable (fun x => (expNegInvGlue x - S p x)^2
          - (2 * a p) * ((expNegInvGlue x - S p x) * (omaPhi p).eval x)) omaMu := i1.sub i2
      simp only [hE]
      simp only [hexp]
      rw [integral_add i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul,
        hcross, omaOrth, if_pos rfl]
      ring
    have hC : 0 ≤ C := by
      have h1 := hEle 0
      have h2 := hEnn 0
      rw [pow_zero, mul_one] at h1
      linarith
    have hr0 : 0 < r := by linarith
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.sqrt (1 / r) := ⟨_, rfl⟩
    have hρ0 : 0 < ρ := by
      rw [hρ]
      exact Real.sqrt_pos.2 (by positivity)
    have hρ1 : ρ < 1 := by
      rw [hρ, Real.sqrt_lt' one_pos, one_pow, div_lt_one hr0]
      exact hr
    have hρsq : ρ^2 = 1 / r := by
      rw [hρ]
      exact Real.sq_sqrt (by positivity)
    have habs : ∀ p, |a p| ≤ Real.sqrt C * ρ^p := by
      intro p
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have h1 : (Real.sqrt C * ρ^p)^2 = C * (1/r)^p := by
        rw [mul_pow, Real.sq_sqrt hC, ← pow_mul, mul_comm p 2, pow_mul, hρsq]
      rw [h1]
      have := hstep p
      have := hEnn (p+1)
      have := hEle p
      linarith
    obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, b = fun n => a n * omaC n := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.sqrt C * Real.sqrt 2 := ⟨_, rfl⟩
    have hM0 : 0 ≤ M := by
      rw [hM]
      positivity
    have hbabs : ∀ n, |b n| ≤ M * ρ^n := by
      intro n
      simp only [hb, abs_mul]
      calc |a n| * |omaC n| ≤ (Real.sqrt C * ρ^n) * Real.sqrt 2 :=
            mul_le_mul (habs n) (omaC_le n) (abs_nonneg _) (by positivity)
        _ = M * ρ^n := by
            rw [hM]
            ring
    have hsumM : Summable fun n => M * ρ^n :=
      (summable_geometric_of_lt_one hρ0.le hρ1).mul_left M
    have hterm : ∀ (n : ℕ) (θ : ℝ), ‖b n * Real.cos (n * θ)‖ ≤ M * ρ^n := by
      intro n θ
      rw [Real.norm_eq_abs, abs_mul]
      calc |b n| * |Real.cos (n * θ)| ≤ (M * ρ^n) * 1 :=
            mul_le_mul (hbabs n) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ = M * ρ^n := mul_one _
    obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ, H = fun θ => ∑' n : ℕ, b n * Real.cos (n * θ) := ⟨_, rfl⟩
    have hHcont : Continuous H := by
      rw [hH]
      exact continuous_tsum (fun n => by fun_prop) hsumM hterm
    have hSsum : ∀ p θ, S p (Real.cos θ) = ∑ n ∈ Finset.range p, b n * Real.cos (n * θ) := by
      intro p θ
      simp only [hS, hb]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [omaPhi_cos]
      ring
    have hlim : ∀ θ, Tendsto (fun p => S p (Real.cos θ)) atTop (𝓝 (H θ)) := by
      intro θ
      simp only [hSsum, hH]
      exact (Summable.of_norm_bounded hsumM (fun n => hterm n θ)).hasSum.tendsto_sum_nat
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∑' n, M * ρ^n := ⟨_, rfl⟩
    have hSbound : ∀ p θ, |S p (Real.cos θ)| ≤ K := by
      intro p θ
      rw [hSsum, hK]
      calc |∑ n ∈ Finset.range p, b n * Real.cos (n * θ)|
          ≤ ∑ n ∈ Finset.range p, |b n * Real.cos (n * θ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.range p, M * ρ^n := Finset.sum_le_sum fun n _ => hterm n θ
        _ ≤ ∑' n, M * ρ^n := hsumM.sum_le_tsum _ (fun n _ => by positivity)
    have hE0 : Tendsto E atTop (𝓝 0) := by
      have h1 : Tendsto (fun p => C * (1/r)^p) atTop (𝓝 (C * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (by rw [div_lt_one hr0]; exact hr)).const_mul C
      rw [mul_zero] at h1
      exact squeeze_zero hEnn hEle h1
    have hE1 : Tendsto E atTop (𝓝 (Real.pi⁻¹ *
        ∫ θ in (0:ℝ)..Real.pi, (expNegInvGlue (Real.cos θ) - H θ)^2)) := by
      have hEeq : E = fun p => Real.pi⁻¹ *
          ∫ θ in (0:ℝ)..Real.pi, (expNegInvGlue (Real.cos θ) - S p (Real.cos θ))^2 := by
        funext p
        rw [hE]
        exact omaInt (fun x => (expNegInvGlue x - S p x) ^ 2) ((hg.sub (hScont p)).pow 2)
      rw [hEeq]
      refine Tendsto.const_mul _ ?_
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun θ => (|expNegInvGlue (Real.cos θ)| + K)^2) ?_ ?_ ?_ ?_
      · refine Eventually.of_forall fun p => ?_
        exact (((hg.comp Real.continuous_cos).sub
          ((hScont p).comp Real.continuous_cos)).pow 2).aestronglyMeasurable
      · refine Eventually.of_forall fun p => Eventually.of_forall fun θ _ => ?_
        rw [Real.norm_eq_abs, abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        exact (abs_sub _ _).trans (add_le_add le_rfl (hSbound p θ))
      · exact Continuous.intervalIntegrable
          (((hg.comp Real.continuous_cos).abs.add continuous_const).pow 2) _ _
      · exact Eventually.of_forall fun θ _ => ((hlim θ).const_sub _).pow 2
    have hzero : ∫ θ in (0:ℝ)..Real.pi, (expNegInvGlue (Real.cos θ) - H θ)^2 = 0 := by
      have h1 := tendsto_nhds_unique hE1 hE0
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 (inv_ne_zero Real.pi_ne_zero)
      · exact h2
    have heq : ∀ θ ∈ Set.Icc 0 Real.pi, H θ = expNegInvGlue (Real.cos θ) := by
      intro θ hθ
      by_contra hne
      have hcont : Continuous fun θ => (expNegInvGlue (Real.cos θ) - H θ)^2 :=
        ((hg.comp Real.continuous_cos).sub hHcont).pow 2
      have := intervalIntegral.integral_pos Real.pi_pos hcont.continuousOn
        (fun x _ => sq_nonneg (expNegInvGlue (Real.cos x) - H x))
        ⟨θ, hθ, by
          have : expNegInvGlue (Real.cos θ) - H θ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
          positivity⟩
      rw [hzero] at this
      exact lt_irrefl _ this
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = -Real.log ρ / 2 := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by
      have := Real.log_neg hρ0 hρ1
      rw [hδ]
      linarith
    have hq1 : ρ * Real.exp δ < 1 := by
      have h1 : ρ * Real.exp δ = Real.exp (Real.log ρ + δ) := by
        rw [Real.exp_add, Real.exp_log hρ0]
      rw [h1, Real.exp_lt_one_iff, hδ]
      have := Real.log_neg hρ0 hρ1
      linarith
    obtain ⟨U, hU⟩ : ∃ U : Set ℂ, U = Complex.imLm ⁻¹' Set.Ioo (-δ) δ := ⟨_, rfl⟩
    have hUopen : IsOpen U := by
      rw [hU]
      exact isOpen_Ioo.preimage Complex.continuous_im
    have hUconn : IsPreconnected U := by
      rw [hU]
      exact ((convex_Ioo (-δ) δ).linear_preimage Complex.imLm).isPreconnected
    have hUreal : ∀ t : ℝ, (t:ℂ) ∈ U := by
      intro t
      rw [hU]
      show (t:ℂ).im ∈ Set.Ioo (-δ) δ
      rw [Complex.ofReal_im]
      exact ⟨by linarith, hδ0⟩
    obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun z => ∑' n : ℕ, (b n : ℂ) * Complex.cos (n * z) :=
      ⟨_, rfl⟩
    have hFdiff : DifferentiableOn ℂ F U := by
      rw [hF]
      refine Complex.differentiableOn_tsum_of_summable_norm
        (u := fun n => M * (ρ * Real.exp δ)^n)
        ((summable_geometric_of_lt_one (by positivity) hq1).mul_left M)
        (fun n => (by fun_prop : Differentiable ℂ fun z : ℂ =>
          (b n : ℂ) * Complex.cos (n * z)).differentiableOn) hUopen ?_
      intro n z hz
      rw [hU] at hz
      have hz' : |z.im| ≤ δ := (abs_lt.2 hz).le
      have hcos : ‖Complex.cos (n * z)‖ ≤ Real.exp δ ^ n := by
        rw [← Real.exp_nat_mul]
        have him : |((n:ℂ) * z).im| ≤ n * δ := by
          have : ((n:ℂ) * z).im = n * z.im := by simp [Complex.mul_im]
          rw [this, abs_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg _)
        have h1 : ‖Complex.exp ((n:ℂ) * z * Complex.I)‖ ≤ Real.exp (n * δ) := by
          rw [Complex.norm_exp, Real.exp_le_exp]
          have : ((n:ℂ) * z * Complex.I).re = -((n:ℂ) * z).im := by
            rw [Complex.mul_I_re]
          rw [this]
          exact (neg_le_abs _).trans him
        have h2 : ‖Complex.exp (-((n:ℂ) * z) * Complex.I)‖ ≤ Real.exp (n * δ) := by
          rw [Complex.norm_exp, Real.exp_le_exp]
          have : (-((n:ℂ) * z) * Complex.I).re = ((n:ℂ) * z).im := by
            rw [Complex.mul_I_re, Complex.neg_im, neg_neg]
          rw [this]
          exact (le_abs_self _).trans him
        rw [Complex.cos, norm_div, Complex.norm_two, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
        refine (norm_add_le _ _).trans ?_
        linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← mul_assoc]
      exact mul_le_mul (hbabs n) hcos (norm_nonneg _) (by positivity)
    have hFreal : ∀ θ : ℝ, F θ = (H θ : ℂ) := by
      intro θ
      simp only [hF, hH]
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n => ?_
      push_cast
      rfl
    have hpi := Real.pi_pos
    have hfreq : ∃ᶠ z in 𝓝[≠] (((3 * Real.pi / 4 : ℝ)) : ℂ), F z = 0 := by
      have htend : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] (3 * Real.pi / 4))
          (𝓝[≠] (((3 * Real.pi / 4 : ℝ)) : ℂ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (Complex.continuous_ofReal.continuousAt.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact fun h => ht (Complex.ofReal_inj.1 h)
      refine htend.frequently (Eventually.frequently ?_)
      have hI : Set.Ioo (Real.pi/2) Real.pi ∈ 𝓝 (3 * Real.pi / 4) :=
        Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [nhdsWithin_le_nhds hI] with t ht
      have h1 : Real.cos t ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le ht.1.le (by linarith [ht.2])
      rw [hFreal, heq t ⟨by linarith [ht.1], ht.2.le⟩, expNegInvGlue.zero_of_nonpos h1,
        Complex.ofReal_zero]
    have hall := (hFdiff.analyticOnNhd hUopen).eqOn_zero_of_preconnected_of_frequently_eq_zero
      hUconn (hUreal _) hfreq
    have h0 : F ((0:ℝ):ℂ) = 0 := hall (hUreal 0)
    rw [hFreal, heq 0 ⟨le_rfl, hpi.le⟩, Real.cos_zero, Complex.ofReal_eq_zero] at h0
    exact (expNegInvGlue.pos_of_pos one_pos).ne' h0
