import OMAStatements.S_mo_483068
import Mathlib

open scoped FourierTransform ContDiff
open MeasureTheory Set Filter Topology
open OMA.S_mo_483068

lemma aux_exp_int (s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun u => (1 - Real.cos u) * s * Real.exp (-(s * u))) (Ioi 0) ∧
    ∫ u in Ioi (0:ℝ), (1 - Real.cos u) * s * Real.exp (-(s * u)) = (1 + s ^ 2)⁻¹ := by
  have h1 : (s^2+1) ≠ 0 := by positivity
  have hs0 : s ≠ 0 := hs.ne'
  let G : ℝ → ℝ := fun u => s * (-(Real.exp (-(s * u))) / s
    - Real.exp (-(s * u)) * (Real.sin u - s * Real.cos u) / (s^2+1))
  have hd : ∀ u ∈ Ici (0:ℝ), HasDerivAt G ((1 - Real.cos u) * s * Real.exp (-(s * u))) u := by
    intro u _
    have he : HasDerivAt (fun u => Real.exp (-(s * u))) (Real.exp (-(s * u)) * (-(s * 1))) u :=
      ((hasDerivAt_id u).const_mul s).neg.exp
    have ht : HasDerivAt (fun u => Real.sin u - s * Real.cos u)
        (Real.cos u - s * (-Real.sin u)) u :=
      (Real.hasDerivAt_sin u).sub ((Real.hasDerivAt_cos u).const_mul s)
    have := ((he.neg.div_const s).sub ((he.mul ht).div_const (s^2+1))).const_mul s
    refine this.congr_deriv ?_
    field_simp
    ring
  have hpos : ∀ u ∈ Ioi (0:ℝ), 0 ≤ (1 - Real.cos u) * s * Real.exp (-(s * u)) := by
    intro u _
    have : 0 ≤ 1 - Real.cos u := by linarith [Real.cos_le_one u]
    positivity
  have hexp : Tendsto (fun u => Real.exp (-(s * u))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hs)
  have hlim : Tendsto G atTop (𝓝 0) := by
    have hb : Tendsto (fun u => Real.exp (-(s * u)) * (Real.sin u - s * Real.cos u)) atTop (𝓝 0) := by
      apply squeeze_zero_norm (a := fun u => Real.exp (-(s * u)) * (1 + s))
      · intro u
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        rw [abs_le]
        constructor <;> nlinarith [Real.neg_one_le_sin u, Real.sin_le_one u,
          Real.neg_one_le_cos u, Real.cos_le_one u]
      · simpa using hexp.mul_const (1 + s)
    have := ((hexp.neg.div_const s).sub (hb.div_const (s^2+1))).const_mul s
    simpa [G] using this
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim]
  have h2 : (1 + s^2) ≠ 0 := by positivity
  simp only [G, mul_zero, neg_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero]
  field_simp
  ring

lemma aux_C :
    IntegrableOn (fun u : ℝ => (1 - Real.cos u) / u ^ 2) (Ioi 0) ∧
    ∫ u in Ioi (0:ℝ), (1 - Real.cos u) / u ^ 2 = Real.pi / 2 := by
  let H : ℝ → ℝ → ℝ := fun s u => (1 - Real.cos u) * s * Real.exp (-(s * u))
  have hint : Integrable (Function.uncurry H)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
    have hm : AEStronglyMeasurable (Function.uncurry H)
        ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
      apply Continuous.aestronglyMeasurable
      simp only [H, Function.uncurry_def]
      fun_prop
    rw [integrable_prod_iff hm]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (aux_exp_int s hs).1
    · have : IntegrableOn (fun s : ℝ => (1 + s^2)⁻¹) (Ioi 0) :=
        integrable_inv_one_add_sq.integrableOn
      refine this.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [← (aux_exp_int s hs).2]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have hs' : (0:ℝ) < s := hs
      have : 0 ≤ 1 - Real.cos u := by linarith [Real.cos_le_one u]
      simp only [Function.uncurry_apply_pair, H]
      rw [Real.norm_of_nonneg (by positivity)]
  have hin : ∀ᵐ u ∂(volume.restrict (Ioi (0:ℝ))),
      ∫ s in Ioi (0:ℝ), H s u = (1 - Real.cos u) / u ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : (0:ℝ) < u := hu
    have key : ∫ s in Ioi (0:ℝ), s * Real.exp (-(u * s)) = (u^2)⁻¹ := by
      have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := u) two_pos hu'
      norm_num [Real.Gamma_two] at this
      rw [this]
    have : (fun s => H s u) = fun s => (1 - Real.cos u) * (s * Real.exp (-(u * s))) := by
      funext s
      simp only [H]
      rw [mul_comm s u]
      ring
    rw [this, integral_const_mul, key, div_eq_mul_inv]
  refine ⟨hint.integral_prod_right.congr hin, ?_⟩
  rw [← integral_congr_ae hin, ← integral_integral_swap hint]
  have : ∫ s in Ioi (0:ℝ), ∫ u in Ioi (0:ℝ), H s u = ∫ s in Ioi (0:ℝ), (1 + s^2)⁻¹ := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    exact (aux_exp_int s hs).2
  rw [this, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]

lemma aux_scaled (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun y : ℝ => (1 - Real.cos (a * y)) / y ^ 2) (Ioi 0) ∧
    ∫ y in Ioi (0:ℝ), (1 - Real.cos (a * y)) / y ^ 2 = a * (Real.pi / 2) := by
  have ha0 : a ≠ 0 := ha.ne'
  have heq : (fun y : ℝ => (1 - Real.cos (a * y)) / y ^ 2)
      = fun y => a^2 * ((fun u : ℝ => (1 - Real.cos u) / u ^ 2) (a * y)) := by
    funext y
    simp only [mul_pow]
    field_simp
  rw [heq]
  constructor
  · have : IntegrableOn (fun y => (fun u : ℝ => (1 - Real.cos u) / u ^ 2) (a * y)) (Ioi 0) := by
      rw [integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ => (1 - Real.cos u) / u ^ 2) 0 ha,
        mul_zero]
      exact aux_C.1
    exact Integrable.const_mul this (a^2)
  · rw [integral_const_mul,
      integral_comp_mul_left_Ioi (fun u : ℝ => (1 - Real.cos u) / u ^ 2) 0 ha, mul_zero,
      aux_C.2, smul_eq_mul]
    field_simp

lemma aux_identity (φ : ℝ → ℝ) (h : Admissible φ) :
    IntegrableOn (fun y => (1 - φ y) / y ^ 2) (Ioi 0) ∧
    ∫ y in Ioi (0:ℝ), (1 - φ y) / y ^ 2
      = 2 * Real.pi ^ 2 * ∫ t in Ioi (0 : ℝ), t * (𝓕 (fun x => (φ x : ℂ)) t).re := by
  obtain ⟨hc, heven, hsupp, hle, h0, hF, htF⟩ := h
  set f : ℝ → ℂ := fun x => (φ x : ℂ) with hf
  have hfc : Continuous f := Complex.continuous_ofReal.comp hc
  have hcs : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  have hfi : Integrable f := (hc.integrable_of_hasCompactSupport hcs).ofReal
  set g : ℝ → ℝ := fun t => (𝓕 f t).re with hg
  have hgi : Integrable g := hF.re
  have htg : Integrable (fun t => t * g t) := by
    refine htF.re.congr (Eventually.of_forall fun t => ?_)
    simp [hg]
  have hFeven : ∀ t, 𝓕 f (-t) = 𝓕 f t := by
    intro t
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_neg_eq_self]
    congr 1
    funext v
    have e1 : f (-v) = f v := by simp [hf, heven]
    have e2 : -2 * Real.pi * -v * -t = -2 * Real.pi * v * t := by ring
    rw [e1, e2]
  have hinv : ∀ y : ℝ,
      Integrable (fun t : ℝ => Complex.exp (((2 * Real.pi * (t * y) : ℝ) : ℂ) * Complex.I) * 𝓕 f t) ∧
      ∫ t : ℝ, Complex.exp (((2 * Real.pi * (t * y) : ℝ) : ℂ) * Complex.I) * 𝓕 f t = f y := by
    intro y
    constructor
    · refine hF.bdd_mul (c := 1) ?_ (Eventually.of_forall fun t => ?_)
      · exact (by fun_prop : Continuous fun t : ℝ =>
          Complex.exp (((2 * Real.pi * (t * y) : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable
      · rw [Complex.norm_exp_ofReal_mul_I]
    · have := congrFun (hfc.fourierInv_fourier_eq hfi hF) y
      rw [Real.fourierInv_eq'] at this
      rw [← this]
      congr 1
      funext t
      simp [mul_comm]
  have hcosint : ∀ y : ℝ, Integrable (fun t => g t * Real.cos (2 * Real.pi * t * y)) := by
    intro y
    refine hgi.mul_bdd (c := 1) ?_ (Eventually.of_forall fun t => ?_)
    · exact (by fun_prop : Continuous fun t : ℝ =>
        Real.cos (2 * Real.pi * t * y)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
  have hre : ∀ y : ℝ, ∫ t : ℝ, (Complex.exp (((2 * Real.pi * (t * y) : ℝ) : ℂ) * Complex.I)
      * 𝓕 f t).re = φ y := by
    intro y
    have := integral_re (hinv y).1
    simp only [RCLike.re_to_complex] at this
    rw [this, (hinv y).2]
    simp [hf]
  have hcos : ∀ y : ℝ, ∫ t, g t * Real.cos (2 * Real.pi * t * y) = φ y := by
    intro y
    have i1 : Integrable (fun t : ℝ => (Complex.exp (((2 * Real.pi * (t * y) : ℝ) : ℂ) * Complex.I)
      * 𝓕 f t).re) := (hinv y).1.re
    have i2 : Integrable (fun t : ℝ => (Complex.exp (((2 * Real.pi * (t * (-y)) : ℝ) : ℂ) * Complex.I)
      * 𝓕 f t).re) := (hinv (-y)).1.re
    have hsum := integral_add i1 i2
    rw [hre y, hre (-y), heven] at hsum
    have : ∀ t : ℝ, (Complex.exp (((2 * Real.pi * (t * y) : ℝ) : ℂ) * Complex.I) * 𝓕 f t).re
        + (Complex.exp (((2 * Real.pi * (t * (-y)) : ℝ) : ℂ) * Complex.I) * 𝓕 f t).re
        = 2 * (g t * Real.cos (2 * Real.pi * t * y)) := by
      intro t
      have e1 : 2 * Real.pi * (t * y) = 2 * Real.pi * t * y := by ring
      have e2 : 2 * Real.pi * (t * (-y)) = -(2 * Real.pi * t * y) := by ring
      rw [e1, e2]
      simp only [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Real.cos_neg, Real.sin_neg, hg]
      ring
    simp only [this] at hsum
    rw [integral_const_mul] at hsum
    linarith
  have hhalf : ∀ y : ℝ, 2 * ∫ t in Ioi (0:ℝ), g t * Real.cos (2 * Real.pi * t * y) = φ y := by
    intro y
    rw [← hcos y, ← integral_comp_abs (f := fun t => g t * Real.cos (2 * Real.pi * t * y))]
    congr 1
    funext t
    rcases abs_choice t with ht | ht
    · rw [ht]
    · rw [ht]
      have e1 : g (-t) = g t := by simp only [hg, hFeven]
      have e2 : 2 * Real.pi * -t * y = -(2 * Real.pi * t * y) := by ring
      rw [e1, e2, Real.cos_neg]
  let K : ℝ → ℝ → ℝ := fun t y => 2 * g t * ((1 - Real.cos (2 * Real.pi * t * y)) / y ^ 2)
  have hKm : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
    have a1 : AEStronglyMeasurable (fun p : ℝ × ℝ => 2 * g p.1)
        ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) :=
      (hgi.restrict.aestronglyMeasurable.comp_fst).const_mul 2
    have a2 : Measurable (fun p : ℝ × ℝ => (1 - Real.cos (2 * Real.pi * p.1 * p.2)) / p.2 ^ 2) := by
      fun_prop
    exact a1.mul a2.aestronglyMeasurable
  have hKint : Integrable (Function.uncurry K)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
    rw [integrable_prod_iff hKm]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : (0:ℝ) < t := ht
      have ha : 0 < 2 * Real.pi * t := by positivity
      exact Integrable.const_mul (aux_scaled _ ha).1 (2 * g t)
    · have : IntegrableOn (fun t => 2 * Real.pi ^ 2 * ‖t * g t‖) (Ioi 0) :=
        (htg.norm.const_mul _).integrableOn
      refine this.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : (0:ℝ) < t := ht
      have ha : 0 < 2 * Real.pi * t := by positivity
      have e : ∫ y in Ioi (0:ℝ), ‖Function.uncurry K (t, y)‖
          = ∫ y in Ioi (0:ℝ), ‖2 * g t‖ * ((1 - Real.cos (2 * Real.pi * t * y)) / y ^ 2) := by
        congr 1
        funext y
        have : 0 ≤ 1 - Real.cos (2 * Real.pi * t * y) := by
          linarith [Real.cos_le_one (2 * Real.pi * t * y)]
        simp only [Function.uncurry_apply_pair, K]
        rw [norm_mul, Real.norm_of_nonneg (div_nonneg this (sq_nonneg y))]
      rw [e, integral_const_mul, (aux_scaled _ ha).2]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg ht'.le, Real.norm_of_nonneg (zero_le_two)]
      ring
  have hin : ∀ᵐ y ∂(volume.restrict (Ioi (0:ℝ))),
      ∫ t in Ioi (0:ℝ), K t y = (1 - φ y) / y ^ 2 := by
    refine Eventually.of_forall fun y => ?_
    have h1 : 2 * ∫ t in Ioi (0:ℝ), g t = 1 := by
      have := hhalf 0
      simpa [h0] using this
    have e : (fun t => K t y)
        = fun t => (2 / y^2) * (g t - g t * Real.cos (2 * Real.pi * t * y)) := by
      funext t
      simp only [K]
      ring
    rw [e, integral_const_mul, integral_sub hgi.integrableOn (hcosint y).integrableOn,
      ← h1, ← hhalf y]
    ring
  refine ⟨hKint.integral_prod_right.congr hin, ?_⟩
  rw [← integral_congr_ae hin, ← integral_integral_swap hKint, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : (0:ℝ) < t := ht
  have ha : 0 < 2 * Real.pi * t := by positivity
  simp only [K]
  rw [integral_const_mul, (aux_scaled _ ha).2]
  simp only [hg]
  ring

lemma aux_tail (c : ℝ) (hc : 0 < c) :
    IntegrableOn (fun y : ℝ => (y ^ 2)⁻¹) (Ioi c) ∧ ∫ y in Ioi c, (y ^ 2)⁻¹ = c⁻¹ := by
  have e : EqOn (fun y : ℝ => y ^ (-2 : ℝ)) (fun y => (y ^ 2)⁻¹) (Ioi c) := by
    intro y hy
    have : 0 < y := lt_trans hc hy
    simp only
    rw [Real.rpow_neg this.le, Real.rpow_two]
  constructor
  · exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hc).congr_fun e measurableSet_Ioi
  · rw [← setIntegral_congr_fun measurableSet_Ioi e,
      integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hc]
    have : (-2:ℝ) + 1 = -1 := by norm_num
    rw [this, Real.rpow_neg_one]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_483068.main := by
  have hpi : 0 < 2 * Real.pi ^ 2 := by positivity
  constructor
  · intro φ h
    obtain ⟨hi, he⟩ := aux_identity φ h
    obtain ⟨_, _, hsupp, hle, _, _, _⟩ := h
    have h1 : 1 ≤ ∫ y in Ioi (0:ℝ), (1 - φ y) / y ^ 2 := by
      have a : ∫ y in Ioi (1:ℝ), (1 - φ y) / y ^ 2 = 1 := by
        have : ∫ y in Ioi (1:ℝ), (1 - φ y) / y ^ 2 = ∫ y in Ioi (1:ℝ), (y ^ 2)⁻¹ := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro y hy
          have hy' : (1:ℝ) < y := hy
          have : φ y = 0 := by
            by_contra hne
            have := (hsupp (Function.mem_support.mpr hne)).2
            linarith
          simp [this]
        rw [this, (aux_tail 1 one_pos).2, inv_one]
      calc (1:ℝ) = ∫ y in Ioi (1:ℝ), (1 - φ y) / y ^ 2 := a.symm
        _ ≤ ∫ y in Ioi (0:ℝ), (1 - φ y) / y ^ 2 := by
          apply setIntegral_mono_set hi
          · refine Eventually.of_forall fun y => ?_
            have : 0 ≤ 1 - φ y := by linarith [(abs_le.mp (hle y)).2]
            exact div_nonneg this (sq_nonneg y)
          · exact HasSubset.Subset.eventuallyLE (Ioi_subset_Ioi zero_le_one)
    rw [he] at h1
    rw [div_le_iff₀ hpi]
    linarith
  · intro ε hε
    set δ : ℝ := min (1/2) ε with hδ
    have hδ0 : 0 < δ := lt_min (by norm_num) hε
    have hδ1 : δ ≤ 1/2 := min_le_left _ _
    have hδε : δ ≤ ε := min_le_right _ _
    let b : ContDiffBump (0:ℝ) := ⟨1 - δ, 1, by linarith, by linarith⟩
    let φ : ℝ → ℝ := fun x => b x
    have hsupp : Function.support φ ⊆ Icc (-1) 1 := by
      intro x hx
      have : x ∈ Function.support (b : ℝ → ℝ) := hx
      rw [b.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at this
      have h' : |x| < 1 := this
      exact ⟨(abs_lt.mp h').1.le, (abs_lt.mp h').2.le⟩
    have hcs : HasCompactSupport (fun x => (φ x : ℂ)) :=
      b.hasCompactSupport.comp_left Complex.ofReal_zero
    have hsm : ContDiff ℝ ∞ (fun x => (φ x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp b.contDiff
    let S : SchwartzMap ℝ ℂ := hcs.toSchwartzMap hsm
    have hS : (S : ℝ → ℂ) = fun x => (φ x : ℂ) := rfl
    have hFS : ((𝓕 S : SchwartzMap ℝ ℂ) : ℝ → ℂ) = 𝓕 (fun x => (φ x : ℂ)) := by
      rw [← hS]
      exact SchwartzMap.fourier_coe S
    have hFi : Integrable (𝓕 (fun x => (φ x : ℂ))) := by
      rw [← hFS]
      exact (𝓕 S : SchwartzMap ℝ ℂ).integrable
    have htFi : Integrable (fun t : ℝ => (t : ℂ) * 𝓕 (fun x => (φ x : ℂ)) t) := by
      rw [← hFS]
      refine (SchwartzMap.integrable_pow_mul volume (𝓕 S : SchwartzMap ℝ ℂ) 1).mono' ?_ ?_
      · exact (Complex.continuous_ofReal.mul
          (𝓕 S : SchwartzMap ℝ ℂ).continuous).aestronglyMeasurable
      · refine Eventually.of_forall fun t => ?_
        rw [norm_mul, Complex.norm_real, pow_one]
    have hadm : Admissible φ := by
      refine ⟨b.continuous, fun x => b.neg x, hsupp, fun x => ?_, ?_, hFi, htFi⟩
      · rw [abs_le]
        exact ⟨le_trans (by norm_num) (b.nonneg' x), b.le_one⟩
      · exact b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    refine ⟨φ, hadm, ?_⟩
    obtain ⟨hi, he⟩ := aux_identity φ hadm
    have hc : 0 < 1 - δ := by linarith
    have h1 : ∫ y in Ioi (0:ℝ), (1 - φ y) / y ^ 2 ≤ (1 - δ)⁻¹ := by
      have hind : IntegrableOn ((Ioi (1-δ)).indicator (fun y : ℝ => (y ^ 2)⁻¹)) (Ioi 0) :=
        (IntegrableOn.integrable_indicator (aux_tail _ hc).1 measurableSet_Ioi).integrableOn
      have hm : ∫ y in Ioi (0:ℝ), (1 - φ y) / y ^ 2
          ≤ ∫ y in Ioi (0:ℝ), (Ioi (1-δ)).indicator (fun y : ℝ => (y ^ 2)⁻¹) y := by
        apply setIntegral_mono_on hi hind measurableSet_Ioi
        intro y hy
        have hy' : (0:ℝ) < y := hy
        by_cases hyc : y ∈ Ioi (1-δ)
        · rw [indicator_of_mem hyc, div_eq_mul_inv]
          have : 1 - φ y ≤ 1 := by
            have : 0 ≤ φ y := b.nonneg' y
            linarith
          exact mul_le_of_le_one_left (by positivity) this
        · rw [indicator_of_notMem hyc]
          have hyle : y ≤ 1 - δ := not_lt.mp hyc
          have : φ y = 1 := by
            apply b.one_of_mem_closedBall
            rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hy']
            exact hyle
          simp [this]
      rw [setIntegral_indicator measurableSet_Ioi,
        inter_eq_self_of_subset_right (Ioi_subset_Ioi hc.le), (aux_tail _ hc).2] at hm
      exact hm
    rw [he] at h1
    have h2 : (1 - δ)⁻¹ ≤ 1 + 2 * δ := by
      rw [inv_le_iff_one_le_mul₀ hc]
      nlinarith
    have h3 : 1 / (2 * Real.pi ^ 2) + ε = (1 + ε * (2 * Real.pi ^ 2)) / (2 * Real.pi ^ 2) := by
      field_simp
    rw [h3, lt_div_iff₀ hpi]
    have hpi3 := Real.pi_gt_three
    have h4 : 2 * δ < ε * (2 * Real.pi ^ 2) := by
      have : 1 < Real.pi ^ 2 := by nlinarith
      nlinarith
    show (∫ t in Ioi (0 : ℝ), t * (𝓕 (fun x => (φ x : ℂ)) t).re) * (2 * Real.pi ^ 2)
      < 1 + ε * (2 * Real.pi ^ 2)
    linarith
