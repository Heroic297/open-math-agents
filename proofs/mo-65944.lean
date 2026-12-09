import OMAStatements.S_mo_65944
import Mathlib

open MeasureTheory Metric Complex Filter Topology
open scoped Real Convolution ComplexConjugate

lemma OMA.smooth_case (g : ℂ → ℂ) (hg : Differentiable ℝ g)
    (h0 : ∀ (z : ℂ) (r : ℝ), 0 < r → (∮ w in C(z, r), g w) = 0) : Differentiable ℂ g := by
  intro z
  rw [differentiableAt_complex_iff_differentiableAt_real]
  refine ⟨hg z, ?_⟩
  set L := fderiv ℝ g z with hL
  set a : ℂ := (L 1 - I * L I) / 2 with ha
  set b : ℂ := (L 1 + I * L I) / 2 with hb
  have hdec : ∀ h : ℂ, L h = a * h + b * conj h := by
    intro h
    have h1 : L h = (h.re : ℂ) * L 1 + (h.im : ℂ) * L I := by
      have e : h = h.re • (1 : ℂ) + h.im • I := by
        simp [Complex.real_smul, Complex.re_add_im]
      conv_lhs => rw [e]
      rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    have e2 : conj h = (h.re : ℂ) - (h.im : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [h1, e2, ha, hb]
    conv_rhs => arg 1; arg 2; rw [← Complex.re_add_im h]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hbound : ∀ ε : ℝ, 0 < ε → ‖b‖ ≤ ε := by
    intro ε hε
    have ho := (hg z).hasFDerivAt.isLittleO.def hε
    rw [Metric.eventually_nhds_iff] at ho
    obtain ⟨δ, hδ, H⟩ := ho
    set r := δ / 2 with hr
    have hr0 : 0 < r := by positivity
    have hnorm : ∀ w ∈ sphere z r, ‖g w - g z - L (w - z)‖ ≤ ε * r := by
      intro w hw
      have hw' : dist w z = r := hw
      have h2 := H (y := w) (by rw [hw', hr]; linarith)
      rw [← hL] at h2
      rwa [← dist_eq_norm w z, hw'] at h2
    have hle := circleIntegral.norm_integral_le_of_norm_le_const hr0.le hnorm
    have hgc : Continuous g := hg.continuous
    have hLc : Continuous (fun w : ℂ => L (w - z)) :=
      L.continuous.comp (continuous_id.sub continuous_const)
    have i1 : CircleIntegrable g z r := hgc.continuousOn.circleIntegrable hr0.le
    have i2 : CircleIntegrable (fun _ : ℂ => g z) z r :=
      continuousOn_const.circleIntegrable hr0.le
    have i3 : CircleIntegrable (fun w => L (w - z)) z r :=
      hLc.continuousOn.circleIntegrable hr0.le
    have i12 : CircleIntegrable (fun w => g w - g z) z r :=
      (hgc.sub continuous_const).continuousOn.circleIntegrable hr0.le
    have hconst : (∮ _ in C(z, r), g z) = 0 :=
      DiffContOnCl.circleIntegral_eq_zero hr0.le
        (differentiable_const (g z)).diffContOnCl
    have hlin : (∮ w in C(z, r), L (w - z)) = b * (r : ℂ) ^ 2 * (2 * π * I) := by
      have heq : Set.EqOn (fun w => L (w - z))
          (fun w => a * (w - z) + (b * (r : ℂ) ^ 2) * (w - z)⁻¹) (sphere z r) := by
        intro w hw
        have hw' : ‖w - z‖ = r := by
          rw [← dist_eq_norm]; exact hw
        have hne : w - z ≠ 0 := by
          intro h
          rw [h, norm_zero] at hw'
          linarith
        have hc : conj (w - z) = (r : ℂ) ^ 2 * (w - z)⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq₀ hne, mul_comm, Complex.mul_conj,
            Complex.normSq_eq_norm_sq, hw']
          push_cast
          rfl
        simp only
        rw [hdec, hc]
        ring
      rw [circleIntegral.integral_congr hr0.le heq]
      have j1 : CircleIntegrable (fun w => a * (w - z)) z r :=
        (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn.circleIntegrable
          hr0.le
      have j2 : CircleIntegrable (fun w => (b * (r : ℂ) ^ 2) * (w - z)⁻¹) z r := by
        apply ContinuousOn.circleIntegrable hr0.le
        apply continuousOn_const.mul
        apply ContinuousOn.inv₀ (continuous_id.sub continuous_const).continuousOn
        intro w hw h
        have hw' : ‖w - z‖ = r := by
          rw [← dist_eq_norm]; exact hw
        have h' : w - z = 0 := h
        rw [h', norm_zero] at hw'
        linarith
      rw [circleIntegral.integral_add j1 j2]
      have k1 : (∮ w in C(z, r), a * (w - z)) = 0 :=
        DiffContOnCl.circleIntegral_eq_zero hr0.le
          (Differentiable.diffContOnCl (by fun_prop))
      rw [k1, circleIntegral.integral_const_mul,
        circleIntegral.integral_sub_center_inv z hr0.ne', zero_add]
    rw [circleIntegral.integral_sub i12 i3, circleIntegral.integral_sub i1 i2,
      h0 z r hr0, hconst, hlin] at hle
    have hn : ‖(0 : ℂ) - 0 - b * (r : ℂ) ^ 2 * (2 * π * I)‖ = ‖b‖ * (2 * π * r ^ 2) := by
      rw [sub_zero, zero_sub, norm_neg]
      simp [abs_of_pos Real.pi_pos, abs_of_pos hr0]
      ring
    rw [hn] at hle
    have hpos : 0 < 2 * π * r ^ 2 := by positivity
    have : ‖b‖ * (2 * π * r ^ 2) ≤ ε * (2 * π * r ^ 2) := by
      calc _ ≤ 2 * π * r * (ε * r) := hle
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hpos
  have hb0 : b = 0 := by
    have : ‖b‖ ≤ 0 := le_of_forall_pos_le_add (fun ε hε => by simpa using hbound ε hε)
    exact norm_le_zero_iff.mp this
  have h3 : L 1 + I * L I = 0 := by
    have := hb0
    rw [hb] at this
    simpa using this
  rw [smul_eq_mul]
  linear_combination (-I) * h3 + (L I) * Complex.I_sq

theorem OMA.solution : type_of% @OMA.S_mo_65944.main := by
  intro f hf h0
  let φ : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨1 / ((n : ℝ) + 2), 1 / ((n : ℝ) + 1), by positivity,
      one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
  let F : ℕ → ℂ → ℂ := fun n =>
    ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)
  have hF : ∀ n, Differentiable ℂ (F n) := by
    intro n
    set ρ := (φ n).normed volume with hρ
    have hρc : Continuous ρ := (φ n).continuous_normed
    have hval : ∀ x, F n x = ∫ t, ρ t • f (x - t) := fun x => rfl
    have hsm : ContDiff ℝ 1 (F n) :=
      HasCompactSupport.contDiff_convolution_left _ (φ n).hasCompactSupport_normed
        (φ n).contDiff_normed hf.locallyIntegrable
    apply OMA.smooth_case _ (hsm.differentiable (by norm_num))
    intro z r hr
    let G : ℝ → ℂ → ℂ := fun θ t =>
      (circleMap 0 r θ * I) • (ρ t • f (circleMap z r θ - t))
    have hGc : Continuous (Function.uncurry G) := by
      have c1 : Continuous (fun p : ℝ × ℂ => circleMap 0 r p.1 * I) :=
        ((continuous_circleMap 0 r).comp continuous_fst).mul continuous_const
      have c2 : Continuous (fun p : ℝ × ℂ => ρ p.2) := hρc.comp continuous_snd
      have c3 : Continuous (fun p : ℝ × ℂ => f (circleMap z r p.1 - p.2)) :=
        hf.comp (((continuous_circleMap z r).comp continuous_fst).sub continuous_snd)
      have c4 : Continuous (fun p : ℝ × ℂ => ρ p.2 • f (circleMap z r p.1 - p.2)) :=
        c2.smul c3
      exact c1.smul c4
    have hint : Integrable (Function.uncurry G)
        ((volume.restrict (Set.uIoc 0 (2 * π))).prod volume) := by
      have h1 : IntegrableOn (Function.uncurry G)
          (Set.uIcc 0 (2 * π) ×ˢ closedBall (0 : ℂ) (φ n).rOut) (volume.prod volume) :=
        hGc.continuousOn.integrableOn_compact (isCompact_uIcc.prod (isCompact_closedBall _ _))
      have h2 : IntegrableOn (Function.uncurry G)
          (Set.uIcc 0 (2 * π) ×ˢ Set.univ) (volume.prod volume) := by
        apply h1.of_forall_diff_eq_zero (measurableSet_uIcc.prod MeasurableSet.univ)
        rintro ⟨θ, t⟩ ⟨hm, hn⟩
        have ht : t ∉ closedBall (0 : ℂ) (φ n).rOut := fun h => hn ⟨hm.1, h⟩
        have : ρ t = 0 := by
          have hs : t ∉ Function.support ρ := by
            rw [hρ, (φ n).support_normed_eq]
            exact fun h => ht (ball_subset_closedBall h)
          simpa using hs
        simp [Function.uncurry, G, this]
      have h3 := h2.mono_set (Set.prod_mono Set.uIoc_subset_uIcc (Set.Subset.refl Set.univ))
      unfold IntegrableOn at h3
      rwa [← Measure.prod_restrict, Measure.restrict_univ] at h3
    have e1 : (∮ w in C(z, r), F n w) = ∫ θ in (0 : ℝ)..2 * π, ∫ t, G θ t := by
      unfold circleIntegral
      apply intervalIntegral.integral_congr
      intro θ _
      simp only [G]
      rw [deriv_circleMap, hval, integral_smul]
    rw [e1, intervalIntegral_integral_swap hint]
    have e2 : ∀ t, (∫ θ in (0 : ℝ)..2 * π, G θ t) = 0 := by
      intro t
      have e3 : (∫ θ in (0 : ℝ)..2 * π, G θ t) = ρ t • (∮ w in C(z - t, r), f w) := by
        unfold circleIntegral
        rw [← intervalIntegral.integral_smul]
        apply intervalIntegral.integral_congr
        intro θ _
        have hc : circleMap z r θ - t = circleMap (z - t) r θ := by
          simp only [circleMap]; ring
        simp only [G]
        rw [deriv_circleMap, hc, smul_comm]
      rw [e3, h0 _ _ hr, smul_zero]
    simp [e2]
  have hlim : TendstoLocallyUniformlyOn F f atTop Set.univ := by
    rw [tendstoLocallyUniformlyOn_univ, Metric.tendstoLocallyUniformly_iff]
    intro ε hε x
    refine ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩
    have huc : UniformContinuousOn f (closedBall x 2) :=
      (isCompact_closedBall x 2).uniformContinuousOn_of_continuous hf.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, H⟩ := huc (ε / 2) (by positivity)
    have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [ht.eventually (gt_mem_nhds (lt_min hδ one_pos))] with n hn
    intro y hy
    have hy' : dist y x < 1 := hy
    have hle : dist (F n y) (f y) ≤ ε / 2 := by
      apply ContDiffBump.dist_normed_convolution_le hf.aestronglyMeasurable
      intro w hw
      have hw' : dist w y < 1 / ((n : ℝ) + 1) := hw
      have hwδ : dist w y < δ := lt_of_lt_of_le (hw'.trans hn) (min_le_left _ _)
      have hw1 : dist w y < 1 := lt_of_lt_of_le (hw'.trans hn) (min_le_right _ _)
      have m1 : w ∈ closedBall x 2 := by
        rw [mem_closedBall]
        linarith [dist_triangle w y x]
      have m2 : y ∈ closedBall x 2 := by
        rw [mem_closedBall]
        linarith
      exact (H w m1 y m2 hwδ).le
    rw [dist_comm]
    linarith
  have := hlim.differentiableOn (Eventually.of_forall (fun n => (hF n).differentiableOn))
    isOpen_univ
  exact differentiableOn_univ.mp this
