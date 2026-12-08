import OMAStatements.S_mo_199185
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_199185.main := by
  intro f hm hd hirr
  set g : ℚ[X] := f.map (Int.castRingHom ℚ) with hg
  have hgm : g.Monic := hm.map _
  have hgd : g.natDegree = 3 := by
    rw [hg, hm.natDegree_map]; exact hd
  have hg0 : g ≠ 0 := hgm.ne_zero
  have haev : ∀ z : ℂ, aeval z g = aeval z f := by
    intro z
    rw [hg, ← algebraMap_int_eq, aeval_map_algebraMap]
  have hf : f = X ^ 3 + C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
    have h3 : f.coeff 3 = 1 := by
      rw [← hd]; exact hm.coeff_natDegree
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow, hd]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h3, map_one]
    ring
  obtain ⟨a, ha⟩ : ∃ a, f.coeff 2 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, f.coeff 1 = b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, f.coeff 0 = c := ⟨_, rfl⟩
  rw [ha, hb, hc] at hf
  have hev : ∀ z : ℂ, aeval z f = z ^ 3 + (a:ℂ) * z ^ 2 + (b:ℂ) * z + (c:ℂ) := by
    intro z
    conv_lhs => rw [hf]
    simp
  have hmin : ∀ z : ℂ, aeval z f = 0 → g = minpoly ℚ z := by
    intro z hz
    exact minpoly.eq_of_irreducible_of_monic hirr (by rw [haev]; exact hz) hgm
  have hlow : ∀ z : ℂ, aeval z f = 0 → ∀ p : ℚ[X], aeval z p = 0 → p.natDegree < 3 → p = 0 := by
    intro z hz p hp hpd
    by_contra hp0
    have h1 : g ∣ p := by
      rw [hmin z hz]; exact minpoly.dvd ℚ z hp
    have h2 := natDegree_le_of_dvd h1 hp0
    omega
  constructor
  · rintro ⟨α, β, hne, hα, hβ, hfin⟩
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    -- a real root
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r ^ 3 + (a:ℝ) * r ^ 2 + (b:ℝ) * r + (c:ℝ) = 0 := by
      set M : ℝ := 1 + |(a:ℝ)| + |(b:ℝ)| + |(c:ℝ)| with hM
      have h1 : 1 ≤ M := by
        have := abs_nonneg (a:ℝ)
        have := abs_nonneg (b:ℝ)
        have := abs_nonneg (c:ℝ)
        linarith
      have hMM : M ≤ M ^ 2 := by nlinarith
      have h2 : |(a:ℝ) * M ^ 2 + (b:ℝ) * M + (c:ℝ)| ≤ (M - 1) * M ^ 2 := by
        have e1 : |(a:ℝ) * M ^ 2| = |(a:ℝ)| * M ^ 2 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg M)]
        have e2 : |(b:ℝ) * M| = |(b:ℝ)| * M := by
          rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ M)]
        have t1 := abs_add_le ((a:ℝ) * M ^ 2 + (b:ℝ) * M) (c:ℝ)
        have t2 := abs_add_le ((a:ℝ) * M ^ 2) ((b:ℝ) * M)
        have u1 : |(b:ℝ)| * M ≤ |(b:ℝ)| * M ^ 2 :=
          mul_le_mul_of_nonneg_left hMM (abs_nonneg _)
        have u2 : |(c:ℝ)| ≤ |(c:ℝ)| * M ^ 2 :=
          le_mul_of_one_le_right (abs_nonneg _) (le_trans h1 hMM)
        have e3 : (M - 1) * M ^ 2 = |(a:ℝ)| * M ^ 2 + |(b:ℝ)| * M ^ 2 + |(c:ℝ)| * M ^ 2 := by
          rw [hM]; ring
        linarith
      have h3 : |(a:ℝ) * M ^ 2 - (b:ℝ) * M + (c:ℝ)| ≤ (M - 1) * M ^ 2 := by
        have e1 : |(a:ℝ) * M ^ 2| = |(a:ℝ)| * M ^ 2 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg M)]
        have e2 : |-((b:ℝ) * M)| = |(b:ℝ)| * M := by
          rw [abs_neg, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ M)]
        have t1 := abs_add_le ((a:ℝ) * M ^ 2 + -((b:ℝ) * M)) (c:ℝ)
        have t2 := abs_add_le ((a:ℝ) * M ^ 2) (-((b:ℝ) * M))
        have u1 : |(b:ℝ)| * M ≤ |(b:ℝ)| * M ^ 2 :=
          mul_le_mul_of_nonneg_left hMM (abs_nonneg _)
        have u2 : |(c:ℝ)| ≤ |(c:ℝ)| * M ^ 2 :=
          le_mul_of_one_le_right (abs_nonneg _) (le_trans h1 hMM)
        have e3 : (M - 1) * M ^ 2 = |(a:ℝ)| * M ^ 2 + |(b:ℝ)| * M ^ 2 + |(c:ℝ)| * M ^ 2 := by
          rw [hM]; ring
        rw [sub_eq_add_neg]
        linarith
      let F : ℝ → ℝ := fun x => x ^ 3 + (a:ℝ) * x ^ 2 + (b:ℝ) * x + (c:ℝ)
      have hF : Continuous F := by fun_prop
      have hpos : 0 ≤ F M := by
        have := (abs_le.mp h2).1
        have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
        simp only [F]
        nlinarith
      have hneg : F (-M) ≤ 0 := by
        have := (abs_le.mp h3).2
        have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
        simp only [F]
        nlinarith
      obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hF.continuousOn
        ⟨hneg, hpos⟩
      exact ⟨x, hx⟩
    have hrroot : aeval (r:ℂ) f = 0 := by
      rw [hev]; exact_mod_cast hr
    have hmem : ∀ z : ℂ, aeval z f = 0 → z ∈ algebraicClosure ℚ ℂ := by
      intro z hz
      rw [mem_algebraicClosure_iff]
      exact ⟨g, hg0, by rw [haev]; exact hz⟩
    let A : algebraicClosure ℚ ℂ := ⟨α, hmem α hα⟩
    let B : algebraicClosure ℚ ℂ := ⟨β, hmem β hβ⟩
    let T : algebraicClosure ℚ ℂ := ⟨(r:ℂ), hmem _ hrroot⟩
    haveI : IsAlgClosure ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgClosure ℚ ℂ
    haveI : Normal ℚ (algebraicClosure ℚ ℂ) := IsAlgClosure.normal ℚ _
    let φ : algebraicClosure ℚ ℂ →ₐ[ℚ] ℂ := (algebraicClosure ℚ ℂ).val
    have hφinj : Function.Injective φ := fun x y h => Subtype.ext h
    have hTB : minpoly ℚ T = minpoly ℚ B := by
      have h1 : minpoly ℚ (φ T) = minpoly ℚ T := minpoly.algHom_eq φ hφinj T
      have h2 : minpoly ℚ (φ B) = minpoly ℚ B := minpoly.algHom_eq φ hφinj B
      have h3 : φ T = (r:ℂ) := rfl
      have h4 : φ B = β := rfl
      rw [← h1, ← h2, h3, h4, ← hmin _ hrroot, ← hmin _ hβ]
    obtain ⟨σ, hσB⟩ : ∃ σ : (algebraicClosure ℚ ℂ) ≃ₐ[ℚ] (algebraicClosure ℚ ℂ), σ B = T := by
      first
        | exact IsConjRoot.exists_algEquiv hTB
        | exact (Normal.minpoly_eq_iff_mem_orbit (algebraicClosure ℚ ℂ)).mp hTB
        | exact Normal.minpoly_eq_iff_mem_orbit.mp hTB
        | exact (isConjRoot_iff_exists_algEquiv.mp hTB)
    set s : ℂ := φ (σ A) with hs
    have hsroot : aeval s f = 0 := by
      have h1 : aeval A g = 0 := by
        apply hφinj
        rw [← aeval_algHom_apply, map_zero]
        show aeval α g = 0
        rw [haev]; exact hα
      have h2 : aeval (σ A) g = 0 := by
        rw [aeval_algHom_apply, h1, map_zero]
      have h3 : aeval (φ (σ A)) g = 0 := by
        rw [aeval_algHom_apply, h2, map_zero]
      rw [← haev]
      exact h3
    have hAB : (A / B) ^ n = 1 := by
      apply hφinj
      rw [map_pow, map_div₀, map_one]
      exact hpow
    have hsr : (s / (r:ℂ)) ^ n = 1 := by
      have h1 := congrArg (fun x => φ (σ x)) hAB
      simp only [map_pow, map_div₀, map_one, hσB] at h1
      exact h1
    have hr0 : (r:ℂ) ≠ 0 := by
      intro h
      rw [h, div_zero, zero_pow (by omega)] at hsr
      exact zero_ne_one hsr
    have hnorm : ‖s‖ = ‖(r:ℂ)‖ := by
      have h1 : ‖s / (r:ℂ)‖ = 1 :=
        Complex.norm_eq_one_of_pow_eq_one hsr (by omega)
      rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hr0)] at h1
      exact h1
    have hsne : s ≠ (r:ℂ) := by
      intro h
      have h1 : σ A = σ B := by
        rw [hσB]
        apply hφinj
        exact h
      have h2 : A = B := σ.injective h1
      exact hne (congrArg Subtype.val h2)
    by_cases him : s.im = 0
    · exfalso
      have hsre : s = (s.re : ℂ) := by
        apply Complex.ext
        · simp
        · simpa using him
      have habs : |s.re| = |r| := by
        have h5 : ‖(s.re : ℂ)‖ = ‖(r:ℂ)‖ := by rw [← hsre]; exact hnorm
        rw [Complex.norm_real, Complex.norm_real] at h5
        simpa only [Real.norm_eq_abs] using h5
      have hneg : s = -(r:ℂ) := by
        rcases abs_eq_abs.mp habs with h | h
        · exact absurd (hsre.trans (congrArg (fun x : ℝ => (x:ℂ)) h)) hsne
        · have h6 : s = ((-r : ℝ) : ℂ) := hsre.trans (congrArg (fun x : ℝ => (x:ℂ)) h)
          rw [h6]; push_cast; ring
      have e1 := hrroot
      have e2 := hsroot
      rw [hev] at e1 e2
      rw [hneg] at e2
      have e3 : (a:ℂ) * (r:ℂ) ^ 2 + (c:ℂ) = 0 := by
        linear_combination (e1 + e2) / 2
      have p1 : (C (a:ℚ) * X ^ 2 + C (c:ℚ) : ℚ[X]) = 0 := by
        apply hlow _ hrroot
        · simpa using e3
        · have : (C (a:ℚ) * X ^ 2 + C (c:ℚ) : ℚ[X]).natDegree ≤ 2 := by
            compute_degree
          omega
      have ha0 : (a:ℚ) = 0 := by
        have := congrArg (fun p : ℚ[X] => p.coeff 2) p1
        simpa only [coeff_add, coeff_C_mul_X_pow, coeff_C, coeff_zero, if_true,
          OfNat.ofNat_ne_zero, if_false, add_zero] using this
      have hc0 : (c:ℚ) = 0 := by
        have := congrArg (fun p : ℚ[X] => p.eval 0) p1
        simpa using this
      have ha0' : a = 0 := by exact_mod_cast ha0
      have hc0' : c = 0 := by exact_mod_cast hc0
      have e4 : (r:ℂ) ^ 2 + (b:ℂ) = 0 := by
        have : (r:ℂ) * ((r:ℂ) ^ 2 + (b:ℂ)) = 0 := by
          rw [ha0', hc0'] at e1
          push_cast at e1
          linear_combination e1
        exact (mul_eq_zero.mp this).resolve_left hr0
      have p2 : (X ^ 2 + C (b:ℚ) : ℚ[X]) = 0 := by
        apply hlow _ hrroot
        · simpa using e4
        · have : (X ^ 2 + C (b:ℚ) : ℚ[X]).natDegree ≤ 2 := by
            compute_degree
          omega
      have hm2 : (X ^ 2 + C (b:ℚ) : ℚ[X]).Monic := monic_X_pow_add_C _ (by norm_num)
      exact hm2.ne_zero p2
    · set t : ℂ := (starRingEnd ℂ) s with ht
      have e1 := hrroot
      have e2 := hsroot
      rw [hev] at e1 e2
      have e3 : t ^ 3 + (a:ℂ) * t ^ 2 + (b:ℂ) * t + (c:ℂ) = 0 := by
        have := congrArg (starRingEnd ℂ) e2
        simpa only [map_add, map_mul, map_pow, map_intCast, map_zero, ← ht] using this
      have htim : t.im = -s.im := by rw [ht, Complex.conj_im]
      have htr : t - (r:ℂ) ≠ 0 := by
        intro h
        have := congrArg Complex.im h
        rw [Complex.sub_im, htim, Complex.ofReal_im, Complex.zero_im] at this
        exact him (by linarith)
      have hsr' : s - (r:ℂ) ≠ 0 := sub_ne_zero.mpr hsne
      have hst : s - t ≠ 0 := by
        intro h
        have := congrArg Complex.im h
        rw [Complex.sub_im, htim, Complex.zero_im] at this
        exact him (by linarith)
      have q1 : s ^ 2 + s * r + (r:ℂ) ^ 2 + (a:ℂ) * (s + r) + (b:ℂ) = 0 := by
        have : (s - (r:ℂ)) * (s ^ 2 + s * r + (r:ℂ) ^ 2 + (a:ℂ) * (s + r) + (b:ℂ)) = 0 := by
          linear_combination e2 - e1
        exact (mul_eq_zero.mp this).resolve_left hsr'
      have q2 : t ^ 2 + t * r + (r:ℂ) ^ 2 + (a:ℂ) * (t + r) + (b:ℂ) = 0 := by
        have : (t - (r:ℂ)) * (t ^ 2 + t * r + (r:ℂ) ^ 2 + (a:ℂ) * (t + r) + (b:ℂ)) = 0 := by
          linear_combination e3 - e1
        exact (mul_eq_zero.mp this).resolve_left htr
      have q3 : s + t + r + (a:ℂ) = 0 := by
        have : (s - t) * (s + t + r + (a:ℂ)) = 0 := by
          linear_combination q1 - q2
        exact (mul_eq_zero.mp this).resolve_left hst
      have hprod : s * t = (r:ℂ) ^ 2 := by
        rw [ht, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
        push_cast
        ring
      have hcube : (r:ℂ) ^ 3 + (c:ℂ) = 0 := by
        have hA : (a:ℂ) = -(s + t + r) := by linear_combination q3
        have hB : (b:ℂ) = r * s + r * t + s * t := by
          rw [hA] at q1
          linear_combination q1
        rw [hA, hB] at e1
        linear_combination e1 - (r:ℂ) * hprod
      refine ⟨c, ?_⟩
      have hmonic : (X ^ 3 + C (c:ℚ) : ℚ[X]).Monic := monic_X_pow_add_C _ (by norm_num)
      have hdvd : g ∣ (X ^ 3 + C (c:ℚ) : ℚ[X]) := by
        rw [hmin _ hrroot]
        apply minpoly.dvd
        simpa using hcube
      have heq : (X ^ 3 + C (c:ℚ) : ℚ[X]) = g :=
        eq_of_monic_of_dvd_of_natDegree_le hgm hmonic hdvd
          (by rw [natDegree_X_pow_add_C, hgd])
      apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
      rw [← hg, ← heq]
      simp
  · rintro ⟨k, hk⟩
    have hk0 : k ≠ 0 := by
      intro h
      have h0 : aeval (0:ℂ) f = 0 := by
        rw [hk, h]; simp
      have := hlow 0 h0 X (by simp) (by rw [natDegree_X]; omega)
      exact X_ne_zero this
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-(k:ℂ)) (n := 3) (by norm_num)
    have hz0 : z ≠ 0 := by
      intro h
      rw [h] at hz
      have : (k:ℂ) = 0 := by linear_combination hz
      exact hk0 (by exact_mod_cast this)
    obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω 3 :=
      ⟨_, Complex.isPrimitiveRoot_exp 3 (by norm_num)⟩
    have hω3 : ω ^ 3 = 1 := hω.pow_eq_one
    have hω1 : ω ≠ 1 := hω.ne_one (by norm_num)
    refine ⟨z * ω, z, ?_, ?_, ?_, ?_⟩
    · intro h
      apply hω1
      exact mul_left_cancel₀ hz0 (by rw [h, mul_one])
    · rw [hk]
      simp [mul_pow, hω3, hz]
    · rw [hk]
      simp [hz]
    · rw [mul_div_cancel_left₀ ω hz0]
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, hω3⟩
