import OMAStatements.S_arxiv_2306_10633
import Mathlib

open Real OMA.S_arxiv_2306_10633

lemma oma_deriv (s : ℝ) : HasDerivAt F (arctan s / (1 + s ^ 2) ^ ((3 : ℝ) / 2)) s := by
  have hpos : (0:ℝ) < 1 + s ^ 2 := by positivity
  have hq : √(1 + s ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq : √(1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt hpos.le
  have hN : HasDerivAt (fun x : ℝ => 1 + x * arctan x)
      (1 * arctan s + s * (1 / (1 + s ^ 2))) s :=
    ((hasDerivAt_id s).mul (Real.hasDerivAt_arctan s)).const_add 1
  have hin : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).const_add 1
  have hD : HasDerivAt (fun x : ℝ => √(1 + x ^ 2)) (2 * s / (2 * √(1 + s ^ 2))) s :=
    hin.sqrt hpos.ne'
  have h := hN.div hD hq
  have hr : (1 + s ^ 2) ^ ((3 : ℝ) / 2) = (1 + s ^ 2) * √(1 + s ^ 2) := by
    rw [show ((3:ℝ)/2) = 1 + 1/2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have e : arctan s / (1 + s ^ 2) ^ ((3 : ℝ) / 2) =
      ((1 * arctan s + s * (1 / (1 + s ^ 2))) * √(1 + s ^ 2)
        - (1 + s * arctan s) * (2 * s / (2 * √(1 + s ^ 2)))) / √(1 + s ^ 2) ^ 2 := by
    rw [hr]
    have h1 : (1 + s ^ 2) ≠ 0 := hpos.ne'
    generalize hw : √(1 + s ^ 2) = w at hq hsq ⊢
    rw [← hsq]
    have h2 : s * (1 / w ^ 2) * w = s / w := by
      field_simp
    have h3 : (1 * arctan s + s * (1 / w ^ 2)) * w
        - (1 + s * arctan s) * (2 * s / (2 * w)) = arctan s * (w ^ 2 - s ^ 2) / w := by
      field_simp
      ring
    have h4 : w ^ 2 - s ^ 2 = 1 := by rw [hsq]; ring
    rw [h3, h4]
    field_simp
  rw [e]
  exact h

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_10633.main := by
  have hd := oma_deriv
  have hcont : Continuous F :=
    continuous_iff_continuousAt.2 fun s => (hd s).continuousAt
  have hanti : StrictAntiOn F (Set.Iic 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Iic 0) hcont.continuousOn
    intro x hx
    rw [interior_Iic] at hx
    have hx' : x < 0 := hx
    rw [(hd x).deriv]
    have h1 : arctan x < 0 := by
      have := Real.arctan_strictMono hx'
      rwa [Real.arctan_zero] at this
    exact div_neg_of_neg_of_pos h1 (Real.rpow_pos_of_pos (by positivity) _)
  have hmono : StrictMonoOn F (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn
    intro x hx
    rw [interior_Ici] at hx
    have hx' : 0 < x := hx
    rw [(hd x).deriv]
    have h1 : 0 < arctan x := by
      have := Real.arctan_strictMono hx'
      rwa [Real.arctan_zero] at this
    exact div_pos h1 (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨hd, hanti, hmono, fun s => ⟨?_, ?_⟩⟩
  · have h0 : F 0 = 1 := by simp [F]
    rw [← h0]
    rcases le_total 0 s with h | h
    · exact hmono.monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h) h
    · exact hanti.antitoneOn (Set.mem_Iic.2 h) (Set.mem_Iic.2 le_rfl) h
  · have hF : F s = cos (arctan s) + arctan s * sin (arctan s) := by
      rw [Real.cos_arctan, Real.sin_arctan]
      unfold F
      ring
    have habs : cos (arctan s) + arctan s * sin (arctan s)
        = cos |arctan s| + |arctan s| * sin |arctan s| := by
      rcases le_total 0 (arctan s) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Real.cos_neg, Real.sin_neg]
        ring
    rw [hF, habs]
    have hlt : |arctan s| < π / 2 :=
      abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan s, Real.arctan_lt_pi_div_two s⟩
    have h0 : 0 ≤ |arctan s| := abs_nonneg _
    generalize |arctan s| = t at hlt h0 ⊢
    have h1 : sin (π / 2 - t) ≤ π / 2 - t := Real.sin_le (by linarith)
    rw [Real.sin_pi_div_two_sub] at h1
    have h2 : sin t ≤ 1 := Real.sin_le_one t
    have h3 : t * sin t ≤ t * 1 := mul_le_mul_of_nonneg_left h2 h0
    linarith
