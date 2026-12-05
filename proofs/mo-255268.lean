import OMAStatements.S_mo_255268
import Mathlib

open Real

theorem OMA.S_mo_255268_integral_cos4 :
    (∫ t in (0 : ℝ)..(2 * π), (cos t)^4) = 3*π/4 := by
  have hfun : (fun t : ℝ => (cos t)^4) = fun t => 3/8 + cos (2*t)/2 + cos (4*t)/8 := by
    funext t
    have h2 : cos (2*t) = 2 * cos t ^ 2 - 1 := cos_two_mul t
    have h4 : cos (4*t) = 2 * cos (2*t) ^ 2 - 1 := by
      rw [show 4*t = 2*(2*t) by ring]
      exact cos_two_mul (2*t)
    rw [h4, h2]
    ring
  rw [hfun]
  have hF : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => 3*t/8 + sin (2*t)/4 + sin (4*t)/32)
        (3/8 + cos (2*x)/2 + cos (4*x)/8) x := by
    intro x
    have a1 : HasDerivAt (fun t : ℝ => 3*t/8) (3*1/8) x :=
      ((hasDerivAt_id' x).const_mul (3:ℝ)).div_const 8
    have a2 : HasDerivAt (fun t : ℝ => sin (2*t)/4) (cos (2*x) * (2*1) / 4) x :=
      (((hasDerivAt_id' x).const_mul (2:ℝ)).sin).div_const 4
    have a3 : HasDerivAt (fun t : ℝ => sin (4*t)/32) (cos (4*x) * (4*1) / 32) x :=
      (((hasDerivAt_id' x).const_mul (4:ℝ)).sin).div_const 32
    have h := (a1.add a2).add a3
    refine h.congr_deriv ?_
    ring
  have hc : Continuous (fun t : ℝ => 3/8 + cos (2*t)/2 + cos (4*t)/8) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hc.intervalIntegrable _ _)]
  have s1 : sin (2*(2*π)) = 0 := by
    rw [show 2*(2*π) = ((4:ℕ):ℝ)*π by push_cast; ring]
    exact sin_nat_mul_pi 4
  have s2 : sin (4*(2*π)) = 0 := by
    rw [show 4*(2*π) = ((8:ℕ):ℝ)*π by push_cast; ring]
    exact sin_nat_mul_pi 8
  simp only [s1, s2, mul_zero, sin_zero, zero_div, add_zero, sub_zero]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_255268.main := by
  refine ⟨OMA.S_mo_255268_integral_cos4, ?_⟩
  intro C h
  rw [OMA.S_mo_255268_integral_cos4] at h
  by_contra hc
  push_neg at hc
  have hpos : (0:ℝ) < 3*π/4 := by positivity
  have hlt : C^4 * (3*π/4) < 8/3 * (3*π/4) :=
    mul_lt_mul_of_pos_right hc hpos
  linarith
