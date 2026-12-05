import OMAStatements.S_mo_298284
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_298284.main := by
  intro c f d hc hf
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ => c ^ s) (Real.log c) 0 := by
      have hfun : (fun s : ℝ => c ^ s) = fun s => Real.exp (Real.log c * s) := by
        funext s
        rw [Real.rpow_def_of_pos hc]
      rw [hfun]
      have := ((hasDerivAt_id (0:ℝ)).const_mul (Real.log c)).exp
      simpa using this
    have h2 := hf.mul h1
    have e : d * (c:ℝ) ^ (0:ℝ) + f 0 * Real.log c = d + f 0 * Real.log c := by
      rw [Real.rpow_zero, mul_one]
    exact h2.congr_deriv e
  · intro hc1 hf0 heq
    have hlog : Real.log c = 0 := by
      have hm : f 0 * Real.log c = 0 := by linarith
      rcases mul_eq_zero.mp hm with h | h
      · exact absurd h hf0
      · exact h
    apply hc1
    have := Real.exp_log hc
    rw [hlog, Real.exp_zero] at this
    linarith
