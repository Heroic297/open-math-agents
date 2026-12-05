import OMAStatements.S_mo_76136
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_76136.main := by
  intro ω
  have h := integral_cexp_quadratic (b := (-1:ℂ)) (c := Complex.I * (ω:ℂ)) (d := (0:ℂ)) (by norm_num)
  have hint : ∀ t : ℝ,
      Complex.exp (Complex.I*(ω:ℂ)*t) * Complex.exp (-(1:ℂ)*t^2) =
        Complex.exp ((-1:ℂ) * (t:ℂ)^2 + Complex.I*(ω:ℂ)*(t:ℂ) + 0) := by
    intro t
    rw [← Complex.exp_add]
    congr 1
    ring
  have hI : (Complex.I * (ω:ℂ))^2 = -(ω:ℂ)^2 := by
    rw [mul_pow, Complex.I_sq]
    ring
  simp only [hint]
  rw [h]
  congr 1
  · congr 1
    ring
  · congr 1
    rw [hI]
    ring
