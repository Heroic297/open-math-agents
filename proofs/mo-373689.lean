import OMAStatements.S_mo_373689
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_373689.main := by
  intro ℓ hℓ f hf hper x
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hfc : Continuous f := hdiff.continuous
  have hdc : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hℓ' : ℓ ≠ 0 := hℓ.ne'
  -- periodicity of the derivative
  have hperd : Function.Periodic (deriv f) ℓ := by
    intro t
    have h1 : HasDerivAt (fun s => f (s + ℓ)) (deriv f (t + ℓ)) t :=
      (hdiff (t + ℓ)).hasDerivAt.comp_add_const t ℓ
    have hfe : (fun s => f (s + ℓ)) = f := funext fun s => hper s
    rw [hfe] at h1
    exact ((hdiff t).hasDerivAt.unique h1).symm
  -- periodicity of the integrand g = f^2 + f'^2
  have hgp : Function.Periodic (fun s => f s ^ 2 + deriv f s ^ 2) ℓ := by
    intro t
    show f (t + ℓ) ^ 2 + deriv f (t + ℓ) ^ 2 = f t ^ 2 + deriv f t ^ 2
    rw [hper t, hperd t]
  have hgnn : ∀ s, 0 ≤ f s ^ 2 + deriv f s ^ 2 := fun s => by positivity
  have hcg : Continuous (fun s => f s ^ 2 + deriv f s ^ 2) := by fun_prop
  have hcF : Continuous (fun s => f s ^ 2) := by fun_prop
  have hcD : Continuous (fun s => deriv f s * f s + f s * deriv f s) := by fun_prop
  -- pointwise key estimate: f a^2 ≤ f t^2 + ∫_a^t g
  have key : ∀ a t : ℝ, a ≤ t →
      f a ^ 2 ≤ f t ^ 2 + ∫ s in a..t, (f s ^ 2 + deriv f s ^ 2) := by
    intro a t hat
    have hderiv : ∀ s ∈ Set.uIcc a t,
        HasDerivAt (fun y => f y * f y) (deriv f s * f s + f s * deriv f s) s :=
      fun s _ => (hdiff s).hasDerivAt.mul (hdiff s).hasDerivAt
    have hftc : ∫ s in a..t, (deriv f s * f s + f s * deriv f s)
        = f t * f t - f a * f a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcD.intervalIntegrable a t)
    have hmono : ∫ s in a..t, -(deriv f s * f s + f s * deriv f s)
        ≤ ∫ s in a..t, (f s ^ 2 + deriv f s ^ 2) :=
      intervalIntegral.integral_mono_on hat (hcD.neg.intervalIntegrable a t)
        (hcg.intervalIntegrable a t)
        (fun s _ => by nlinarith [sq_nonneg (f s + deriv f s)])
    rw [intervalIntegral.integral_neg, hftc] at hmono
    nlinarith [hmono]
  -- integral over one period is nonnegative
  have hEnn : 0 ≤ ∫ s in (0:ℝ)..ℓ, (f s ^ 2 + deriv f s ^ 2) :=
    intervalIntegral.integral_nonneg hℓ.le (fun s _ => hgnn s)
  -- shift invariance
  have hE : ∫ s in x..x+ℓ, (f s ^ 2 + deriv f s ^ 2)
      = ∫ s in (0:ℝ)..ℓ, (f s ^ 2 + deriv f s ^ 2) := by
    have h := hgp.intervalIntegral_add_eq x 0
    rw [zero_add] at h
    exact h
  -- pointwise bound on [x, x+ℓ]
  have hpt : ∀ t ∈ Set.Icc x (x + ℓ),
      f x ^ 2 ≤ f t ^ 2 + ∫ s in (0:ℝ)..ℓ, (f s ^ 2 + deriv f s ^ 2) := by
    intro t ht
    have h1 := key x t ht.1
    have hsplit : (∫ s in x..t, (f s ^ 2 + deriv f s ^ 2))
        + (∫ s in t..(x + ℓ), (f s ^ 2 + deriv f s ^ 2))
        = ∫ s in x..(x + ℓ), (f s ^ 2 + deriv f s ^ 2) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcg.intervalIntegrable x t) (hcg.intervalIntegrable t (x + ℓ))
    have hnn : 0 ≤ ∫ s in t..(x + ℓ), (f s ^ 2 + deriv f s ^ 2) :=
      intervalIntegral.integral_nonneg ht.2 (fun s _ => hgnn s)
    linarith
  have hF2 : ∫ t in x..x+ℓ, f t ^ 2 ≤ ∫ s in (0:ℝ)..ℓ, (f s ^ 2 + deriv f s ^ 2) := by
    rw [← hE]
    exact intervalIntegral.integral_mono_on (by linarith)
      (hcF.intervalIntegrable _ _) (hcg.intervalIntegrable _ _)
      (fun t _ => by nlinarith [sq_nonneg (deriv f t)])
  -- integrate the pointwise bound over [x, x+ℓ]
  have hmain : ∫ t in x..x+ℓ, f x ^ 2 ≤
      ∫ t in x..x+ℓ, (f t ^ 2 + ∫ s in (0:ℝ)..ℓ, (f s ^ 2 + deriv f s ^ 2)) :=
    intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop) hpt
  have hsum : ∫ t in x..x+ℓ, (f t ^ 2 + ∫ s in (0:ℝ)..ℓ, (f s ^ 2 + deriv f s ^ 2))
      = (∫ t in x..x+ℓ, f t ^ 2)
        + ∫ t in x..x+ℓ, (∫ s in (0:ℝ)..ℓ, (f s ^ 2 + deriv f s ^ 2)) :=
    intervalIntegral.integral_add (hcF.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
  simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
    at hmain hsum
  -- algebra
  have hq : 0 ≤ (ℓ ^ 2 / 2 - ℓ + 1) * (∫ s in (0:ℝ)..ℓ, (f s ^ 2 + deriv f s ^ 2)) :=
    mul_nonneg (by nlinarith [sq_nonneg (ℓ - 1)]) hEnn
  have h2 : ℓ * (2 / ℓ) = 2 := by field_simp
  have hrhs : ℓ * ((ℓ / 2 + 2 / ℓ) * (∫ s in (0:ℝ)..ℓ, (f s ^ 2 + deriv f s ^ 2)))
      = (ℓ ^ 2 / 2 + 2) * (∫ s in (0:ℝ)..ℓ, (f s ^ 2 + deriv f s ^ 2)) := by
    linear_combination (∫ s in (0:ℝ)..ℓ, (f s ^ 2 + deriv f s ^ 2)) * h2
  have hfin : ℓ * f x ^ 2 ≤
      ℓ * ((ℓ / 2 + 2 / ℓ) * (∫ s in (0:ℝ)..ℓ, (f s ^ 2 + deriv f s ^ 2))) := by
    rw [hrhs]
    linarith
  exact le_of_mul_le_mul_left hfin hℓ
