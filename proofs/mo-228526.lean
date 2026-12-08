import OMAStatements.S_mo_228526
import Mathlib

open OMA.S_mo_228526

lemma mo228526_lift {G E : Type} [Group G] [Group E]
    (ι : Circle →* E) (s : G → E) (θ : G → G → Circle)
    (hθ : ∀ g h, s g * s h = ι (θ g h) * s (g * h)) :
    ∀ (l : List G) (P : G),
      s P * (l.map s).prod = ι (loopInt θ P l) * s (P * l.prod) := by
  intro l
  induction l with
  | nil =>
    intro P
    simp [loopInt]
  | cons g l ih =>
    intro P
    simp only [List.map_cons, List.prod_cons, loopInt, map_mul]
    rw [← mul_assoc, hθ, mul_assoc, ih (P * g), ← mul_assoc, mul_assoc P g]

lemma mo228526_gauge {G : Type} [Group G] (θ : G → G → Circle) (ρ : G → Circle) :
    ∀ (l : List G) (P : G),
      loopInt (OMA.S_mo_228526.gauge θ ρ) P l
        = loopInt θ P l * (l.map ρ).prod * ρ P * (ρ (P * l.prod))⁻¹ := by
  intro l
  induction l with
  | nil =>
    intro P
    simp [loopInt]
  | cons g l ih =>
    intro P
    simp only [List.map_cons, List.prod_cons, loopInt]
    rw [ih (P * g), mul_assoc P g]
    unfold OMA.S_mo_228526.gauge
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel

lemma mo228526_gauge_loop {G : Type} [Group G] (θ : G → G → Circle) (ρ : G → Circle)
    (l : List G) (hl : l.prod = 1) :
    loopInt (OMA.S_mo_228526.gauge θ ρ) 1 l = loopInt θ 1 l * (l.map ρ).prod := by
  rw [mo228526_gauge θ ρ l 1, hl, mul_one, mul_inv_cancel_right]

theorem OMA.solution : type_of% @OMA.S_mo_228526.main := by
  intro G E _ _ π _hπ ι _hι _hker hcent s _hs θ hθ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl
    have h := mo228526_lift ι s θ hθ l 1
    rw [hl, mul_one, hcent] at h
    exact mul_left_cancel h
  · intro g h hgh
    have h1 : s g * s h * (s g)⁻¹ * (s h)⁻¹ = (s g * s h) * (s h * s g)⁻¹ := by
      rw [mul_inv_rev]
      simp only [mul_assoc]
    rw [h1, hθ g h, hθ h g, ← hgh, mul_inv_rev, map_mul, map_inv]
    simp only [mul_assoc, mul_inv_cancel_left]
  · intro ρ
    refine ⟨?_, ?_⟩
    · intro g h
      have h1 : (ι (ρ g) * s g) * (ι (ρ h) * s h)
          = ι (ρ g * ρ h * θ g h) * s (g * h) := by
        have h2 : s g * (ι (ρ h) * s h) = ι (ρ h) * (s g * s h) := by
          rw [← mul_assoc, ← hcent (ρ h) (s g), mul_assoc]
        rw [mul_assoc, h2, hθ g h, map_mul, map_mul]
        simp only [mul_assoc]
      have h3 : OMA.S_mo_228526.gauge θ ρ g h * ρ (g * h) = ρ g * ρ h * θ g h := by
        unfold OMA.S_mo_228526.gauge
        rw [inv_mul_cancel_right]
        ac_rfl
      rw [h1, ← mul_assoc, ← map_mul, h3]
    · intro l hl
      exact mo228526_gauge_loop θ ρ l hl
  · intro g h hgh
    refine ⟨fun _ => Circle.exp (Real.pi / 4), ?_⟩
    have hl : [g, h, g⁻¹, h⁻¹].prod = 1 := by
      simp only [List.prod_cons, List.prod_nil, mul_one]
      rw [← mul_assoc, hgh, mul_assoc, mul_inv_cancel_left, mul_inv_cancel]
    rw [mo228526_gauge_loop θ _ _ hl]
    intro hc
    have h4 := mul_left_cancel (hc.trans (mul_one _).symm)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h4
    rw [← Circle.exp_add, ← Circle.exp_add, ← Circle.exp_add] at h4
    have h5 : Real.pi / 4 + (Real.pi / 4 + (Real.pi / 4 + Real.pi / 4)) = Real.pi := by ring
    rw [h5] at h4
    have h6 := congrArg (fun z : Circle => (z : ℂ)) h4
    simp only [Circle.coe_exp, Circle.coe_one, Complex.exp_pi_mul_I] at h6
    norm_num at h6
