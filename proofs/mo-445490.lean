import OMAStatements.S_mo_445490
import Mathlib

open OMA.S_mo_445490
open Filter Topology

lemma oma_factor (s δ p x : ℝ) (hs : x - s ≠ 0) (hd : x - δ ≠ 0) :
    HasDerivAt (fun x => ((x - s) / (x - δ)) ^ p)
      (((x - s) / (x - δ)) ^ p * (p * ((x - s)⁻¹ - (x - δ)⁻¹))) x := by
  have hq : (x - s) / (x - δ) ≠ 0 := div_ne_zero hs hd
  have h := (((hasDerivAt_id x).sub_const s).div ((hasDerivAt_id x).sub_const δ) hd).rpow_const
    (p := p) (Or.inl hq)
  refine h.congr_deriv ?_
  simp only [id, Pi.div_apply]
  rw [Real.rpow_sub_one hq]
  generalize ((x - s) / (x - δ)) ^ p = P
  field_simp

lemma oma_inv (s p x : ℝ) (hs : x - s ≠ 0) :
    HasDerivAt (fun x => p * (x - s)⁻¹) (p * (-1 / (x - s) ^ 2)) x := by
  have h := (((hasDerivAt_id x).sub_const s).inv hs).const_mul p
  exact h

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_445490.main := by
  intro α β γ δ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ hαβ hβγ hγδ hsum y hy z hz t g a q
  have hd2 : d₂ = 2 - a₁ - a₂ - b₁ - b₂ - c₁ - c₂ - d₁ := by linarith
  have hy1 : Differentiable ℝ y := hy.differentiable (by norm_num)
  have hy2 : Differentiable ℝ (deriv y) := by
    have h2 : ContDiff ℝ (1 + 1) y := by
      rw [one_add_one_eq_two]
      exact hy
    have h3 := (contDiff_succ_iff_deriv.1 h2).2.2
    exact h3.differentiable (by norm_num)
  have nα : ∀ x, δ < x → x - α ≠ 0 := fun x hx => ne_of_gt (by linarith)
  have nβ : ∀ x, δ < x → x - β ≠ 0 := fun x hx => ne_of_gt (by linarith)
  have nγ : ∀ x, δ < x → x - γ ≠ 0 := fun x hx => ne_of_gt (by linarith)
  have nδ : ∀ x, δ < x → x - δ ≠ 0 := fun x hx => ne_of_gt (by linarith)
  have n1 : β - α ≠ 0 := ne_of_gt (by linarith)
  have n2 : α - β ≠ 0 := ne_of_lt (by linarith)
  have n3 : β - δ ≠ 0 := ne_of_lt (by linarith)
  have n4 : α - δ ≠ 0 := ne_of_lt (by linarith)
  have n5 : γ - δ ≠ 0 := ne_of_lt (by linarith)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (β - δ) * (α - δ) / (β - α) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ → ℝ, L = fun x =>
      (a₁ * (x - α)⁻¹ - a₁ * (x - δ)⁻¹) + (b₁ * (x - β)⁻¹ - b₁ * (x - δ)⁻¹)
        + (c₁ * (x - γ)⁻¹ - c₁ * (x - δ)⁻¹) := ⟨_, rfl⟩
  have ht : ∀ x, δ < x → HasDerivAt t (K / (x - δ) ^ 2) x := by
    intro x hx
    have hne := nδ x hx
    have h := (((hasDerivAt_id x).sub_const α).div_const (β - α)).mul
      ((hasDerivAt_const x (β - δ)).div ((hasDerivAt_id x).sub_const δ) hne)
    refine h.congr_deriv ?_
    simp only [id, Pi.div_apply]
    rw [hK]
    field_simp
    ring
  have hg : ∀ x, δ < x → HasDerivAt g (g x * L x) x := by
    intro x hx
    have h := ((oma_factor α δ a₁ x (nα x hx) (nδ x hx)).mul
      (oma_factor β δ b₁ x (nβ x hx) (nδ x hx))).mul
      (oma_factor γ δ c₁ x (nγ x hx) (nδ x hx))
    refine h.congr_deriv ?_
    simp only [hL, g, Pi.mul_apply]
    ring
  have hw : ∀ x, δ < x → HasDerivAt (fun x => g x * y (t x))
      (g x * (L x * y (t x) + K / (x - δ) ^ 2 * deriv y (t x))) x := by
    intro x hx
    have h := (hg x hx).mul ((hy1 (t x)).hasDerivAt.comp x (ht x hx))
    refine h.congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  have hw1 : deriv (fun x => g x * y (t x)) z
      = g z * (L z * y (t z) + K / (z - δ) ^ 2 * deriv y (t z)) := (hw z hz).deriv
  have hev : deriv (fun x => g x * y (t x)) =ᶠ[𝓝 z]
      fun x => g x * (L x * y (t x) + K / (x - δ) ^ 2 * deriv y (t x)) := by
    filter_upwards [Ioi_mem_nhds hz] with x hx
    exact (hw x hx).deriv
  obtain ⟨L', hL'⟩ : ∃ L' : ℝ, L' =
      (a₁ * (-1 / (z - α) ^ 2) - a₁ * (-1 / (z - δ) ^ 2))
        + (b₁ * (-1 / (z - β) ^ 2) - b₁ * (-1 / (z - δ) ^ 2))
        + (c₁ * (-1 / (z - γ) ^ 2) - c₁ * (-1 / (z - δ) ^ 2)) := ⟨_, rfl⟩
  have hLd : HasDerivAt L L' z := by
    rw [hL, hL']
    exact (((oma_inv α a₁ z (nα z hz)).sub (oma_inv δ a₁ z (nδ z hz))).add
      ((oma_inv β b₁ z (nβ z hz)).sub (oma_inv δ b₁ z (nδ z hz)))).add
      ((oma_inv γ c₁ z (nγ z hz)).sub (oma_inv δ c₁ z (nδ z hz)))
  have htd : HasDerivAt (fun x => K / (x - δ) ^ 2) (-2 * K / (z - δ) ^ 3) z := by
    have hne := nδ z hz
    have h := (hasDerivAt_const z K).div (((hasDerivAt_id z).sub_const δ).pow 2)
      (pow_ne_zero 2 hne)
    refine h.congr_deriv ?_
    simp only [id, Pi.pow_apply]
    field_simp
    ring
  have hw2 : deriv (deriv (fun x => g x * y (t x))) z
      = g z * ((L z ^ 2 + L') * y (t z)
          + (2 * L z * (K / (z - δ) ^ 2) + (-2 * K / (z - δ) ^ 3)) * deriv y (t z)
          + (K / (z - δ) ^ 2) ^ 2 * deriv (deriv y) (t z)) := by
    rw [hev.deriv_eq]
    have hY := (hy1 (t z)).hasDerivAt.comp z (ht z hz)
    have hY' := (hy2 (t z)).hasDerivAt.comp z (ht z hz)
    have h := (hg z hz).mul ((hLd.mul hY).add (htd.mul hY'))
    refine (HasDerivAt.deriv (h.congr_of_eventuallyEq (EventuallyEq.of_eq rfl))).trans ?_
    simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply]
    ring
  have htz : deriv t z = K / (z - δ) ^ 2 := (ht z hz).deriv
  have e0 : t z = (z - α) * (β - δ) / ((β - α) * (z - δ)) := by
    have := nδ z hz
    simp only [t]
    field_simp
  have e1 : t z - 1 = (z - β) * (α - δ) / ((β - α) * (z - δ)) := by
    have := nδ z hz
    rw [e0]
    field_simp
    ring
  have e2 : t z - a = (β - δ) * (α - δ) * (z - γ) / ((β - α) * (z - δ) * (γ - δ)) := by
    have := nδ z hz
    simp only [a, t]
    field_simp
    ring
  have h1 : 2 * L z * (K / (z - δ) ^ 2) + (-2 * K / (z - δ) ^ 3)
      + ((1 - a₁ - a₂) / (z - α) + (1 - b₁ - b₂) / (z - β) + (1 - c₁ - c₂) / (z - γ)
        + (1 - d₁ - d₂) / (z - δ)) * (K / (z - δ) ^ 2)
      = (K / (z - δ) ^ 2) ^ 2 *
        ((1 + a₁ - a₂) / t z + (1 + b₁ - b₂) / (t z - 1) + (1 + c₁ - c₂) / (t z - a)) := by
    have m1 := nα z hz
    have m2 := nβ z hz
    have m3 := nγ z hz
    have m4 := nδ z hz
    rw [e1, e2, e0, hK, hd2]
    simp only [hL]
    field_simp
    ring
  have h0 : L z ^ 2 + L'
      + ((1 - a₁ - a₂) / (z - α) + (1 - b₁ - b₂) / (z - β) + (1 - c₁ - c₂) / (z - γ)
        + (1 - d₁ - d₂) / (z - δ)) * L z
      + ((a₁ * a₂ * ((α - β) * (α - γ) * (α - δ)) / (z - α)
        + b₁ * b₂ * ((β - α) * (β - γ) * (β - δ)) / (z - β)
        + c₁ * c₂ * ((γ - α) * (γ - β) * (γ - δ)) / (z - γ)
        + d₁ * d₂ * ((δ - α) * (δ - β) * (δ - γ)) / (z - δ))
        / ((z - α) * (z - β) * (z - γ) * (z - δ)))
      = (K / (z - δ) ^ 2) ^ 2 *
        (((a₁ + b₁ + c₁ + d₁) * (a₁ + b₁ + c₁ + d₂) * t z - q)
          / (t z * (t z - 1) * (t z - a))) := by
    have m1 := nα z hz
    have m2 := nβ z hz
    have m3 := nγ z hz
    have m4 := nδ z hz
    rw [e1, e2, e0, hK, hL']
    simp only [hL, q]
    rw [hd2, show α - β = -(β - α) by ring]
    field_simp
    ring
  unfold fuchsOp heunOp
  rw [hw2, hw1, htz]
  linear_combination (g z * deriv y (t z)) * h1 + (g z * y (t z)) * h0
