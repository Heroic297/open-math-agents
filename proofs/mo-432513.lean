import OMAStatements.S_mo_432513
import Mathlib

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_432513.main := by
  intro Ω _ μ _ M X hind hmeasX hid times b
  have hE : MeasurableSet {x : ℕ → ℝ | ∀ t ∈ times, b t < x t} := by
    have h : {x : ℕ → ℝ | ∀ t ∈ times, b t < x t}
        = ⋂ t ∈ times, (fun x : ℕ → ℝ => x t) ⁻¹' Set.Ioi (b t) := by
      ext x
      simp
    rw [h]
    exact Finset.measurableSet_biInter times
      (fun t _ => (measurable_pi_apply t) measurableSet_Ioi)
  have hset : {ω | ∀ t ∈ times,
      b t < Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (M + 1) => X i ω t)}
      = ⋂ i ∈ (Finset.univ : Finset (Fin (M + 1))),
          X i ⁻¹' {x : ℕ → ℝ | ∀ t ∈ times, b t < x t} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Finset.mem_univ,
      forall_const, true_implies]
    constructor
    · intro h i t ht
      exact lt_of_lt_of_le (h t ht) (Finset.inf'_le _ (Finset.mem_univ i))
    · intro h t ht
      rw [Finset.lt_inf'_iff]
      intro i _
      exact h i t ht
  have key : μ (⋂ i ∈ (Finset.univ : Finset (Fin (M + 1))),
      X i ⁻¹' {x : ℕ → ℝ | ∀ t ∈ times, b t < x t})
      = ∏ i ∈ (Finset.univ : Finset (Fin (M + 1))),
          μ (X i ⁻¹' {x : ℕ → ℝ | ∀ t ∈ times, b t < x t}) :=
    hind.measure_inter_preimage_eq_mul _ (fun _ _ => hE)
  have hpre : ∀ i : Fin (M + 1),
      μ (X i ⁻¹' {x : ℕ → ℝ | ∀ t ∈ times, b t < x t})
        = μ {ω | ∀ t ∈ times, b t < X 0 ω t} := by
    intro i
    have h1 : Measure.map (X i) μ {x : ℕ → ℝ | ∀ t ∈ times, b t < x t}
        = μ (X i ⁻¹' {x : ℕ → ℝ | ∀ t ∈ times, b t < x t}) :=
      Measure.map_apply (hmeasX i) hE
    have h2 : Measure.map (X 0) μ {x : ℕ → ℝ | ∀ t ∈ times, b t < x t}
        = μ (X 0 ⁻¹' {x : ℕ → ℝ | ∀ t ∈ times, b t < x t}) :=
      Measure.map_apply (hmeasX 0) hE
    rw [hid i] at h1
    exact h1.symm.trans h2
  rw [hset, key, Finset.prod_congr rfl (fun i _ => hpre i), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
