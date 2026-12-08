import OMAStatements.S_mo_322561
import Mathlib

open Polynomial in
theorem oma_aux_322561 (A : Matrix (Fin 4) (Fin 4) ℂ) (μ : ℂ)
    (P : Submodule ℂ (Fin 4 → ℂ)) (hP : 2 ≤ Module.finrank ℂ P)
    (hA : ∀ x ∈ P, A.mulVec x = μ • x) :
    ∃ v : Fin 4 → ℂ, v ≠ 0 ∧ ∑ i, v i ^ 4 = 0 ∧ ∃ μ : ℂ, A.mulVec v = μ • v := by
  have hbot : P ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hP
    omega
  obtain ⟨w, hwP, hw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hnle : ¬ P ≤ Submodule.span ℂ {w} := by
    intro h
    have h1 := Submodule.finrank_mono h
    rw [finrank_span_singleton hw] at h1
    omega
  obtain ⟨u, huP, hu⟩ := SetLike.not_le_iff_exists.mp hnle
  by_cases h4 : ∑ i, w i ^ 4 = 0
  · exact ⟨w, hw, h4, μ, hA w hwP⟩
  let p : ℂ[X] := ∑ i, (C (u i) + C (w i) * X) ^ 4
  have hexp : ∀ a b : ℂ, ((C a + C b * X) ^ 4 : ℂ[X]).coeff 4 = b ^ 4 := by
    intro a b
    have e : ((C a + C b * X) ^ 4 : ℂ[X]) =
        C (a ^ 4) + C (4 * a ^ 3 * b) * X + C (6 * a ^ 2 * b ^ 2) * X ^ 2
          + C (4 * a * b ^ 3) * X ^ 3 + C (b ^ 4) * X ^ 4 := by
      simp only [map_mul, map_pow, map_ofNat]
      ring
    rw [e]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
    norm_num
  have hcoeff : p.coeff 4 = ∑ i, w i ^ 4 := by
    simp only [p, finset_sum_coeff, hexp]
  have hdeg : p.degree ≠ 0 := by
    intro h0
    have h5 : ((4 : ℕ) : WithBot ℕ) ≤ p.degree :=
      le_degree_of_ne_zero (by rw [hcoeff]; exact h4)
    rw [h0] at h5
    have h6 : (4 : ℕ) ≤ 0 := by exact_mod_cast h5
    omega
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root p hdeg
  refine ⟨u + t • w, ?_, ?_, μ, hA _ (P.add_mem huP (P.smul_mem t hwP))⟩
  · intro h
    apply hu
    have : u = (-t) • w := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)
  · have h7 : p.eval t = 0 := ht
    simp only [p, eval_finset_sum, eval_pow, eval_add, eval_mul, eval_C, eval_X] at h7
    rw [← h7]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_322561.main := by
  intro A c hc hA
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 2) (by norm_num)
  have hs0 : s ≠ 0 := by
    intro h
    apply hc
    rw [← hs, h]
    ring
  have hAA : ∀ x : Fin 4 → ℂ, A.mulVec (A.mulVec x) = (s * s) • x := by
    intro x
    rw [Matrix.mulVec_mulVec, hA, Matrix.smul_mulVec, Matrix.one_mulVec, ← hs, pow_two]
  have hmem : ∀ (μ : ℂ) (x : Fin 4 → ℂ),
      x ∈ LinearMap.ker (A.mulVecLin - μ • LinearMap.id) ↔ A.mulVec x = μ • x := by
    intro μ x
    simp [LinearMap.mem_ker, sub_eq_zero]
  let P := LinearMap.ker (A.mulVecLin - s • LinearMap.id)
  let Q := LinearMap.ker (A.mulVecLin - (-s) • LinearMap.id)
  have hsup : P ⊔ Q = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h1 : A.mulVec x + s • x ∈ P := by
      refine (hmem s _).mpr ?_
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAA]
      module
    have h2 : A.mulVec x - s • x ∈ Q := by
      refine (hmem (-s) _).mpr ?_
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAA]
      module
    have hx : x = (2 * s)⁻¹ • (A.mulVec x + s • x)
        + (-(2 * s)⁻¹) • (A.mulVec x - s • x) := by
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [hx]
    exact Submodule.add_mem_sup (P.smul_mem _ h1) (Q.smul_mem _ h2)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq P Q
  rw [hsup, finrank_top, Module.finrank_fin_fun] at hdim
  have h : 2 ≤ Module.finrank ℂ P ∨ 2 ≤ Module.finrank ℂ Q := by omega
  rcases h with h | h
  · exact oma_aux_322561 A s P h (fun x hx => (hmem s x).mp hx)
  · exact oma_aux_322561 A (-s) Q h (fun x hx => (hmem (-s) x).mp hx)
