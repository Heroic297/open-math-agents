import OMAStatements.S_mo_405753
import Mathlib

open OMA.S_mo_405753

theorem OMA.solution : type_of% @OMA.S_mo_405753.main := by
  intro n N hn ρ v hv
  have hQ : ∀ x : Fin n → ℝ, Q n x = ∑ i, x i * x i := by
    intro x
    simp [Q, QuadraticMap.weightedSumSquares_apply]
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    simp [i0, i1, Fin.ext_iff]
  have hab : ∃ a b : ℝ, v i0 * a + v i1 * b = 0 ∧ 0 < a * a + b * b := by
    by_cases h : v i0 = 0
    · refine ⟨1, 0, ?_, ?_⟩
      · simp [h]
      · norm_num
    · refine ⟨v i1, -v i0, by ring, ?_⟩
      have h1 : 0 < v i0 * v i0 := mul_self_pos.mpr h
      nlinarith [mul_self_nonneg (v i1)]
  obtain ⟨a, b, horth, hpos⟩ := hab
  let w : Fin n → ℝ := Pi.single i0 a + Pi.single i1 b
  have hw0 : w i0 = a := by simp [w, h01]
  have hw1 : w i1 = b := by simp [w, h01.symm]
  have hwz : ∀ i, i ≠ i0 ∧ i ≠ i1 → w i = 0 := by
    intro i hi
    simp [w, hi.1, hi.2]
  have hvw : ∑ i, v i * w i = 0 := by
    rw [Fintype.sum_eq_add i0 i1 h01 (fun i hi => by rw [hwz i hi, mul_zero]), hw0, hw1]
    exact horth
  have hww : ∑ i, w i * w i = a * a + b * b := by
    rw [Fintype.sum_eq_add i0 i1 h01 (fun i hi => by rw [hwz i hi, mul_zero]), hw0, hw1]
  have hQv : Q n v = 1 := by
    rw [hQ, ← hv]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hQw : Q n w = a * a + b * b := by
    rw [hQ, hww]
  have hpolar : QuadraticMap.polar (Q n) v w = 0 := by
    have h2 : Q n (v + w) = Q n v + Q n w + 2 * ∑ i, v i * w i := by
      rw [hQ, hQ, hQ, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Pi.add_apply]
      ring
    unfold QuadraticMap.polar
    rw [h2, hvw]
    ring
  set A := ρ (CliffordAlgebra.ι (Q n) v) with hAdef
  set B := ρ (CliffordAlgebra.ι (Q n) w) with hBdef
  have hA : A * A = 1 := by
    rw [hAdef, ← map_mul, CliffordAlgebra.ι_sq_scalar, hQv, map_one, map_one]
  have hB : B * B = (a * a + b * b) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [hBdef, ← map_mul, CliffordAlgebra.ι_sq_scalar, hQw, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one]
  have hanti : B * A = -(A * B) := by
    have h := congrArg ρ (CliffordAlgebra.ι_mul_ι_add_swap (Q := Q n) v w)
    rw [hpolar, map_zero, map_zero, map_add, map_mul, map_mul, ← hAdef, ← hBdef] at h
    exact eq_neg_of_add_eq_zero_right h
  have htr : Matrix.trace A = 0 := by
    have h1 : Matrix.trace (B * A * B) = (a * a + b * b) • Matrix.trace A := by
      rw [Matrix.trace_mul_cycle, hB, smul_mul_assoc, one_mul, Matrix.trace_smul]
    have h2 : Matrix.trace (B * A * B) = -((a * a + b * b) • Matrix.trace A) := by
      rw [hanti, neg_mul, mul_assoc, hB, mul_smul_comm, mul_one, Matrix.trace_neg,
        Matrix.trace_smul]
    have h3 := h1.symm.trans h2
    rw [Complex.real_smul] at h3
    have h4 : ((a * a + b * b : ℝ) : ℂ) * Matrix.trace A = 0 := by
      linear_combination (1/2 : ℂ) * h3
    have h5 : ((a * a + b * b : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hpos.ne'
    exact (mul_eq_zero.mp h4).resolve_left h5
  set P : Matrix (Fin N) (Fin N) ℂ := (1/2 : ℂ) • (1 + A) with hPdef
  have hAP : (A - 1) * P = 0 := by
    have : (A - 1) * (1 + A) = 0 := by
      rw [sub_mul, mul_add, mul_one, one_mul, hA]
      abel
    rw [hPdef, mul_smul_comm, this, smul_zero]
  have hproj : LinearMap.IsProj (LinearMap.ker (Matrix.toLin' (A - 1))) (Matrix.toLin' P) := by
    constructor
    · intro x
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
        hAP, Matrix.zero_mulVec]
    · intro x hx
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
        sub_eq_zero] at hx
      rw [Matrix.toLin'_apply, hPdef, Matrix.smul_mulVec, Matrix.add_mulVec,
        Matrix.one_mulVec, hx, ← two_smul ℂ x, smul_smul]
      norm_num
  have h := hproj.trace
  rw [Matrix.trace_toLin'_eq, hPdef, Matrix.trace_smul, Matrix.trace_add, htr,
    Matrix.trace_one, add_zero, Fintype.card_fin, smul_eq_mul] at h
  have h' : ((2 * Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (A - 1))) : ℕ) : ℂ)
      = (N : ℂ) := by
    push_cast
    rw [← h]
    ring
  exact_mod_cast h'
