import OMAStatements.S_mo_337233
import Mathlib

open Matrix

noncomputable section

local instance omaLieRing : LieRing (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :=
  OMA.S_mo_337233.instMatLieRing 2

def omaM (a b c : ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks
    !![-a, b/3; 3*c, a]
    !![-2*a/9, -c/3; -c/3, -2*b]
    !![-36*a, -6*b; -6*b, -2*c]
    !![a, -3*c; -b/3, -a]

def omaU0 : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![1/3, 0] ![-6, 0]
def omaU1 : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![0, 1] ![0, 0]
def omaU2 : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![0, 0] ![0, -1]
def omaU3 : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![1/3, 0] ![3, 0]

lemma omaM_add (a b c d e f : ℂ) :
    omaM a b c + omaM d e f = omaM (a+d) (b+e) (c+f) := by
  ext (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;> simp [omaM] <;> ring

lemma omaM_zero : omaM 0 0 0 = 0 := by
  ext (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;> simp [omaM]

lemma omaM_smul (t a b c : ℂ) : t • omaM a b c = omaM (t*a) (t*b) (t*c) := by
  ext (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;> simp [omaM] <;> ring

lemma omaM_bracket (a b c d e f : ℂ) :
    omaM a b c * omaM d e f - omaM d e f * omaM a b c
      = omaM (b*f - c*e) (2*(a*e - b*d)) (-2*(a*f - c*d)) := by
  ext (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;>
    simp [omaM, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

lemma omaM_sp (a b c : ℂ) :
    (omaM a b c).transpose * Matrix.J (Fin 2) ℂ = Matrix.J (Fin 2) ℂ * (-(omaM a b c)) := by
  ext (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;>
    simp [omaM, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.one_apply] <;> ring

lemma omaM_mem_sp (a b c : ℂ) : omaM a b c ∈ LieAlgebra.Symplectic.sp (Fin 2) ℂ := by
  unfold LieAlgebra.Symplectic.sp
  rw [mem_skewAdjointMatricesLieSubalgebra]
  simp only [mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  first
    | exact omaM_sp a b c
    | simpa using omaM_sp a b c

lemma omaM_trace (a b c : ℂ) :
    Matrix.trace (OMA.S_mo_337233.centerGen 2 * omaM a b c) = 0 := by
  simp [OMA.S_mo_337233.centerGen, omaM, Matrix.trace, Matrix.mul_apply,
    Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply]

lemma omaE (c0 c1 c2 c3 : ℂ) :
    (omaM 0 1 0).mulVec (c0 • omaU0 + c1 • omaU1 + c2 • omaU2 + c3 • omaU3)
      = c1 • omaU0 + (2*c2) • omaU1 + (3*c3) • omaU2 := by
  ext (i|i) <;> fin_cases i <;>
    simp [omaM, omaU0, omaU1, omaU2, omaU3, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

lemma omaF0 : (omaM 0 0 1).mulVec omaU0 = (3:ℂ) • omaU1 := by
  ext (i|i) <;> fin_cases i <;>
    simp [omaM, omaU0, omaU1, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

lemma omaF1 : (omaM 0 0 1).mulVec omaU1 = (2:ℂ) • omaU2 := by
  ext (i|i) <;> fin_cases i <;>
    simp [omaM, omaU1, omaU2, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

lemma omaF2 : (omaM 0 0 1).mulVec omaU2 = omaU3 := by
  ext (i|i) <;> fin_cases i <;>
    simp [omaM, omaU2, omaU3, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

lemma omaDecomp (w : Fin 2 ⊕ Fin 2 → ℂ) :
    ∃ c0 c1 c2 c3 : ℂ, w = c0 • omaU0 + c1 • omaU1 + c2 • omaU2 + c3 • omaU3 := by
  refine ⟨w (Sum.inl 0) - w (Sum.inr 0) / 9, w (Sum.inl 1), -w (Sum.inr 1),
    2 * w (Sum.inl 0) + w (Sum.inr 0) / 9, ?_⟩
  ext (i|i) <;> fin_cases i <;>
    simp [omaU0, omaU1, omaU2, omaU3] <;> ring

lemma omaCancel (W : Submodule ℂ (Fin 2 ⊕ Fin 2 → ℂ)) (t : ℂ) (ht : t ≠ 0)
    (x : Fin 2 ⊕ Fin 2 → ℂ) (h : t • x ∈ W) : x ∈ W :=
  (W.smul_mem_iff ht).mp h

lemma omaIrr (W : Submodule ℂ (Fin 2 ⊕ Fin 2 → ℂ))
    (hE : ∀ v ∈ W, (omaM 0 1 0).mulVec v ∈ W)
    (hF : ∀ v ∈ W, (omaM 0 0 1).mulVec v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).mp hW
  obtain ⟨c0, c1, c2, c3, rfl⟩ := omaDecomp v
  have h0 : omaU0 ∈ W := by
    have e1 := hE _ hv
    rw [omaE] at e1
    have e1z : c1 • omaU0 + (2*c2) • omaU1 + (3*c3) • omaU2 + (0:ℂ) • omaU3 ∈ W := by
      simpa only [zero_smul, add_zero] using e1
    have e2 := hE _ e1z
    rw [omaE] at e2
    have e2z : (2*c2) • omaU0 + (2*(3*c3)) • omaU1 + (0:ℂ) • omaU2 + (0:ℂ) • omaU3 ∈ W := by
      simpa only [zero_smul, add_zero, mul_zero] using e2
    have e3 := hE _ e2z
    rw [omaE] at e3
    have e3' : (2*(3*c3)) • omaU0 ∈ W := by
      simpa only [zero_smul, add_zero, mul_zero] using e3
    by_cases h3 : c3 = 0
    · by_cases h2 : c2 = 0
      · by_cases h1 : c1 = 0
        · have hv' : c0 • omaU0 ∈ W := by
            simpa only [h1, h2, h3, zero_smul, add_zero] using hv
          have hc0 : c0 ≠ 0 := by
            intro h
            apply hv0
            simp only [h, h1, h2, h3, zero_smul, add_zero]
          exact omaCancel W c0 hc0 _ hv'
        · have e1' : c1 • omaU0 ∈ W := by
            simpa only [h2, h3, zero_smul, add_zero, mul_zero] using e1
          exact omaCancel W c1 h1 _ e1'
      · have e2' : (2*c2) • omaU0 ∈ W := by
          simpa only [h3, zero_smul, add_zero, mul_zero] using e2
        exact omaCancel W (2*c2) (mul_ne_zero two_ne_zero h2) _ e2'
    · exact omaCancel W (2*(3*c3))
        (mul_ne_zero two_ne_zero (mul_ne_zero three_ne_zero h3)) _ e3'
  have h1 : omaU1 ∈ W := by
    have h := hF _ h0
    rw [omaF0] at h
    exact omaCancel W 3 (by norm_num) _ h
  have h2 : omaU2 ∈ W := by
    have h := hF _ h1
    rw [omaF1] at h
    exact omaCancel W 2 (by norm_num) _ h
  have h3 : omaU3 ∈ W := by
    have h := hF _ h2
    rwa [omaF2] at h
  rw [Submodule.eq_top_iff']
  intro w
  obtain ⟨d0, d1, d2, d3, rfl⟩ := omaDecomp w
  exact W.add_mem (W.add_mem (W.add_mem (W.smul_mem _ h0) (W.smul_mem _ h1))
    (W.smul_mem _ h2)) (W.smul_mem _ h3)

def omaL : LieSubalgebra ℂ (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) where
  carrier := {X | ∃ a b c : ℂ, X = omaM a b c}
  add_mem' := by
    rintro x y ⟨a, b, c, rfl⟩ ⟨d, e, f, rfl⟩
    exact ⟨_, _, _, omaM_add a b c d e f⟩
  zero_mem' := ⟨0, 0, 0, omaM_zero.symm⟩
  smul_mem' := by
    rintro t x ⟨a, b, c, rfl⟩
    exact ⟨_, _, _, omaM_smul t a b c⟩
  lie_mem' := by
    rintro x y ⟨a, b, c, rfl⟩ ⟨d, e, f, rfl⟩
    exact ⟨_, _, _, omaM_bracket a b c d e f⟩

end

theorem OMA.solution : type_of% @OMA.S_mo_337233.main := by
  refine ⟨2, omaL, by norm_num, ?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨a, b, c, rfl⟩ := hX
    exact omaM_mem_sp a b c
  · intro X hX
    obtain ⟨a, b, c, rfl⟩ := hX
    exact omaM_trace a b c
  · intro W hW
    exact omaIrr W (fun v hv => hW _ ⟨0, 1, 0, rfl⟩ v hv)
      (fun v hv => hW _ ⟨0, 0, 1, rfl⟩ v hv)
