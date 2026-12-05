import OMAStatements.S_mo_439620
import Mathlib

open Matrix Finset
open scoped Matrix.Norms.Frobenius Matrix
open OMA.S_mo_439620

lemma aux_lifted {n : ℕ} (Q R : Mat n) : lifted Q R = symmetricPart (Q*R) := by
  unfold lifted symmetricPart stack exchange
  rw [fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows]
  simp [transpose_mul]

lemma aux_symT {n : ℕ} (M : Mat n) : (symmetricPart M)ᵀ = symmetricPart M := by
  unfold symmetricPart
  rw [transpose_smul, transpose_add, transpose_transpose, add_comm]

lemma aux_norm {n : ℕ} (M : Mat n) : ‖symmetricPart M‖ ≤ ‖M‖ := by
  unfold symmetricPart
  rw [norm_smul]
  have h1 := norm_add_le M Mᵀ
  rw [Matrix.frobenius_norm_transpose] at h1
  have h2 : ‖(1/2 : ℝ)‖ = 1/2 := by norm_num
  rw [h2]
  linarith

lemma aux_diff {n : ℕ} (A B : Mat n) (c : ℝ) (v : Fin n → ℝ) :
    symmetricPart B-(symmetricPart A+rankStep c v) = symmetricPart (B-(A+rankStep c v)) := by
  ext i j
  simp [symmetricPart, rankStep, vecMulVec_apply]
  ring

lemma aux_vm {n : ℕ} (A : Mat n) (a b : Fin n → ℝ) :
    innerF A (vecMulVec a b) = a ⬝ᵥ (A *ᵥ b) := by
  unfold innerF dotProduct mulVec dotProduct
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [vecMulVec_apply]
  ring

lemma aux_add {n : ℕ} (A B C : Mat n) : innerF A (B + C) = innerF A B + innerF A C := by
  simp [innerF, mul_add, Finset.sum_add_distrib]

lemma aux_sub {n : ℕ} (A B C : Mat n) : innerF A (B - C) = innerF A B - innerF A C := by
  simp [innerF, mul_sub, Finset.sum_sub_distrib]

lemma aux_smul {n : ℕ} (A B : Mat n) (c : ℝ) : innerF A (c • B) = c * innerF A B := by
  unfold innerF
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp
  ring

lemma aux_inner {n : ℕ} (x r : Fin n → ℝ) (hx : x ⬝ᵥ x ≠ 0) (A : Mat n) (hA : Aᵀ = A)
    (h : A *ᵥ x = r) :
    innerF A (repair x r) = 2*(r ⬝ᵥ r)/(x ⬝ᵥ x)-((x ⬝ᵥ r)/(x ⬝ᵥ x))^2 := by
  have h1 : x ⬝ᵥ (A *ᵥ r) = r ⬝ᵥ r := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, h]
  unfold repair
  simp only [aux_sub, aux_smul, aux_add, aux_vm, h, h1]
  field_simp
  ring

lemma aux_repT {n : ℕ} (x r : Fin n → ℝ) : (repair x r)ᵀ = repair x r := by
  ext i j
  simp [repair, vecMulVec_apply]
  ring

lemma aux_repx {n : ℕ} (x r : Fin n → ℝ) (hx : x ⬝ᵥ x ≠ 0) : repair x r *ᵥ x = r := by
  have hv : ∀ a b : Fin n → ℝ, vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := by
    intro a b
    ext i
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  unfold repair
  simp only [sub_mulVec, smul_mulVec, add_mulVec, hv]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [dotProduct_comm r x]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_439620.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n Q R
    refine ⟨aux_lifted Q R, ?_, ?_⟩
    · rw [aux_lifted, aux_symT]
    · intro h
      rw [aux_lifted]
      unfold symmetricPart
      rw [h]
      ext i j
      simp
      ring
  · intro n A B c v
    rw [aux_diff]
    exact aux_norm _
  · intro n E κ hE x y
    have h1 := hE x y
    have h2 := hE y x
    have h3 : x ⬝ᵥ (Eᵀ *ᵥ y) = y ⬝ᵥ (E *ᵥ x) := by
      rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
    have h4 : x ⬝ᵥ (symmetricPart E *ᵥ y) = (1/2) * (x ⬝ᵥ (E *ᵥ y) + y ⬝ᵥ (E *ᵥ x)) := by
      unfold symmetricPart
      rw [smul_mulVec, dotProduct_smul, add_mulVec, dotProduct_add, h3, smul_eq_mul]
    have h5 : κ*Real.sqrt (y ⬝ᵥ y)*Real.sqrt (x ⬝ᵥ x) = κ*Real.sqrt (x ⬝ᵥ x)*Real.sqrt (y ⬝ᵥ y) := by
      ring
    rw [h5] at h2
    rw [h4, abs_le]
    rw [abs_le] at h1 h2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · intro n A Q R v c δ hA hδ t
    induction t with
    | zero => simp
    | succ t ih =>
      have e : lifted (Q (t+1)) (R (t+1)) - A (t+1)
          = symmetricPart (Q (t+1)*R (t+1) - (Q t*R t+rankStep (c t) (v t)))
            + (lifted (Q t) (R t) - A t) := by
        rw [← aux_diff, aux_lifted, aux_lifted, hA]
        abel
      rw [e, Finset.sum_range_succ]
      have h1 := norm_add_le (symmetricPart (Q (t+1)*R (t+1) - (Q t*R t+rankStep (c t) (v t))))
        (lifted (Q t) (R t) - A t)
      have h2 := (aux_norm (Q (t+1)*R (t+1) - (Q t*R t+rankStep (c t) (v t)))).trans (hδ t)
      linarith
  · intro n Q R x y hx
    intro S r H
    have hS : Sᵀ = S := by
      show (lifted Q R)ᵀ = lifted Q R
      rw [aux_lifted, aux_symT]
    have hHT : Hᵀ = H := aux_repT x r
    have hHx : H *ᵥ x = r := aux_repx x r hx
    refine ⟨?_, ?_, ?_⟩
    · rw [transpose_add, hS, hHT]
    · rw [add_mulVec, hHx]
      show S *ᵥ x + (y - S *ᵥ x) = y
      abel
    · exact aux_inner x r hx H hHT hHx
  · intro n x r hx A hA h
    have h1 := aux_inner x r hx A hA h
    have h2 := aux_inner x r hx _ (aux_repT x r) (aux_repx x r hx)
    have h3 : 0 ≤ innerF (A - repair x r) (A - repair x r) := by
      unfold innerF
      exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_self_nonneg _))
    have h4 : innerF (A - repair x r) (A - repair x r)
        = innerF A A - 2 * innerF A (repair x r) + innerF (repair x r) (repair x r) := by
      unfold innerF
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [Matrix.sub_apply]
      ring
    linarith
