import OMAStatements.S_mo_38035
import Mathlib

open scoped TensorProduct
open OMA.S_mo_38035

theorem OMA.solution : type_of% @OMA.S_mo_38035.main := by
  intro K H A _ _ _ _ _ _ _ _ _ hco M
  obtain ⟨lam, hlam1, hlam⟩ := hco
  let φ : A ⊗[K] H →ₗ[K] A := (TensorProduct.rid K A).toLinearMap ∘ₗ lam.lTensor A
  let ev : Module.Dual K H →ₗ[K] K := LinearMap.applyₗ (1 : H)
  let π : DoubleSmash K H A →ₗ[K] A :=
    φ ∘ₗ (TensorProduct.rid K (A ⊗[K] H)).toLinearMap ∘ₗ ev.lTensor (A ⊗[K] H)
  have hφ : ∀ (a : A) (h : H), φ (a ⊗ₜ[K] h) = lam h • a := by
    intro a h
    simp [φ]
  have hπ : ∀ (t : A ⊗[K] H) (p : Module.Dual K H), π (t ⊗ₜ[K] p) = p 1 • φ t := by
    intro t p
    simp [π, ev]
  have hL : ∀ (x : A) (t : A ⊗[K] H),
      φ ((mulLeftK (K := K) x).rTensor H t) = x * φ t := by
    intro x t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a h =>
      rw [LinearMap.rTensor_tmul, hφ, hφ, mul_smul_comm]
      rfl
    | add u v hu hv => simp only [map_add, hu, hv, mul_add]
  have hR : ∀ (x : A) (t : A ⊗[K] H), φ (rightActionAH M x t) = φ t * x := by
    intro x t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a h =>
      have key : ∀ w : H ⊗[K] H,
          φ ((rightActionStep M x).rTensor H ((TensorProduct.assoc K A H H).symm (a ⊗ₜ[K] w)))
            = a * M.act ((TensorProduct.rid K H) (lam.lTensor H w)) x := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul h₁ h₂ =>
          rw [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, hφ,
            LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul,
            LinearMap.smul_apply, mul_smul_comm]
          rfl
        | add u v hu hv =>
          simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hu, hv, mul_add]
      have hint : (TensorProduct.rid K H) (lam.lTensor H (Coalgebra.comul (R := K) h))
          = algebraMap K H (lam h) := by
        have := LinearMap.congr_fun hlam h
        simpa using this
      have e : rightActionAH M x (a ⊗ₜ[K] h)
          = (rightActionStep M x).rTensor H
              ((TensorProduct.assoc K A H H).symm (a ⊗ₜ[K] Coalgebra.comul (R := K) h)) := by
        simp [rightActionAH]
      rw [e, key, hint, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply,
        M.act_one, hφ, mul_smul_comm, smul_mul_assoc]
    | add u v hu hv => simp only [map_add, hu, hv, add_mul]
  refine ⟨π, ?_, ?_, ?_⟩
  · intro a
    rw [hπ, hφ, hlam1, Bialgebra.counit_one, one_smul, one_smul]
  · intro x m
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul t p =>
      have e : leftAction x (t ⊗ₜ[K] p)
          = ((mulLeftK (K := K) x).rTensor H t) ⊗ₜ[K] p := by
        simp [leftAction]
      rw [e, hπ, hπ, hL, mul_smul_comm]
    | add u v hu hv => simp only [map_add, hu, hv, mul_add]
  · intro x m
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul t p =>
      have e : rightAction M x (t ⊗ₜ[K] p) = (rightActionAH M x t) ⊗ₜ[K] p := by
        simp [rightAction]
      rw [e, hπ, hπ, hR, smul_mul_assoc]
    | add u v hu hv => simp only [map_add, hu, hv, add_mul]
