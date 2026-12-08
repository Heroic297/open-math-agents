import OMAStatements.S_mo_265814
import Mathlib

open scoped TensorProduct
open OMA.S_mo_265814

theorem OMA.solution : type_of% @OMA.S_mo_265814.main := by
  intro A B H _ _ _ _ _ π x ε hε
  haveI : CompleteSpace H := FiniteDimensional.complete ℂ H
  haveI : CompleteSpace (H ⊗[ℂ] H) := FiniteDimensional.complete ℂ (H ⊗[ℂ] H)
  let α : A →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    { toAlgHom := π.toAlgHom.comp Algebra.TensorProduct.includeLeft
      map_star' := fun a => by
        show π (star a ⊗ₜ[ℂ] (1 : B)) = star (π (a ⊗ₜ[ℂ] (1 : B)))
        rw [← map_star, TensorProduct.star_tmul, star_one] }
  let β : B →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    { toAlgHom := π.toAlgHom.comp Algebra.TensorProduct.includeRight
      map_star' := fun b => by
        show π ((1 : A) ⊗ₜ[ℂ] star b) = star (π ((1 : A) ⊗ₜ[ℂ] b))
        rw [← map_star, TensorProduct.star_tmul, star_one] }
  refine ⟨H, H, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, α, β, ?_⟩
  have htmul : ∀ a b, tensorRep α β (a ⊗ₜ[ℂ] b) = TensorProduct.mapL (α a) (β b) :=
    fun a b => rfl
  have hext : ∀ f g : (H ⊗[ℂ] H) →L[ℂ] (H ⊗[ℂ] H),
      (∀ u v, f (u ⊗ₜ[ℂ] v) = g (u ⊗ₜ[ℂ] v)) → f = g := by
    intro f g h
    ext w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => exact h u v
    | add p q hp hq => rw [map_add, map_add, hp, hq]
  have hone : tensorRep α β 1 = 1 := by
    rw [Algebra.TensorProduct.one_def, htmul]
    apply hext
    intro u v
    simp [TensorProduct.mapL_apply]
  have hmul : ∀ y z, tensorRep α β (y * z) = tensorRep α β y * tensorRep α β z := by
    intro y z
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul c d =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, htmul, htmul, htmul]
        apply hext
        intro u v
        simp [TensorProduct.mapL_apply, map_mul]
      | add p q hp hq => simp only [mul_add, map_add, hp, hq]
    | add p q hp hq => simp only [add_mul, map_add, hp, hq]
  have hsadd : ∀ p q : A ⊗[ℂ] B, star (p + q) = star p + star q := by
    intro p q
    first
      | exact star_add p q
      | exact TensorProduct.star_add p q
      | exact map_add _ p q
      | rfl
  have hs0 : star (0 : A ⊗[ℂ] B) = 0 := by
    have h := hsadd 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  have hinner : ∀ (y : A ⊗[ℂ] B) (s t : H ⊗[ℂ] H),
      inner ℂ (tensorRep α β (star y) s) t = inner ℂ s (tensorRep α β y t) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero =>
      intro s t
      rw [hs0]
      have h0 : tensorRep α β 0 = 0 := map_zero _
      rw [h0]
      simp
    | tmul a b =>
      intro s t
      rw [TensorProduct.star_tmul, htmul, htmul]
      have hα : ∀ u w : H, inner ℂ (α (star a) u) w = inner ℂ u (α a w) := by
        intro u w
        rw [map_star, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left]
      have hβ : ∀ u w : H, inner ℂ (β (star b) u) w = inner ℂ u (β b w) := by
        intro u w
        rw [map_star, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left]
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul w z =>
          simp [TensorProduct.mapL_apply, TensorProduct.inner_tmul, hα, hβ]
        | add p q hp hq => simp only [map_add, inner_add_right, hp, hq]
      | add p q hp hq => simp only [map_add, inner_add_left, hp, hq]
    | add p q hp hq =>
      intro s t
      have h1 : tensorRep α β (star (p + q))
          = tensorRep α β (star p) + tensorRep α β (star q) := by
        rw [hsadd]
        exact map_add _ _ _
      have h2 : tensorRep α β (p + q) = tensorRep α β p + tensorRep α β q :=
        map_add _ _ _
      rw [h1, h2, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply,
        inner_add_left, inner_add_right, hp s t, hq s t]
  have hstar : ∀ y, tensorRep α β (star y) = star (tensorRep α β y) := by
    intro y
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    exact hinner y
  have hker : ∀ y, tensorRep α β y = 0 → π y = 0 := by
    intro y hy
    let a' : A →ₗ[ℂ] (H →ₗ[ℂ] H) :=
      (ContinuousLinearMap.coeLM ℂ).comp α.toAlgHom.toLinearMap
    let b' : B →ₗ[ℂ] (H →ₗ[ℂ] H) :=
      (ContinuousLinearMap.coeLM ℂ).comp β.toAlgHom.toLinearMap
    let f := TensorProduct.map a' b'
    let G := homTensorHomEquiv ℂ H H H H
    have h1 : ∀ z, ((tensorRep α β z : (H ⊗[ℂ] H) →L[ℂ] (H ⊗[ℂ] H)) :
        (H ⊗[ℂ] H) →ₗ[ℂ] (H ⊗[ℂ] H)) = G (f z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        apply TensorProduct.ext'
        intro u v
        simp [htmul, f, G, a', b', homTensorHomEquiv_apply,
          TensorProduct.homTensorHomMap_apply, TensorProduct.mapL_apply]
      | add p q hp hq =>
        simp only [map_add, ContinuousLinearMap.coe_add, hp, hq]
    have h2 : ∀ z, ((π z : H →L[ℂ] H) : H →ₗ[ℂ] H)
        = LinearMap.mul' ℂ (H →ₗ[ℂ] H) (f z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        have e : π (a ⊗ₜ[ℂ] b) = α a * β b := by
          show π (a ⊗ₜ[ℂ] b) = π (a ⊗ₜ[ℂ] (1 : B)) * π ((1 : A) ⊗ₜ[ℂ] b)
          rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [e]
        simp only [f, TensorProduct.map_tmul, LinearMap.mul'_apply]
        rfl
      | add p q hp hq =>
        simp only [map_add, ContinuousLinearMap.coe_add, hp, hq]
    have h3 : G (f y) = 0 := by
      rw [← h1, hy]
      rfl
    have h4 : f y = 0 := G.injective (by rw [h3, map_zero])
    have h5 := h2 y
    rw [h4, map_zero] at h5
    exact ContinuousLinearMap.coe_injective (by rw [h5]; rfl)
  have hwd : ∀ y z, tensorRep α β y = tensorRep α β z → π y = π z := by
    intro y z h
    have h0 : tensorRep α β (y - z) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact h
    have := hker _ h0
    rwa [map_sub, sub_eq_zero] at this
  let S : StarSubalgebra ℂ ((H ⊗[ℂ] H) →L[ℂ] (H ⊗[ℂ] H)) :=
    { carrier := Set.range (tensorRep α β)
      mul_mem' := by
        rintro _ _ ⟨y, rfl⟩ ⟨z, rfl⟩
        exact ⟨y * z, hmul y z⟩
      one_mem' := ⟨1, hone⟩
      add_mem' := by
        rintro _ _ ⟨y, rfl⟩ ⟨z, rfl⟩
        exact ⟨y + z, map_add _ _ _⟩
      zero_mem' := ⟨0, map_zero _⟩
      algebraMap_mem' := fun c => ⟨c • 1, by
        rw [map_smul, hone, Algebra.algebraMap_eq_smul_one]⟩
      star_mem' := by
        rintro _ ⟨y, rfl⟩
        exact ⟨star y, hstar y⟩ }
  haveI : IsClosed (S : Set ((H ⊗[ℂ] H) →L[ℂ] (H ⊗[ℂ] H))) :=
    Submodule.closed_of_finiteDimensional (Subalgebra.toSubmodule S.toSubalgebra)
  have hsur : ∀ s : S, ∃ y, tensorRep α β y = (s : (H ⊗[ℂ] H) →L[ℂ] (H ⊗[ℂ] H)) :=
    fun s => s.2
  choose g hg using hsur
  have hφ : ∀ (s : S) y, tensorRep α β y = (s : (H ⊗[ℂ] H) →L[ℂ] (H ⊗[ℂ] H)) →
      π (g s) = π y :=
    fun s y h => hwd _ _ ((hg s).trans h.symm)
  let φ : S →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun s => π (g s)
      map_one' := by
        show π (g 1) = 1
        rw [hφ 1 1 hone, map_one]
      map_mul' := fun s t => by
        show π (g (s * t)) = π (g s) * π (g t)
        rw [hφ (s * t) (g s * g t)
          ((hmul _ _).trans (congrArg₂ (· * ·) (hg s) (hg t))), map_mul]
      map_zero' := by
        show π (g 0) = 0
        rw [hφ 0 0 (map_zero (tensorRep α β)), map_zero]
      map_add' := fun s t => by
        show π (g (s + t)) = π (g s) + π (g t)
        rw [hφ (s + t) (g s + g t)
          ((map_add (tensorRep α β) _ _).trans (congrArg₂ (· + ·) (hg s) (hg t))),
          map_add]
      commutes' := fun c => by
        show π (g (algebraMap ℂ S c)) = algebraMap ℂ (H →L[ℂ] H) c
        have hc : tensorRep α β (c • 1)
            = algebraMap ℂ ((H ⊗[ℂ] H) →L[ℂ] (H ⊗[ℂ] H)) c := by
          rw [map_smul, hone, Algebra.algebraMap_eq_smul_one]
        rw [hφ (algebraMap ℂ S c) (c • 1) hc, map_smul, map_one,
          Algebra.algebraMap_eq_smul_one]
      map_star' := fun s => by
        show π (g (star s)) = star (π (g s))
        rw [hφ (star s) (star (g s)) ((hstar _).trans (congrArg star (hg s))), map_star] }
  have hx : tensorRep α β x ∈ S := ⟨x, rfl⟩
  have hle := NonUnitalStarAlgHom.norm_apply_le φ (⟨tensorRep α β x, hx⟩ : S)
  have e1 : φ ⟨tensorRep α β x, hx⟩ = π x := hφ ⟨tensorRep α β x, hx⟩ x rfl
  rw [e1] at hle
  have e2 : ‖(⟨tensorRep α β x, hx⟩ : S)‖ = ‖tensorRep α β x‖ := rfl
  rw [e2] at hle
  linarith
