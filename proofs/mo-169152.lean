import OMAStatements.S_mo_169152
import Mathlib

open OMA.S_mo_169152

theorem OMA.solution : type_of% @OMA.S_mo_169152.main := by
  intro X A B C _ _ _ _ α β γ δ hpb
  have hfs : α.comp (pullbackFst α β) = β.comp (pullbackSnd α β) := by
    refine DFunLike.ext _ _ (fun p => ?_)
    exact p.2
  obtain ⟨χ, hχ, huniq⟩ :=
    hpb.2 (pullbackSubalgebra α β) (pullbackFst α β) (pullbackSnd α β) hfs
  have h1 : ∀ p, γ (χ p) = p.1.1 := fun p => DFunLike.congr_fun hχ.1 p
  have h2 : ∀ p, δ (χ p) = p.1.2 := fun p => DFunLike.congr_fun hχ.2 p
  have hχσ : χ.comp (comparisonMap α β γ δ hpb.1) = NonUnitalStarAlgHom.id ℂ X := by
    obtain ⟨k, _, ku⟩ := hpb.2 X γ δ hpb.1
    have e1 : χ.comp (comparisonMap α β γ δ hpb.1) = k := by
      apply ku
      constructor
      · refine DFunLike.ext _ _ (fun x => ?_)
        exact h1 (comparisonMap α β γ δ hpb.1 x)
      · refine DFunLike.ext _ _ (fun x => ?_)
        exact h2 (comparisonMap α β γ δ hpb.1 x)
    have e2 : NonUnitalStarAlgHom.id ℂ X = k := by
      apply ku
      constructor
      · exact DFunLike.ext _ _ (fun x => rfl)
      · exact DFunLike.ext _ _ (fun x => rfl)
    rw [e1, e2]
  have hσχ : (comparisonMap α β γ δ hpb.1).comp χ =
      NonUnitalStarAlgHom.id ℂ (pullbackSubalgebra α β) := by
    refine DFunLike.ext _ _ (fun p => ?_)
    apply Subtype.ext
    apply Prod.ext
    · exact h1 p
    · exact h2 p
  have lift : ∀ (a : A) (b : B), α a = β b → ∃ x : X, γ x = a ∧ δ x = b := by
    intro a b hab
    let p : pullbackSubalgebra α β := ⟨(a, b), hab⟩
    exact ⟨χ p, h1 p, h2 p⟩
  have comm : ∀ x : X, α (γ x) = β (δ x) := fun x => DFunLike.congr_fun hpb.1 x
  have inj : ∀ x : X, γ x = 0 → δ x = 0 → x = 0 := by
    intro x hg hd
    have hx : χ (comparisonMap α β γ δ hpb.1 x) = x := DFunLike.congr_fun hχσ x
    have h0 : comparisonMap α β γ δ hpb.1 x = 0 := by
      apply Subtype.ext
      apply Prod.ext
      · exact hg
      · exact hd
    rw [h0, map_zero] at hx
    exact hx.symm
  refine ⟨?_, inj, ?_, ?_, ?_, ?_⟩
  · refine ⟨χ, ⟨hχ.1, hχ.2, hχσ, hσχ⟩, ?_⟩
    intro χ' hχ'
    exact huniq χ' ⟨hχ'.1, hχ'.2.1⟩
  · intro a
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨δ x, comm x⟩
    · rintro ⟨b, hb⟩
      obtain ⟨x, hx, _⟩ := lift a b hb
      exact ⟨x, hx⟩
  · intro b
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨γ x, comm x⟩
    · rintro ⟨a, ha⟩
      obtain ⟨x, _, hx⟩ := lift a b ha
      exact ⟨x, hx⟩
  · intro b
    constructor
    · intro hb
      exact lift 0 b (by rw [map_zero, hb])
    · rintro ⟨x, hg, rfl⟩
      rw [← comm x, hg, map_zero]
  · intro a
    constructor
    · intro ha
      obtain ⟨x, hg, hd⟩ := lift a 0 (by rw [map_zero, ha])
      exact ⟨x, hd, hg⟩
    · rintro ⟨x, hd, rfl⟩
      rw [comm x, hd, map_zero]
