import OMAStatements.S_mo_209190
import Mathlib

open OMA.S_mo_209190

theorem OMA.solution : type_of% @OMA.S_mo_209190.main := by
  intro K V ι _ _ _ _ _ _ V_
  have mono : ∀ A B : Finset ι, A ⊆ B → (⨆ i ∈ A, V_ i) ≤ (⨆ i ∈ B, V_ i) := by
    intro A B h
    exact iSup₂_le fun i hi => le_iSup₂ (f := fun j (_ : j ∈ B) => V_ j) i (h hi)
  refine ⟨?_, ?_, ?_⟩
  · have h0 : (⨆ i ∈ (∅ : Finset ι), V_ i) = ⊥ := by simp
    unfold rk
    rw [h0]
    simp
  · intro A B h
    unfold rk
    exact_mod_cast Submodule.finrank_mono (mono A B h)
  · intro A B
    have hu : (⨆ i ∈ A ∪ B, V_ i) = (⨆ i ∈ A, V_ i) ⊔ (⨆ i ∈ B, V_ i) :=
      Finset.iSup_union
    have hi : (⨆ i ∈ A ∩ B, V_ i) ≤ (⨆ i ∈ A, V_ i) ⊓ (⨆ i ∈ B, V_ i) :=
      le_inf (mono _ _ Finset.inter_subset_left) (mono _ _ Finset.inter_subset_right)
    have h1 := Submodule.finrank_mono hi
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq
      (⨆ i ∈ A, V_ i) (⨆ i ∈ B, V_ i)
    unfold rk
    rw [hu]
    have h3 : Module.finrank K ↥((⨆ i ∈ A, V_ i) ⊔ (⨆ i ∈ B, V_ i))
        + Module.finrank K ↥(⨆ i ∈ A ∩ B, V_ i)
        ≤ Module.finrank K ↥(⨆ i ∈ A, V_ i) + Module.finrank K ↥(⨆ i ∈ B, V_ i) := by
      omega
    exact_mod_cast h3
