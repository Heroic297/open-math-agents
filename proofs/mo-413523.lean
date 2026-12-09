import OMAStatements.S_mo_413523
import Mathlib

open OMA.S_mo_413523

theorem OMA.solution : type_of% @OMA.S_mo_413523.main := by
  intro n i j hij
  have hij' : i.val ≤ j.val := hij
  have hb : ∀ t : Fin (j.val - i.val - 1), i.val + 1 + t.val < n + 1 := by
    intro t
    have := t.isLt
    have := j.isLt
    omega
  obtain ⟨e, he⟩ : ∃ e : Fin (j.val - i.val - 1) → Fin (n + 1),
      ∀ t, (e t).val = i.val + 1 + t.val :=
    ⟨fun t => ⟨i.val + 1 + t.val, hb t⟩, fun _ => rfl⟩
  have einj : ∀ s t, e s = e t → s = t := by
    intro s t h
    have h' := congrArg Fin.val h
    rw [he, he] at h'
    exact Fin.ext (by omega)
  have ei : ∀ t, e t ≠ i := by
    intro t h
    have h' := congrArg Fin.val h
    rw [he] at h'
    omega
  have ej : ∀ t, e t ≠ j := by
    intro t h
    have h' := congrArg Fin.val h
    rw [he] at h'
    have := t.isLt
    omega
  have cover : ∀ I : P n i j, ∀ k ∈ I.1, k = i ∨ k = j ∨ ∃ t, e t = k := by
    intro I k hk
    by_cases h1 : k = i
    · exact Or.inl h1
    by_cases h2 : k = j
    · exact Or.inr (Or.inl h2)
    refine Or.inr (Or.inr ?_)
    have hk' := I.2.2.2 k hk
    have a : i.val ≤ k.val := hk'.1
    have b : k.val ≤ j.val := hk'.2
    have c : k.val ≠ i.val := fun h => h1 (Fin.ext h)
    have d : k.val ≠ j.val := fun h => h2 (Fin.ext h)
    refine ⟨⟨k.val - i.val - 1, by omega⟩, Fin.ext ?_⟩
    rw [he]
    show i.val + 1 + (k.val - i.val - 1) = k.val
    omega
  have inv : ∀ f : Fin (j.val - i.val - 1) → Bool,
      ∃ I : P n i j, ∀ t, (e t ∈ I.1 ↔ f t = true) := by
    intro f
    refine ⟨⟨insert i (insert j ((Finset.univ.filter (fun t => f t = true)).image e)),
      ?_, ?_, ?_⟩, ?_⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · intro k hk
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_image] at hk
      rcases hk with h | h | ⟨t, _, h⟩
      · rw [h]
        exact ⟨le_refl _, hij⟩
      · rw [h]
        exact ⟨hij, le_refl _⟩
      · rw [← h, Fin.le_def, Fin.le_def, he]
        have := t.isLt
        omega
    · intro t
      show e t ∈ insert i (insert j ((Finset.univ.filter (fun t => f t = true)).image e)) ↔ _
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro (h | h | ⟨s, hs, h⟩)
        · exact absurd h (ei t)
        · exact absurd h (ej t)
        · rw [einj s t h] at hs
          exact (Finset.mem_filter.mp hs).2
      · intro h
        exact Or.inr (Or.inr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩)
  choose g hg using inv
  have le_iff : ∀ I J : P n i j,
      (fun t => decide (e t ∈ I.1)) ≤ (fun t => decide (e t ∈ J.1)) ↔ I ≤ J := by
    intro I J
    constructor
    · intro h
      show I.1 ⊆ J.1
      intro k hk
      rcases cover I k hk with h1 | h1 | ⟨t, h1⟩
      · rw [h1]
        exact J.2.1
      · rw [h1]
        exact J.2.2.1
      · have ht := h t
        rw [← h1] at hk ⊢
        simp [Bool.le_iff_imp] at ht
        exact ht hk
    · intro h t
      have hs : I.1 ⊆ J.1 := h
      simp [Bool.le_iff_imp]
      exact fun x => hs x
  have right : ∀ f, (fun t => decide (e t ∈ (g f).1)) = f := by
    intro f
    funext t
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact hg f t
  have left : ∀ I : P n i j, g (fun t => decide (e t ∈ I.1)) = I := by
    intro I
    apply le_antisymm
    · rw [← le_iff, right]
    · rw [← le_iff, right]
  exact ⟨{ toFun := fun I t => decide (e t ∈ I.1)
           invFun := g
           left_inv := left
           right_inv := right
           map_rel_iff' := fun {I J} => le_iff I J }⟩
