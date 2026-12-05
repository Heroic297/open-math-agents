import OMAStatements.S_mo_137922
import Mathlib

open OMA.S_mo_137922

lemma oma_card_cycle (k : ℕ) (p : Equiv.Perm (Fin (k+4))) :
    (cycleEdges (k+4) p).card = k+4 := by
  have h2 : (1 + 1 : Fin (k+4)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    rw [Fin.val_add, Fin.val_one, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
    omega
  unfold cycleEdges
  rw [Finset.card_image_of_injective]
  · simp
  intro i j h
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h3⟩
  · exact p.injective h1
  · have a := p.injective h1
    have b := p.injective h3
    rw [finRotate_succ_apply] at a b
    rw [a, add_assoc] at b
    exact absurd (add_left_cancel (b.trans (add_zero j).symm)) h2

theorem OMA.solution : type_of% @OMA.S_mo_137922.main := by
  intro n m hn hm e
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have hcard : ∀ t : Tour (k+4), t.val.card = k+4 := by
    intro t
    obtain ⟨p, hp⟩ := t.property
    rw [← hp]
    exact oma_card_cycle k p
  let w : Sym2 (Fin (k+4)) → ℕ := fun a => if a ∈ (e (Fin.last m)).val then 1 else 2
  refine ⟨w, ?_, ?_, ?_⟩
  · intro a
    by_cases h : a ∈ (e (Fin.last m)).val <;> simp [w, h]
  · intro i hi
    have hT : cost w (e (Fin.last m)) = k+4 := by
      unfold cost
      rw [Finset.sum_congr rfl (g := fun _ => 1) (fun a ha => by simp [w, ha])]
      simp [hcard]
    have hne : (e i).val ≠ (e (Fin.last m)).val := by
      intro h
      exact hi (e.injective (Subtype.ext h))
    have hex : ∃ a ∈ (e i).val, a ∉ (e (Fin.last m)).val := by
      by_contra hc
      apply hne
      apply Finset.eq_of_subset_of_card_le
      · intro a ha
        by_contra h
        exact hc ⟨a, ha, h⟩
      · rw [hcard, hcard]
    have hlt : ∑ a ∈ (e i).val, 1 < ∑ a ∈ (e i).val, w a := by
      apply Finset.sum_lt_sum
      · intro a _
        simp only [w]
        split_ifs <;> omega
      · obtain ⟨a, ha, hna⟩ := hex
        exact ⟨a, ha, by simp [w, hna]⟩
    rw [hT]
    unfold cost
    simpa [hcard] using hlt
  · intro earlier
    let A := Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) => π (Fin.last m) = Fin.last m)
    have hfib : ∀ j : Fin (m+1),
        (Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) => π (Fin.last m) = j)).card
          = A.card := by
      intro j
      apply Finset.card_equiv (Equiv.mulLeft (Equiv.swap j (Fin.last m)))
      intro π
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft,
        Equiv.Perm.mul_apply]
      constructor
      · intro h
        rw [h, Equiv.swap_apply_left]
      · intro h
        have := congrArg (Equiv.swap j (Fin.last m)) h
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    have htot : Fintype.card (Equiv.Perm (Fin (m + 1))) = (m+1) * A.card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
        (f := fun π : Equiv.Perm (Fin (m + 1)) => π (Fin.last m)) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      rw [Finset.sum_congr rfl (fun j _ => hfib j)]
      simp
    have hA : 0 < A.card := by
      apply Finset.card_pos.mpr
      exact ⟨1, by simp [A]⟩
    have hE : earlier = Aᶜ := by
      ext π
      simp only [earlier, A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Fin.lt_last_iff_ne_last
    have hEc : earlier.card = m * A.card := by
      rw [hE, Finset.card_compl, htot, add_mul, one_mul, Nat.add_sub_cancel]
    refine ⟨?_, ?_⟩
    · rw [hEc]
      exact Nat.mul_pos (by omega) hA
    · rw [hEc, htot]
      ring
