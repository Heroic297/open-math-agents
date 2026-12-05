import OMAStatements.S_mo_457497
import Mathlib

open OMA.S_mo_457497

theorem OMA.aux_dist_eq (u v : Fin 2 → Bool) :
    distance u v = (if u 0 ≠ v 0 then (1:ℕ) else 0) + (if u 1 ≠ v 1 then (1:ℕ) else 0) := by
  simp only [distance, Finset.card_filter, Fin.sum_univ_two]

theorem OMA.aux_bool : ∀ x0 x1 y0 y1 z0 z1 : Bool,
    (if x0 ≠ y0 then (1:ℕ) else 0) + (if x1 ≠ y1 then (1:ℕ) else 0) = 1 →
    (if x0 ≠ z0 then (1:ℕ) else 0) + (if x1 ≠ z1 then (1:ℕ) else 0) = 1 →
    (if y0 ≠ z0 then (1:ℕ) else 0) + (if y1 ≠ z1 then (1:ℕ) else 0) = 1 → False := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_457497.main := by
  constructor
  · intro s hs
    unfold valid at hs
    by_contra h
    have h' : 2 < s.card := by omega
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 h'
    obtain ⟨h1a, h1b⟩ := hs a ha b hb hab
    obtain ⟨h2a, h2b⟩ := hs a ha c hc hac
    obtain ⟨h3a, h3b⟩ := hs b hb c hc hbc
    have d1 : distance a b = 1 := by omega
    have d2 : distance a c = 1 := by omega
    have d3 : distance b c = 1 := by omega
    have e1 := OMA.aux_dist_eq a b
    have e2 := OMA.aux_dist_eq a c
    have e3 := OMA.aux_dist_eq b c
    rw [d1] at e1
    rw [d2] at e2
    rw [d3] at e3
    exact OMA.aux_bool (a 0) (a 1) (b 0) (b 1) (c 0) (c 1) e1.symm e2.symm e3.symm
  · refine ⟨{![false, false], ![false, true]}, ?_, ?_⟩
    · unfold valid
      intro u hu v hv huv
      rw [OMA.aux_dist_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all
    · exact Finset.card_pair (by
        intro h
        have := congrFun h 1
        simp at this)
