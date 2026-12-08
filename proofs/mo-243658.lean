import OMAStatements.S_mo_243658
import Mathlib

open OMA.S_mo_243658

theorem OMA.solution : type_of% @OMA.S_mo_243658.main := by
  intro G _ _ n hn H S ε hε hK hprod V _ _ π v
  classical
  have := Fintype.ofFinite G
  have hc : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := G))
  have hcR : (0:ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := G))
  refine ⟨(Fintype.card G : ℂ)⁻¹ • ∑ g : G, π g v, ?_, ?_⟩
  · intro k
    rw [map_smul, map_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft k) _ _ (fun g => by
      rw [Equiv.coe_mulLeft, map_mul]
      rfl)
  · intro δ hδ
    have h1 : ∀ i, ∀ h : H i, ‖π (h:G) v - v‖ ≤ 2 * δ / ε := by
      intro i h
      obtain ⟨wi, hfix, hb⟩ := hK i V (π.comp (H i).subtype) v
      have hb' := hb δ (fun s hs => hδ (s:G) (Set.mem_iUnion.2 ⟨i, s, hs, rfl⟩))
      have hf : π (h:G) wi = wi := hfix h
      have e : π (h:G) v - v = π (h:G) (v - wi) - (v - wi) := by
        rw [map_sub, hf]
        abel
      rw [e, le_div_iff₀ hε]
      have t := norm_sub_le (π (h:G) (v - wi)) (v - wi)
      rw [LinearIsometryEquiv.norm_map] at t
      have t' := mul_le_mul_of_nonneg_right t hε.le
      nlinarith
    have h2 : ∀ l : List G, (∀ x ∈ l, ‖π x v - v‖ ≤ 2 * δ / ε) →
        ‖π l.prod v - v‖ ≤ (l.length : ℝ) * (2 * δ / ε) := by
      intro l
      induction l with
      | nil =>
        intro _
        simp
      | cons a t ih =>
        intro h
        have e : π (a :: t).prod v - v = π a (π t.prod v - v) + (π a v - v) := by
          rw [List.prod_cons, map_mul, map_sub]
          change π a (π t.prod v) - v = _
          abel
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [LinearIsometryEquiv.norm_map]
        have h3 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
        have h4 := h a List.mem_cons_self
        rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact add_le_add h3 h4
    have h3 : ∀ g : G, ‖π g v - v‖ ≤ (n : ℝ) * (2 * δ / ε) := by
      intro g
      obtain ⟨h, hg⟩ := hprod g
      have := h2 (List.ofFn fun i => (h i : G)) (by
        intro x hx
        rw [List.mem_ofFn] at hx
        obtain ⟨i, rfl⟩ := hx
        exact h1 i (h i))
      rw [← hg, List.length_ofFn] at this
      exact this
    have e : v - (Fintype.card G : ℂ)⁻¹ • ∑ g : G, π g v
        = (Fintype.card G : ℂ)⁻¹ • ∑ g : G, (v - π g v) := by
      rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hc]
    have hs : ‖∑ g : G, (v - π g v)‖ ≤ (Fintype.card G : ℝ) * ((n : ℝ) * (2 * δ / ε)) := by
      refine (norm_sum_le _ _).trans ?_
      have := Finset.sum_le_sum (s := Finset.univ) (f := fun g : G => ‖v - π g v‖)
        (g := fun _ => (n : ℝ) * (2 * δ / ε)) (fun g _ => by
          rw [norm_sub_rev]
          exact h3 g)
      simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
    have hfin : ‖v - (Fintype.card G : ℂ)⁻¹ • ∑ g : G, π g v‖ ≤ (n : ℝ) * (2 * δ / ε) := by
      rw [e, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hcR]
      exact hs
    have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
    have hpos : 0 ≤ ε / (2 * (n:ℝ)) := by positivity
    refine (mul_le_mul_of_nonneg_left hfin hpos).trans (le_of_eq ?_)
    have hε' : ε ≠ 0 := hε.ne'
    have hn' : (n:ℝ) ≠ 0 := hnR.ne'
    field_simp
