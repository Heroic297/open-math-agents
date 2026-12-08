import OMAStatements.S_mo_439519
import Mathlib

open OMA.S_mo_439519

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439519.main) := by
  intro H
  obtain ⟨c, hc⟩ := H 4 1 (by norm_num) (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * |c| + 3)
  -- parameters
  let u : ℝ := Real.sqrt 2
  have hu : u ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hu0 : 0 < u := Real.sqrt_pos.mpr (by norm_num)
  let t : Fin m → ℝ := fun k => 1 / ((k.val : ℝ) + 10)
  let s : Fin m → ℝ := fun k => Real.sqrt (1 - t k ^ 2)
  have ht0 : ∀ k, 0 < t k := by
    intro k
    show 0 < 1 / ((k.val : ℝ) + 10)
    positivity
  have ht1 : ∀ k, t k ≤ 1 / 10 := by
    intro k
    show 1 / ((k.val : ℝ) + 10) ≤ 1 / 10
    have : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hpos : ∀ k, 0 ≤ 1 - t k ^ 2 := by
    intro k
    nlinarith [ht0 k, ht1 k]
  have hst : ∀ k, s k ^ 2 + t k ^ 2 = 1 := by
    intro k
    have : s k ^ 2 = 1 - t k ^ 2 := Real.sq_sqrt (hpos k)
    linarith
  have hs0 : ∀ k, 0 ≤ s k := fun k => Real.sqrt_nonneg _
  have hs1 : ∀ k, 3 / 4 ≤ s k := by
    intro k
    nlinarith [hs0 k, hst k, ht0 k, ht1 k]
  have htinj : ∀ k l, t k = t l → k = l := by
    intro k l h
    have h' : 1 / ((k.val : ℝ) + 10) = 1 / ((l.val : ℝ) + 10) := h
    rw [one_div, one_div, inv_inj] at h'
    have h'' : (k.val : ℝ) = (l.val : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast h'')
  have hlt : ∀ k l, k ≠ l → s k * s l + t k * t l < 1 := by
    intro k l hkl
    have hne : t k - t l ≠ 0 := sub_ne_zero.mpr (fun h => hkl (htinj k l h))
    have : 0 < (t k - t l) ^ 2 := by positivity
    nlinarith [hst k, hst l, sq_nonneg (s k - s l)]
  have hd : ∀ x y : EuclideanSpace ℝ (Fin 4), dist x y ≤ 1 ↔
      (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2 ≤ 1 := by
    intro x y
    have h : dist x y ^ 2 =
        (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [sq_abs]
    rw [← h]
    constructor
    · intro h1
      nlinarith [dist_nonneg (x := x) (y := y)]
    · intro h1
      nlinarith [dist_nonneg (x := x) (y := y)]
  let P : Fin m ⊕ Fin m → EuclideanSpace ℝ (Fin 4) :=
    Sum.elim (fun k => !₂[u * s k, u * t k, 0, 0]) (fun k => !₂[0, 0, u * s k, u * t k])
  have hPinj : Function.Injective P := by
    rintro (k | k) (l | l) h
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
      simp [P, hu0.ne'] at h1
      rw [htinj k l h1]
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
      simp [P] at h1
      rcases h1 with h1 | h1
      · exact absurd h1 hu0.ne'
      · linarith [hs1 k]
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
      simp [P] at h1
      rcases h1 with h1 | h1
      · exact absurd h1 hu0.ne'
      · linarith [hs1 l]
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
      simp [P, hu0.ne'] at h1
      rw [htinj k l h1]
  let e : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
  let centers : Fin (m + m) ↪ EuclideanSpace ℝ (Fin 4) :=
    ⟨fun i => P (e.symm i), hPinj.comp e.symm.injective⟩
  have hce : ∀ x, centers (e x) = P x := by
    intro x
    show P (e.symm (e x)) = P x
    rw [e.symm_apply_apply]
  have hnorm : ∀ k, (u * s k) ^ 2 + (u * t k) ^ 2 = 2 := by
    intro k
    have : (u * s k) ^ 2 + (u * t k) ^ 2 = u ^ 2 * (s k ^ 2 + t k ^ 2) := by ring
    rw [this, hu, hst k]
    norm_num
  have key : ∀ (a0 a1 c0 c1 b0 b1 y0 y1 y2 y3 : ℝ),
      a0 ^ 2 + a1 ^ 2 = 2 → c0 ^ 2 + c1 ^ 2 = 2 → b0 ^ 2 + b1 ^ 2 = 2 →
      (y0 - a0) ^ 2 + (y1 - a1) ^ 2 + y2 ^ 2 + y3 ^ 2 ≤ 1 →
      (y0 - c0) ^ 2 + (y1 - c1) ^ 2 + y2 ^ 2 + y3 ^ 2 ≤ 1 →
      y0 ^ 2 + y1 ^ 2 + (y2 - b0) ^ 2 + (y3 - b1) ^ 2 ≤ 1 →
      2 ≤ a0 * c0 + a1 * c1 := by
    intro a0 a1 c0 c1 b0 b1 y0 y1 y2 y3 ha hc' hb h1 h2 h3
    have hz : (2 * y0 - a0) ^ 2 + (2 * y1 - a1) ^ 2 + (2 * y2 - b0) ^ 2
        + (2 * y3 - b1) ^ 2 ≤ 0 := by nlinarith
    have z : ∀ w : ℝ, w ^ 2 ≤ 0 → w = 0 := by
      intro w hw
      exact sq_eq_zero_iff.mp (le_antisymm hw (sq_nonneg w))
    have e0 := z (2 * y0 - a0) (by
      nlinarith [sq_nonneg (2 * y1 - a1), sq_nonneg (2 * y2 - b0), sq_nonneg (2 * y3 - b1)])
    have e1 := z (2 * y1 - a1) (by
      nlinarith [sq_nonneg (2 * y0 - a0), sq_nonneg (2 * y2 - b0), sq_nonneg (2 * y3 - b1)])
    have e2 := z (2 * y2 - b0) (by
      nlinarith [sq_nonneg (2 * y1 - a1), sq_nonneg (2 * y0 - a0), sq_nonneg (2 * y3 - b1)])
    have e3 := z (2 * y3 - b1) (by
      nlinarith [sq_nonneg (2 * y1 - a1), sq_nonneg (2 * y2 - b0), sq_nonneg (2 * y0 - a0)])
    have f0 : y0 = a0 / 2 := by linarith
    have f1 : y1 = a1 / 2 := by linarith
    have f2 : y2 = b0 / 2 := by linarith
    have f3 : y3 = b1 / 2 := by linarith
    subst f0 f1 f2 f3
    nlinarith
  have hprod : ∀ k l, k ≠ l → ¬ (2 ≤ (u * s k) * (u * s l) + (u * t k) * (u * t l)) := by
    intro k l hkl h
    have h1 : (u * s k) * (u * s l) + (u * t k) * (u * t l)
        = u ^ 2 * (s k * s l + t k * t l) := by ring
    rw [h1, hu] at h
    linarith [hlt k l hkl]
  have notri : ∀ (k q : Fin m) (x : Fin m ⊕ Fin m), x ≠ Sum.inl k → x ≠ Sum.inr q →
      ∀ y : EuclideanSpace ℝ (Fin 4), dist y (P x) ≤ 1 → dist y (P (Sum.inl k)) ≤ 1 →
        dist y (P (Sum.inr q)) ≤ 1 → False := by
    intro k q x hx1 hx2 y h1 h2 h3
    rw [hd] at h1 h2 h3
    rcases x with l | l
    · have hkl : k ≠ l := fun h => hx1 (by rw [h])
      simp [P] at h1 h2 h3
      exact hprod k l hkl (key _ _ _ _ _ _ (y 0) (y 1) (y 2) (y 3)
        (hnorm k) (hnorm l) (hnorm q) (by linarith) (by linarith) (by linarith))
    · have hql : q ≠ l := fun h => hx2 (by rw [h])
      simp [P] at h1 h2 h3
      exact hprod q l hql (key _ _ _ _ _ _ (y 2) (y 3) (y 0) (y 1)
        (hnorm q) (hnorm l) (hnorm k) (by linarith) (by linarith) (by linarith))
  have hne : ∀ k q : Fin m, e (Sum.inl k) ≠ e (Sum.inr q) := by
    intro k q h
    exact Sum.inl_ne_inr (e.injective h)
  have hedge : ∀ p : Fin m × Fin m,
      ({e (Sum.inl p.1), e (Sum.inr p.2)} : Finset (Fin (m + m))).card = 1 + 1 ∧
      ∃ y : EuclideanSpace ℝ (Fin 4),
        ∀ i ∈ ({e (Sum.inl p.1), e (Sum.inr p.2)} : Finset (Fin (m + m))),
          dist y (centers i) ≤ 1 := by
    intro p
    refine ⟨Finset.card_pair (hne _ _), 
      !₂[u * s p.1 / 2, u * t p.1 / 2, u * s p.2 / 2, u * t p.2 / 2], ?_⟩
    intro i hi
    rw [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · rw [hce, hd]
      simp [P]
      nlinarith [hnorm p.1, hnorm p.2]
    · rw [hce, hd]
      simp [P]
      nlinarith [hnorm p.1, hnorm p.2]
  let f : Fin m × Fin m → CechSimplex centers 1 := fun p =>
    ⟨{e (Sum.inl p.1), e (Sum.inr p.2)}, hedge p⟩
  have hf : Function.Injective f := by
    intro p q h
    have h' : ({e (Sum.inl p.1), e (Sum.inr p.2)} : Finset (Fin (m + m)))
        = {e (Sum.inl q.1), e (Sum.inr q.2)} := congrArg Subtype.val h
    have h1 : e (Sum.inl p.1) ∈ ({e (Sum.inl q.1), e (Sum.inr q.2)} : Finset (Fin (m + m))) := by
      rw [← h']; simp
    have h2 : e (Sum.inr p.2) ∈ ({e (Sum.inl q.1), e (Sum.inr q.2)} : Finset (Fin (m + m))) := by
      rw [← h']; simp
    simp at h1 h2
    exact Prod.ext h1 h2
  have hzero : ∀ (p : Fin m × Fin m) (σ : CechSimplex centers (1 + 1)),
      cechBoundary centers 1 (f p) σ = 0 := by
    intro p σ
    unfold cechBoundary
    rw [Matrix.of_apply]
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg]
    intro h
    have h' : σ.val.erase i = {e (Sum.inl p.1), e (Sum.inr p.2)} := h
    have hni : i ∉ ({e (Sum.inl p.1), e (Sum.inr p.2)} : Finset (Fin (m + m))) := by
      rw [← h']; exact fun hh => (Finset.mem_erase.mp hh).1 rfl
    have m1 : e (Sum.inl p.1) ∈ σ.val.erase i := by
      rw [h']; simp
    have m2 : e (Sum.inr p.2) ∈ σ.val.erase i := by
      rw [h']; simp
    have h1 : e (Sum.inl p.1) ∈ σ.val := (Finset.mem_erase.mp m1).2
    have h2 : e (Sum.inr p.2) ∈ σ.val := (Finset.mem_erase.mp m2).2
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
    obtain ⟨y, hy⟩ := σ.2.2
    have hx : e (e.symm i) = i := e.apply_symm_apply i
    refine notri p.1 p.2 (e.symm i) ?_ ?_ y ?_ ?_ ?_
    · intro hh; exact hni.1 (by rw [← hx, hh])
    · intro hh; exact hni.2 (by rw [← hx, hh])
    · have := hy i hi
      rw [← hx, hce] at this
      exact this
    · have := hy _ h1
      rwa [hce] at this
    · have := hy _ h2
      rwa [hce] at this
  have hr1 : cechBoundaryRank centers 1 + m * m ≤ Nat.card (CechSimplex centers 1) := by
    classical
    letI := Fintype.ofFinite (CechSimplex centers 1)
    letI := Fintype.ofFinite (CechSimplex centers (1 + 1))
    let w : CechSimplex centers 1 → ℚ := fun r => if r ∈ Set.range f then 0 else 1
    have hM : cechBoundary centers 1 = Matrix.diagonal w * cechBoundary centers 1 := by
      ext r σ
      rw [Matrix.diagonal_mul]
      by_cases hr : r ∈ Set.range f
      · obtain ⟨p, rfl⟩ := hr
        rw [hzero p σ, mul_zero]
      · simp only [w, if_neg hr, one_mul]
    have h1 : (cechBoundary centers 1).rank ≤ (Matrix.diagonal w).rank := by
      conv_lhs => rw [hM]
      exact Matrix.rank_mul_le_left _ _
    rw [Matrix.rank_diagonal] at h1
    have h2 : Fintype.card {r // w r ≠ 0}
        ≤ Fintype.card {r // ¬ r ∈ Set.range f} := by
      apply Fintype.card_subtype_mono
      intro r hr hmem
      exact hr (if_pos hmem)
    have h6 : Fintype.card {r // ¬ r ∈ Set.range f}
        = Fintype.card (CechSimplex centers 1)
          - Fintype.card {r // r ∈ Set.range f} :=
      Fintype.card_subtype_compl _
    have h3 : Fintype.card {r // r ∈ Set.range f} = m * m := by
      have := Fintype.card_congr (Equiv.ofInjective f hf)
      rw [Fintype.card_prod, Fintype.card_fin] at this
      convert this.symm
    have h4 : m * m ≤ Fintype.card (CechSimplex centers 1) := by
      have := Fintype.card_le_of_injective f hf
      rwa [Fintype.card_prod, Fintype.card_fin] at this
    have h5 : cechBoundaryRank centers 1 = (cechBoundary centers 1).rank := rfl
    have h7 : (cechBoundary centers 1).rank
        ≤ Fintype.card (CechSimplex centers 1) - m * m := by
      refine le_trans h1 (le_trans h2 (le_of_eq ?_))
      rw [h6, h3]
    rw [Nat.card_eq_fintype_card, h5]
    omega
  have hr0 : cechBoundaryRank centers 0 ≤ m + m := by
    letI := Fintype.ofFinite (CechSimplex centers 0)
    letI := Fintype.ofFinite (CechSimplex centers (0 + 1))
    have h1 : (cechBoundary centers 0).rank ≤ Fintype.card (CechSimplex centers 0) :=
      Matrix.rank_le_card_height _
    have h2 : ∀ v : CechSimplex centers 0, ∃ a, v.val = {a} :=
      fun v => Finset.card_eq_one.mp v.2.1
    choose g hg using h2
    have hginj : Function.Injective g := by
      intro a b h
      apply Subtype.ext
      rw [hg a, hg b, h]
    have h3 := Fintype.card_le_of_injective g hginj
    rw [Fintype.card_fin] at h3
    exact le_trans h1 h3
  have hb : m * m ≤ cechBetti centers 1 + (m + m) := by
    have : cechBetti centers 1 = Nat.card (CechSimplex centers 1)
        - cechBoundaryRank centers 0 - cechBoundaryRank centers 1 := rfl
    omega
  have hfin := hc (m + m) centers
  have hbR : (m : ℝ) * m ≤ (cechBetti centers 1 : ℝ) + ((m : ℝ) + m) := by
    exact_mod_cast hb
  push_cast at hfin
  have habs : c ≤ |c| := le_abs_self c
  have hm0 : (0 : ℝ) < m := by linarith [abs_nonneg c]
  have h6 : c * ((m : ℝ) + m) ≤ |c| * ((m : ℝ) + m) :=
    mul_le_mul_of_nonneg_right habs (by linarith)
  have h7 : (2 * |c| + 3) * (m : ℝ) < m * m := mul_lt_mul_of_pos_right hm hm0
  nlinarith
