import OMAStatements.S_mo_150145
import Mathlib

open OMA.S_mo_150145

theorem OMA.solution : type_of% @OMA.S_mo_150145.main := by
  intro n _ M A R hR _hM hpos hneg ε hε
  have hVc : Continuous (fun y : State n => B M y y) := by
    unfold B
    fun_prop
  obtain ⟨r, hr, hrε, hrR⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ ε ∧ r < R := by
    refine ⟨min ε (R/2), lt_min hε (by linarith), min_le_left _ _, ?_⟩
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  have hne : (Metric.sphere (0 : State n) r).Nonempty := by
    refine ⟨fun _ => r, ?_⟩
    rw [mem_sphere_zero_iff_norm, pi_norm_const, Real.norm_of_nonneg hr.le]
  obtain ⟨z, hz, hzmin⟩ :=
    (isCompact_sphere (0 : State n) r).exists_isMinOn hne hVc.continuousOn
  have hznorm : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hznorm
    linarith
  have hc : 0 < B M z z := hpos z hz0
  have hV0 : B M (0 : State n) 0 = 0 := by simp [B]
  obtain ⟨δ, hδ, hδV⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ y : State n, ‖y‖ < δ → B M y y < B M z z := by
    have hopen : IsOpen {y : State n | B M y y < B M z z} := isOpen_lt hVc continuous_const
    have h0 : (0 : State n) ∈ {y : State n | B M y y < B M z z} := by
      show B M (0 : State n) 0 < B M z z
      rw [hV0]
      exact hc
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen 0 h0
    refine ⟨δ, hδ, fun y hy => ?_⟩
    exact hsub (mem_ball_zero_iff.mpr hy)
  refine ⟨min δ r, lt_min hδ hr, ?_⟩
  intro T x hT hx hder hx0
  have hx0δ : ‖x 0‖ < δ := lt_of_lt_of_le hx0 (min_le_left _ _)
  have hx0r : ‖x 0‖ < r := lt_of_lt_of_le hx0 (min_le_right _ _)
  have key : ‖x T‖ < r := by
    by_contra hcon
    have hcon' : r ≤ ‖x T‖ := not_lt.mp hcon
    let S : Set ℝ := Set.Icc 0 T ∩ (fun t => ‖x t‖) ⁻¹' Set.Ici r
    have hSclosed : IsClosed S :=
      hx.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hScompact : IsCompact S :=
      isCompact_Icc.of_isClosed_subset hSclosed Set.inter_subset_left
    have hSne : S.Nonempty := ⟨T, ⟨hT, le_refl T⟩, hcon'⟩
    obtain ⟨t1, ht1S, ht1least⟩ := hScompact.exists_isLeast hSne
    have ht10 : 0 ≤ t1 := ht1S.1.1
    have ht1T : t1 ≤ T := ht1S.1.2
    have ht1r : r ≤ ‖x t1‖ := ht1S.2
    have hsub : Set.Icc 0 t1 ⊆ Set.Icc 0 T := Set.Icc_subset_Icc le_rfl ht1T
    have hxc : ContinuousOn x (Set.Icc 0 t1) := hx.mono hsub
    have heq : ‖x t1‖ = r := by
      have hmem : r ∈ Set.Icc ‖x 0‖ ‖x t1‖ := ⟨hx0r.le, ht1r⟩
      obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc ht10 hxc.norm hmem
      have hsr' : ‖x s‖ = r := hsr
      have hsS : s ∈ S := ⟨hsub hs, show r ≤ ‖x s‖ from hsr'.ge⟩
      have : s = t1 := le_antisymm hs.2 (ht1least hsS)
      rw [← this]
      exact hsr'
    have hbefore : ∀ s ∈ Set.Ioo 0 t1, ‖x s‖ < r := by
      intro s hs
      by_contra h
      have hsS : s ∈ S := ⟨⟨hs.1.le, le_trans hs.2.le ht1T⟩, not_lt.mp h⟩
      exact absurd (ht1least hsS) (not_le.mpr hs.2)
    have hanti : AntitoneOn (fun s => B M (x s) (x s)) (Set.Icc 0 t1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t1)
        (f' := fun t => B M ((A (x t)).mulVec (x t)) (x t)
          + B M (x t) ((A (x t)).mulVec (x t)))
        (hVc.comp_continuousOn hxc) ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        have htT : t ∈ Set.Ioo 0 T := ⟨ht.1, lt_of_lt_of_le ht.2 ht1T⟩
        have hd := hder t htT
        have : HasDerivAt (fun s => ∑ i, ∑ j, x s i * M i j * x s j)
            (∑ i, ∑ j, ((A (x t)).mulVec (x t) i * M i j * x t j
              + x t i * M i j * (A (x t)).mulVec (x t) j)) t := by
          refine HasDerivAt.fun_sum (fun i _ => ?_)
          refine HasDerivAt.fun_sum (fun j _ => ?_)
          exact ((hd i).mul_const (M i j)).mul (hd j)
        have e : (∑ i, ∑ j, ((A (x t)).mulVec (x t) i * M i j * x t j
              + x t i * M i j * (A (x t)).mulVec (x t) j))
            = B M ((A (x t)).mulVec (x t)) (x t)
              + B M (x t) ((A (x t)).mulVec (x t)) := by
          simp only [B, Finset.sum_add_distrib]
        rw [e] at this
        exact this.hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        show B M ((A (x t)).mulVec (x t)) (x t)
          + B M (x t) ((A (x t)).mulVec (x t)) ≤ 0
        by_cases h0 : x t = 0
        · simp [h0, B]
        · exact (hneg (x t) (lt_trans (hbefore t ht) hrR) (x t) h0).le
    have h1 : B M (x t1) (x t1) ≤ B M (x 0) (x 0) :=
      hanti ⟨le_rfl, ht10⟩ ⟨ht10, le_rfl⟩ ht10
    have h2 : B M (x 0) (x 0) < B M z z := hδV _ hx0δ
    have h3 : B M z z ≤ B M (x t1) (x t1) :=
      hzmin (mem_sphere_zero_iff_norm.mpr heq)
    linarith
  exact lt_of_lt_of_le key hrε
