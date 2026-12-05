import OMAStatements.S_mo_360481
import Mathlib

open OMA.S_mo_360481

lemma mo360481_succ (x y : ℝ) (n : ℕ) :
    bracket x y (n+1) =
      (Real.sqrt ((bracket x y n).1 * (bracket x y n).2),
        ((bracket x y n).1 + (bracket x y n).2)/2) := by
  simp [bracket]

lemma mo360481_zero (x y : ℝ) : bracket x y 0 = (min x y, max x y) := by
  simp [bracket]

lemma mo360481_sq (a b : ℝ) (ha : 0 ≤ a) (h : a ≤ b) :
    a ≤ Real.sqrt (a*b) ∧ Real.sqrt (a*b) ≤ (a+b)/2 := by
  constructor
  · calc a = Real.sqrt (a*a) := (Real.sqrt_mul_self ha).symm
      _ ≤ Real.sqrt (a*b) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h ha)
  · refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith [sq_nonneg (a-b)]

lemma mo360481_inv (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    0 ≤ (bracket x y n).1 ∧ (bracket x y n).1 ≤ (bracket x y n).2 := by
  induction n with
  | zero =>
    rw [mo360481_zero]
    exact ⟨le_min hx hy, min_le_max⟩
  | succ n ih =>
    rw [mo360481_succ]
    have h := mo360481_sq _ _ ih.1 ih.2
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    exact h.2

lemma mo360481_mono (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Monotone (fun n => (bracket x y n).1) := by
  apply monotone_nat_of_le_succ
  intro n
  have ih := mo360481_inv x y hx hy n
  have h := mo360481_sq _ _ ih.1 ih.2
  simp only [mo360481_succ]
  exact h.1

lemma mo360481_anti (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Antitone (fun n => (bracket x y n).2) := by
  apply antitone_nat_of_succ_le
  intro n
  have ih := mo360481_inv x y hx hy n
  simp only [mo360481_succ]
  linarith [ih.2]

lemma mo360481_cross (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (m n : ℕ) :
    (bracket x y m).1 ≤ (bracket x y n).2 := by
  have h1 : (bracket x y m).1 ≤ (bracket x y (max m n)).1 :=
    mo360481_mono x y hx hy (le_max_left m n)
  have h2 : (bracket x y (max m n)).2 ≤ (bracket x y n).2 :=
    mo360481_anti x y hx hy (le_max_right m n)
  have h3 := (mo360481_inv x y hx hy (max m n)).2
  linarith

lemma mo360481_agm (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    (bracket x y n).1 ≤ agm x y ∧ agm x y ≤ (bracket x y n).2 := by
  unfold agm
  constructor
  · apply le_csSup
    · refine ⟨(bracket x y 0).2, ?_⟩
      rintro _ ⟨m, rfl⟩
      exact mo360481_cross x y hx hy m 0
    · exact ⟨n, rfl⟩
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨m, rfl⟩
    exact mo360481_cross x y hx hy m n

lemma mo360481_gap (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    (bracket x y n).2 - (bracket x y n).1 ≤
      ((bracket x y 0).2 - (bracket x y 0).1) * (1/2)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := mo360481_inv x y hx hy n
    have h := mo360481_sq _ _ hi.1 hi.2
    have step : (bracket x y (n+1)).2 - (bracket x y (n+1)).1 ≤
        ((bracket x y n).2 - (bracket x y n).1) * (1/2) := by
      rw [mo360481_succ]
      dsimp only
      linarith [h.1]
    rw [pow_succ, ← mul_assoc]
    linarith

lemma mo360481_diag (x : ℝ) (hx : 0 ≤ x) : agm x x = x := by
  have h : ∀ n, bracket x x n = (x, x) := by
    intro n
    induction n with
    | zero => simp [mo360481_zero]
    | succ n ih =>
      rw [mo360481_succ, ih]
      dsimp only
      rw [Real.sqrt_mul_self hx]
      congr 1
      ring
  have h0 := mo360481_agm x x hx hx 0
  rw [h 0] at h0
  exact le_antisymm h0.2 h0.1

theorem OMA.solution : type_of% @OMA.S_mo_360481.main := by
  intro b ε f p q hε hp hq _ _
  constructor
  · constructor
    · rintro ⟨a, d, c, e, hal, hlt⟩
      have hx : (0:ℝ) ≤ (a:ℝ)/d := by positivity
      have hy : (0:ℝ) ≤ (c:ℝ)/e := by positivity
      have hδ : 0 < ε - |(p:ℝ)/q - agm ((a:ℝ)/d) ((c:ℝ)/e)| := by linarith
      have hg : 0 ≤ (bracket ((a:ℝ)/d) ((c:ℝ)/e) 0).2 - (bracket ((a:ℝ)/d) ((c:ℝ)/e) 0).1 := by
        linarith [(mo360481_inv _ _ hx hy 0).2]
      have hg1 : 0 < (bracket ((a:ℝ)/d) ((c:ℝ)/e) 0).2 - (bracket ((a:ℝ)/d) ((c:ℝ)/e) 0).1 + 1 := by
        linarith
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ hg1) (by norm_num : (1/2:ℝ) < 1)
      rw [lt_div_iff₀ hg1] at hn
      have hpow : (0:ℝ) ≤ (1/2)^n := by positivity
      have hgap := mo360481_gap _ _ hx hy n
      have hag := mo360481_agm _ _ hx hy n
      have habs := abs_le.mp (le_refl |(p:ℝ)/q - agm ((a:ℝ)/d) ((c:ℝ)/e)|)
      refine ⟨n, a, d, c, e, hal, ?_⟩
      dsimp only
      constructor
      · nlinarith [habs.1, habs.2, hag.1, hag.2]
      · nlinarith [habs.1, habs.2, hag.1, hag.2]
    · rintro ⟨n, a, d, c, e, hal, h⟩
      have hx : (0:ℝ) ≤ (a:ℝ)/d := by positivity
      have hy : (0:ℝ) ≤ (c:ℝ)/e := by positivity
      have hag := mo360481_agm _ _ hx hy n
      dsimp only at h
      refine ⟨a, d, c, e, hal, ?_⟩
      rw [abs_lt]
      constructor
      · linarith [h.2, hag.2]
      · linarith [h.1, hag.1]
  · intro _ _
    have hx : (0:ℝ) ≤ (p:ℝ)/q := by positivity
    rw [mo360481_diag _ hx, sub_self, abs_zero]
    exact hε
