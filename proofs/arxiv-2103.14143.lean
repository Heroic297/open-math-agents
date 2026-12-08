import OMAStatements.S_arxiv_2103_14143
import Mathlib

open OMA.S_arxiv_2103_14143

lemma aux_coeff (n : ℕ) (hn : 4 ≤ n) :
    (4:ℝ) ≤ n ∧ 0 < (n:ℝ)^2 - 4*n + 5 ∧ 0 < (n:ℝ)^2 - 5*n + 5 := by
  have h : (4:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨h, ?_, ?_⟩
  · nlinarith
  · nlinarith

lemma aux_mono (n : ℕ) (hn : 4 ≤ n) (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) :
    f n x < f n y := by
  obtain ⟨h, hb, _⟩ := aux_coeff n hn
  have h1 : 0 < ((n:ℝ) - 2) * (x + y) + ((n:ℝ)^2 - 4*n + 5) := by
    have : 0 ≤ ((n:ℝ) - 2) * (x + y) := mul_nonneg (by linarith) (by linarith)
    linarith
  have h2 := mul_pos (sub_pos.mpr hxy) h1
  have h3 : f n y - f n x
      = (y - x) * (((n:ℝ) - 2) * (x + y) + ((n:ℝ)^2 - 4*n + 5)) := by
    unfold f; ring
  linarith

lemma aux_f1 (n : ℕ) : f n 1 = 2 * (n:ℝ) - 2 := by
  unfold f; ring

lemma aux_lt_one (n : ℕ) (hn : 4 ≤ n) (γ : ℝ) (h0 : f n γ = 0) : γ < 1 := by
  obtain ⟨h, _, _⟩ := aux_coeff n hn
  by_contra hc
  have hc' : 1 ≤ γ := not_lt.mp hc
  rcases eq_or_lt_of_le hc' with he | hl
  · rw [← he, aux_f1] at h0
    linarith
  · have := aux_mono n hn 1 γ (by norm_num) hl
    rw [aux_f1, h0] at this
    linarith

lemma aux_bounds (n : ℕ) (hn : 4 ≤ n) (γ : ℝ) (hg : 0 < γ) (h0 : f n γ = 0) :
    2 ≤ ((n:ℝ) - 1) * (1 - γ) ∧ ((n:ℝ) - 2) * (1 - γ) ≤ 2 := by
  obtain ⟨h, _, _⟩ := aux_coeff n hn
  have h1 := aux_lt_one n hn γ h0
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 1 - γ := ⟨_, rfl⟩
  have hd0 : 0 < d := by linarith
  have hd1 : d < 1 := by linarith
  have hγ : γ = 1 - d := by linarith
  have key : ((n:ℝ) - 1)^2 * d - ((n:ℝ) - 2) * d^2 = 2 * (n:ℝ) - 2 := by
    have : f n γ = 2 * (n:ℝ) - 2 - (((n:ℝ) - 1)^2 * d - ((n:ℝ) - 2) * d^2) := by
      rw [hγ]; unfold f; ring
    linarith
  rw [← hd]
  have hn1 : (0:ℝ) < (n:ℝ) - 1 := by linarith
  constructor
  · have hsq : 0 ≤ ((n:ℝ) - 2) * d^2 := mul_nonneg (by linarith) (sq_nonneg d)
    have h2 : ((n:ℝ) - 1) * 2 ≤ ((n:ℝ) - 1) * (((n:ℝ) - 1) * d) := by nlinarith
    exact le_of_mul_le_mul_left h2 hn1
  · have hdd : d^2 ≤ d := by nlinarith
    have hsq : ((n:ℝ) - 2) * d^2 ≤ ((n:ℝ) - 1) * d :=
      mul_le_mul (by linarith) hdd (sq_nonneg d) (by linarith)
    have h2 : ((n:ℝ) - 1) * (((n:ℝ) - 2) * d) ≤ ((n:ℝ) - 1) * 2 := by nlinarith
    exact le_of_mul_le_mul_left h2 hn1

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_14143.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨h, hb, hc⟩ := aux_coeff n hn
    refine ⟨?_, fun γ _ h0 => aux_lt_one n hn γ h0⟩
    have hcont : Continuous (f n) := by
      unfold f; fun_prop
    have hf0 : f n 0 < 0 := by
      have : f n 0 = -((n:ℝ)^2 - 5*n + 5) := by unfold f; ring
      linarith
    have hf1 : 0 < f n 1 := by
      rw [aux_f1]; linarith
    have hmem : (0:ℝ) ∈ Set.Icc (f n 0) (f n 1) := ⟨hf0.le, hf1.le⟩
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc (zero_le_one' ℝ) hcont.continuousOn hmem
    have hxpos : 0 < x := by
      rcases eq_or_lt_of_le hx.1 with he | hl
      · rw [← he] at hx0
        linarith
      · exact hl
    refine ⟨x, ⟨hxpos, hx0⟩, ?_⟩
    rintro y ⟨hy, hy0⟩
    rcases lt_trichotomy y x with hlt | heq | hgt
    · have := aux_mono n hn y x hy.le hlt
      linarith
    · exact heq
    · have := aux_mono n hn x y hxpos.le hgt
      linarith
  · intro n hn γ γ' hg h0 hg' h0'
    obtain ⟨h, _, _⟩ := aux_coeff n hn
    have h1 := aux_lt_one n hn γ h0
    have hb := (aux_bounds n hn γ hg h0).1
    have hdiff : f (n+1) γ = f n γ + (γ^2 + (2*(n:ℝ) - 3) * γ - (2*(n:ℝ) - 4)) := by
      unfold f; push_cast; ring
    have hneg : f (n+1) γ < 0 := by
      have hsq : (1 - γ)^2 ≤ 1 - γ := by nlinarith
      have e : γ^2 + (2*(n:ℝ) - 3) * γ - (2*(n:ℝ) - 4)
          = 2 - 2 * (((n:ℝ) - 1) * (1 - γ)) - (1 - γ) + (1 - γ)^2 := by ring
      rw [hdiff, h0, e]
      linarith
    by_contra hc
    have hle : γ' ≤ γ := not_lt.mp hc
    rcases eq_or_lt_of_le hle with he | hl
    · rw [he] at h0'
      linarith
    · have := aux_mono (n+1) (by omega) γ' γ hg'.le hl
      linarith
  · intro s hs
    have hlow : Filter.Tendsto (fun n : ℕ => 1 - 2 / ((n:ℝ) - 2)) Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (n:ℝ) - 2) Filter.atTop Filter.atTop := by
        have := Filter.tendsto_atTop_add_const_right Filter.atTop (-2 : ℝ)
          (tendsto_natCast_atTop_atTop (R := ℝ))
        simpa [sub_eq_add_neg] using this
      have h2 : Filter.Tendsto (fun n : ℕ => 2 / ((n:ℝ) - 2)) Filter.atTop (nhds 0) :=
        Filter.Tendsto.div_atTop tendsto_const_nhds h1
      have h3 := (tendsto_const_nhds (x := (1:ℝ)) (f := Filter.atTop (α := ℕ))).sub h2
      simpa using h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
      obtain ⟨h, _, _⟩ := aux_coeff n hn
      have hb := (aux_bounds n hn (s n) (hs n hn).1 (hs n hn).2).2
      have h2 : (0:ℝ) < (n:ℝ) - 2 := by linarith
      have : 1 - s n ≤ 2 / ((n:ℝ) - 2) := by
        rw [le_div_iff₀ h2]
        linarith
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
      exact (aux_lt_one n hn (s n) (hs n hn).2).le
  · intro γ hg
    constructor
    · have e : f 2 γ = γ + 1 := by
        unfold f; push_cast; ring
      rw [e]
      exact ne_of_gt (by linarith)
    · have e : f 3 γ = (γ + 1)^2 := by
        unfold f; push_cast; ring
      rw [e]
      exact ne_of_gt (by positivity)
