import OMAStatements.S_mo_166285
import Mathlib

open Filter
open scoped Topology
open OMA.S_mo_166285

lemma oma_radius_spec (a : ℕ → ℝ) (n : ℕ) :
    ∀ k > n, |a k| * (2 * (radius a n : ℝ)) ^ k ≤ 1 := by
  classical
  unfold radius
  have h0 : 0 ∈ (Finset.range (n + 1)).filter (fun (r : ℕ) =>
      ∀ k > n, |a k| * (2 * (r : ℝ)) ^ k ≤ 1) := by
    rw [Finset.mem_filter]
    refine ⟨by simp, fun k hk => ?_⟩
    have : k ≠ 0 := by omega
    simp [this]
  obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_sup _ ⟨0, h0⟩ id
  rw [he]
  exact (Finset.mem_filter.1 hx).2

lemma oma_le_radius (a : ℕ → ℝ) (n r : ℕ) (hr : r ≤ n)
    (h : ∀ k > n, |a k| * (2 * (r : ℝ)) ^ k ≤ 1) : r ≤ radius a n := by
  classical
  unfold radius
  have hm : r ∈ (Finset.range (n + 1)).filter (fun (r : ℕ) =>
      ∀ k > n, |a k| * (2 * (r : ℝ)) ^ k ≤ 1) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_range.2 (by omega), h⟩
  exact Finset.le_sup (f := id) hm

theorem OMA.solution : type_of% @OMA.S_mo_166285.main := by
  intro a L hs hlim
  have hR : Tendsto (fun n => radius a n) atTop atTop := by
    rw [tendsto_atTop]
    intro r
    have h0 := (hs (2 * (r : ℝ))).tendsto_atTop_zero
    have h1 : Tendsto (fun k => |a k * (2 * (r : ℝ)) ^ k|) atTop (𝓝 0) := by
      simpa using h0.abs
    have h2 : ∀ᶠ k in atTop, |a k * (2 * (r : ℝ)) ^ k| ≤ 1 :=
      h1.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
    obtain ⟨N, hN⟩ := eventually_atTop.1 h2
    refine eventually_atTop.2 ⟨max N r, fun n hn => ?_⟩
    have hNn : N ≤ n := le_trans (le_max_left _ _) hn
    have hrn : r ≤ n := le_trans (le_max_right _ _) hn
    apply oma_le_radius a n r hrn
    intro k hk
    have h3 := hN k (by omega)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * (r : ℝ)) ^ k)] at h3
    exact h3
  have hf : Tendsto (fun n => ∑' k, a k * (radius a n : ℝ) ^ k) atTop (𝓝 L) :=
    hlim.comp (tendsto_natCast_atTop_atTop.comp hR)
  have hd : Tendsto (fun n => approximation a n - ∑' k, a k * (radius a n : ℝ) ^ k)
      atTop (𝓝 0) := by
    have hg : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine squeeze_zero_norm (fun n => ?_) hg
    have hsplit := (hs (radius a n : ℝ)).sum_add_tsum_nat_add (n + 1)
    have heq : approximation a n - ∑' k, a k * (radius a n : ℝ) ^ k
        = -(∑' k, a (k + (n + 1)) * (radius a n : ℝ) ^ (k + (n + 1))) := by
      unfold approximation
      rw [← hsplit]
      ring
    rw [heq, norm_neg]
    have hgeo : HasSum (fun k : ℕ => ((1 : ℝ) / 2) ^ (k + (n + 1))) (((1 : ℝ) / 2) ^ n) := by
      have h := hasSum_geometric_two.mul_right (((1 : ℝ) / 2) ^ (n + 1))
      have e1 : (2 : ℝ) * ((1 : ℝ) / 2) ^ (n + 1) = ((1 : ℝ) / 2) ^ n := by
        rw [pow_succ]; ring
      rw [e1] at h
      simpa only [← pow_add] using h
    refine tsum_of_norm_bounded hgeo (fun k => ?_)
    have h1 := oma_radius_spec a n (k + (n + 1)) (by omega)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (radius a n : ℝ) ^ (k + (n + 1)))]
    have e2 : |a (k + (n + 1))| * (radius a n : ℝ) ^ (k + (n + 1))
        = (|a (k + (n + 1))| * (2 * (radius a n : ℝ)) ^ (k + (n + 1)))
          * ((1 : ℝ) / 2) ^ (k + (n + 1)) := by
      rw [mul_assoc, ← mul_pow]
      congr 2
      ring
    rw [e2]
    exact mul_le_of_le_one_left (by positivity) h1
  have := hd.add hf
  simpa using this
