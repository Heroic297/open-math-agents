import OMAStatements.S_mo_368533
import Mathlib

open Filter Topology
open scoped BigOperators
open OMA.S_mo_368533

namespace Mo368533Aux

def HasCoeffs (z : ℂ) (f : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ᶠ u in 𝓝 (0:ℂ), HasSum (fun n => u ^ n * a n) (f (z + u))

lemma hasCoeffs_iff (z : ℂ) (f : ℂ → ℂ) (a : ℕ → ℂ) :
    HasCoeffs z f a ↔ HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) z := by
  rw [hasFPowerSeriesAt_iff]
  simp [HasCoeffs, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]

lemma coeffs_unique {z : ℂ} {f : ℂ → ℂ} {a b : ℕ → ℂ}
    (ha : HasCoeffs z f a) (hb : HasCoeffs z f b) : a = b := by
  rw [hasCoeffs_iff] at ha hb
  have h := ha.eq_formalMultilinearSeries hb
  funext n
  have := congrArg (fun p => FormalMultilinearSeries.coeff p n) h
  simpa [FormalMultilinearSeries.coeff_ofScalars] using this

lemma coeffs_exist {z : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z) :
    ∃ a, HasCoeffs z f a := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨p.coeff, ?_⟩
  have := hasFPowerSeriesAt_iff.mp hp
  simpa [HasCoeffs, smul_eq_mul] using this

lemma coeffs_mul {z d : ℂ} {f g : ℂ → ℂ} {b : ℕ → ℂ} (hb : HasCoeffs z g b)
    (hfg : ∀ᶠ u in 𝓝 (0:ℂ), f (z + u) = (u - d) * g (z + u)) :
    HasCoeffs z f (fun n => (Nat.casesOn n 0 b : ℂ) - d * b n) := by
  unfold HasCoeffs at *
  filter_upwards [hb, hfg] with u hu hu'
  have h1 : HasSum (fun n => u ^ n * (Nat.casesOn n 0 b : ℂ)) (u * g (z + u)) := by
    have h2 : HasSum (fun n => u ^ (n+1) * b n) (u * g (z + u)) := by
      have := hu.mul_left u
      refine this.congr_fun (fun n => ?_)
      ring
    have h3 := HasSum.zero_add (f := fun n => u ^ n * (Nat.casesOn n 0 b : ℂ)) h2
    simpa using h3
  have h4 := h1.sub (hu.mul_left d)
  rw [hu', sub_mul]
  refine h4.congr_fun (fun n => ?_)
  ring

lemma partial_rel {d : ℂ} (hd : d ≠ 0) (b phi : ℕ → ℂ)
    (h : ∀ n, phi n = (Nat.casesOn n 0 b : ℂ) - d * b n) (m : ℕ) :
    b m * d ^ m = -(1/d) * ∑ j ∈ Finset.range (m+1), phi j * d ^ j := by
  induction m with
  | zero =>
    simp [h 0]
    field_simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, h (m+1)]
    show b (m+1) * d ^ (m+1) = b m * d ^ m + -(1/d) * ((b m - d * b (m+1)) * d ^ (m+1))
    rw [pow_succ]
    field_simp
    ring

lemma cesaro (n : ℕ) (B : ℕ → ℂ) (L : ℂ)
    (h : Tendsto (fun m => B m / (((m+n).choose n : ℕ) : ℂ)) atTop (𝓝 L)) :
    Tendsto (fun m => (∑ j ∈ Finset.range (m+1), B j) / (((m+(n+1)).choose (n+1) : ℕ) : ℂ))
      atTop (𝓝 L) := by
  set g : ℕ → ℝ := fun j => (((j+n).choose n : ℕ) : ℝ) with hg
  set f : ℕ → ℂ := fun j => B j - L * (((j+n).choose n : ℕ) : ℂ) with hf
  have hpos : ∀ j, 0 < (j+n).choose n := fun j => Nat.choose_pos (by omega)
  have hg1 : ∀ j, (1:ℝ) ≤ g j := by
    intro j
    simp only [hg]
    exact_mod_cast hpos j
  have hne : ∀ j, (((j+n).choose n : ℕ) : ℂ) ≠ 0 := by
    intro j
    exact_mod_cast (hpos j).ne'
  have ho : f =o[atTop] g := by
    rw [← Asymptotics.isLittleO_norm_left]
    rw [Asymptotics.isLittleO_iff_tendsto]
    · have h0 : Tendsto (fun m => ‖B m / (((m+n).choose n : ℕ) : ℂ) - L‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp h
      refine h0.congr (fun m => ?_)
      have e : B m / (((m+n).choose n : ℕ) : ℂ) - L = f m / (((m+n).choose n : ℕ) : ℂ) := by
        simp only [hf]
        rw [sub_div, mul_div_assoc, div_self (hne m), mul_one]
      rw [e, norm_div, Complex.norm_natCast]
    · intro j hj
      have := hg1 j
      rw [hj] at this
      norm_num at this
  have hsum : Tendsto (fun N => ∑ i ∈ Finset.range N, g i) atTop atTop := by
    refine tendsto_atTop_mono (fun N => ?_) tendsto_natCast_atTop_atTop
    have := Finset.sum_le_sum (s := Finset.range N) (fun i _ => hg1 i)
    simpa using this
  have key := ho.sum_range (fun j => le_trans zero_le_one (hg1 j)) hsum
  have key2 := (Asymptotics.isLittleO_norm_left.mpr key).tendsto_div_nhds_zero
  have key3 := key2.comp (tendsto_add_atTop_nat 1)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine key3.congr (fun m => ?_)
  have hs : ∑ j ∈ Finset.range (m+1), (j+n).choose n = (m+(n+1)).choose (n+1) := by
    rw [Nat.sum_range_add_choose]
    congr 1
  have hC : (((m+(n+1)).choose (n+1) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show n+1 ≤ m+(n+1) by omega)).ne'
  have hgs : ∑ i ∈ Finset.range (m+1), g i = (((m+(n+1)).choose (n+1) : ℕ) : ℝ) := by
    rw [← hs]
    simp only [hg, Nat.cast_sum]
  have hfs : ∑ i ∈ Finset.range (m+1), f i =
      (∑ j ∈ Finset.range (m+1), B j) - L * (((m+(n+1)).choose (n+1) : ℕ) : ℂ) := by
    rw [← hs]
    simp only [hf, Finset.sum_sub_distrib, Nat.cast_sum, Finset.mul_sum]
  have e : (∑ j ∈ Finset.range (m+1), B j) / (((m+(n+1)).choose (n+1) : ℕ) : ℂ) - L
      = (∑ i ∈ Finset.range (m+1), f i) / (((m+(n+1)).choose (n+1) : ℕ) : ℂ) := by
    rw [hfs, sub_div, mul_div_assoc, div_self hC, mul_one]
  simp only [Function.comp_apply]
  rw [e, norm_div, Complex.norm_natCast, hgs]

lemma ratio (n : ℕ) (B : ℕ → ℂ) (L : ℂ) (hL : L ≠ 0)
    (h : Tendsto (fun m => B m / (((m+n).choose n : ℕ) : ℂ)) atTop (𝓝 L)) :
    Tendsto (fun m => B m / B (m+1)) atTop (𝓝 1) := by
  have h1 := h.comp (tendsto_add_atTop_nat 1)
  have h2 := h.div h1 hL
  rw [div_self hL] at h2
  have h3 : Tendsto (fun m : ℕ => ((m+1 : ℕ) : ℂ) / (((m+1 : ℕ) : ℂ) + (n:ℂ))) atTop (𝓝 1) :=
    (tendsto_natCast_div_add_atTop (n:ℂ)).comp (tendsto_add_atTop_nat 1)
  have h4 := h2.mul h3
  rw [mul_one] at h4
  refine h4.congr (fun m => ?_)
  simp only [Pi.div_apply, Function.comp_apply]
  have c1 : (((m+n).choose n : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show n ≤ m+n by omega)).ne'
  have c2 : (((m+1+n).choose n : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show n ≤ m+1+n by omega)).ne'
  have c3 : ((m+1 : ℕ) : ℂ) + (n:ℂ) ≠ 0 := by
    exact_mod_cast (show m+1+n ≠ 0 by omega)
  have key : (m+n).choose n * (m+1+n) = (m+1+n).choose n * (m+1) := by
    have := Nat.choose_mul_succ_eq (m+n) n
    have e1 : m+n+1 = m+1+n := by omega
    have e2 : m+1+n - n = m+1 := by omega
    rw [e1, e2] at this
    exact this
  have keyC : (((m+n).choose n : ℕ) : ℂ) * (((m+1 : ℕ) : ℂ) + (n:ℂ))
      = (((m+1+n).choose n : ℕ) : ℂ) * ((m+1 : ℕ) : ℂ) := by
    exact_mod_cast key
  by_cases hB : B (m+1) = 0
  · simp [hB]
  · field_simp
    linear_combination (-(B m)) * keyC

lemma diff_sum (m n : ℕ) (hn : n ≤ m) :
    ∑ j ∈ Finset.range (m+1), (-1:ℂ)^j * (m.choose j : ℂ) * (j:ℂ)^n
      = if n = m then (-1:ℂ)^m * (m.factorial : ℂ) else 0 := by
  have h1 := fwdDiff_iter_eq_sum_shift (1:ℂ) (fun x : ℂ => x ^ n) m 0
  have h2 : ∑ j ∈ Finset.range (m+1), (-1:ℂ)^j * (m.choose j : ℂ) * (j:ℂ)^n
      = (-1:ℂ)^m * ((fwdDiff (1:ℂ))^[m] (fun x : ℂ => x ^ n)) 0 := by
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have e : (-1:ℂ)^m * (-1:ℂ)^(m-j) = (-1:ℂ)^j := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj'
      rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, ← mul_pow]
      simp
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one, zero_add]
    push_cast
    rw [← e]
    ring
  rw [h2]
  split_ifs with h
  · subst h
    rw [fwdDiff_iter_eq_factorial]
    simp
  · rw [fwdDiff_iter_pow_eq_zero_of_lt (lt_of_le_of_ne hn h)]
    simp

lemma limit_diff (z : ℂ) (f : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (hp : HasFPowerSeriesAt f p z) (m : ℕ) :
    Tendsto (fun h : ℂ => (∑ j ∈ Finset.range (m+1),
        (-1:ℂ)^j * (m.choose j : ℂ) * f (z + h * (j:ℂ))) / h^m)
      (𝓝[≠] 0) (𝓝 ((-1:ℂ)^m * (m.factorial : ℂ) * p.coeff m)) := by
  set E : ℂ → ℂ := fun y => f (z + y) - p.partialSum (m+1) y with hE
  have hO : E =O[𝓝 0] fun y => ‖y‖^(m+1) := hp.isBigO_sub_partialSum_pow (m+1)
  have hterm : ∀ j : ℕ, Tendsto (fun h : ℂ => E (h * (j:ℂ)) / h^m) (𝓝[≠] 0) (𝓝 0) := by
    intro j
    have ht : Tendsto (fun h : ℂ => h * (j:ℂ)) (𝓝 0) (𝓝 0) := by
      have : Continuous (fun h : ℂ => h * (j:ℂ)) := by fun_prop
      simpa using this.tendsto 0
    have h1 := hO.comp_tendsto ht
    have h2 : (fun h : ℂ => ‖h * (j:ℂ)‖^(m+1)) =O[𝓝 0] fun h : ℂ => h^(m+1) := by
      refine Asymptotics.IsBigO.of_bound ((j:ℝ)^(m+1)) (Eventually.of_forall (fun h => ?_))
      rw [norm_pow, norm_norm, norm_mul, norm_pow, Complex.norm_natCast, mul_pow, mul_comm]
    have h3 : (fun h : ℂ => h^(m+1)) =o[𝓝 0] fun h : ℂ => h^m :=
      Asymptotics.isLittleO_pow_pow (Nat.lt_succ_self m)
    have h4 := (h1.trans h2).trans_isLittleO h3
    exact (h4.mono nhdsWithin_le_nhds).tendsto_div_nhds_zero
  have hrest : Tendsto (fun h : ℂ => ∑ j ∈ Finset.range (m+1),
      (-1:ℂ)^j * (m.choose j : ℂ) * (E (h * (j:ℂ)) / h^m)) (𝓝[≠] 0) (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range (m+1))
      (fun j _ => (hterm j).const_mul ((-1:ℂ)^j * (m.choose j : ℂ)))
    simpa using this
  have := hrest.const_add ((-1:ℂ)^m * (m.factorial : ℂ) * p.coeff m)
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : h ≠ 0 := hh
  have hpoly : ∑ j ∈ Finset.range (m+1),
      (-1:ℂ)^j * (m.choose j : ℂ) * p.partialSum (m+1) (h * (j:ℂ))
      = (-1:ℂ)^m * (m.factorial : ℂ) * p.coeff m * h^m := by
    have e1 : ∀ y : ℂ, p.partialSum (m+1) y = ∑ n ∈ Finset.range (m+1), y^n * p.coeff n := by
      intro y
      unfold FormalMultilinearSeries.partialSum
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul]
    simp only [e1, Finset.mul_sum]
    rw [Finset.sum_comm]
    have e2 : ∀ n ∈ Finset.range (m+1),
        ∑ j ∈ Finset.range (m+1),
          (-1:ℂ)^j * (m.choose j : ℂ) * ((h * (j:ℂ))^n * p.coeff n)
        = if n = m then (-1:ℂ)^m * (m.factorial : ℂ) * p.coeff m * h^m else 0 := by
      intro n hn
      have hn' : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have e3 : ∑ j ∈ Finset.range (m+1),
          (-1:ℂ)^j * (m.choose j : ℂ) * ((h * (j:ℂ))^n * p.coeff n)
          = (h^n * p.coeff n) *
            ∑ j ∈ Finset.range (m+1), (-1:ℂ)^j * (m.choose j : ℂ) * (j:ℂ)^n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [mul_pow]
        ring
      rw [e3, diff_sum m n hn']
      split_ifs with hnm
      · subst hnm
        ring
      · ring
    rw [Finset.sum_congr rfl e2]
    simp
  have hsplit : ∑ j ∈ Finset.range (m+1), (-1:ℂ)^j * (m.choose j : ℂ) * f (z + h * (j:ℂ))
      = (∑ j ∈ Finset.range (m+1),
          (-1:ℂ)^j * (m.choose j : ℂ) * p.partialSum (m+1) (h * (j:ℂ)))
        + ∑ j ∈ Finset.range (m+1), (-1:ℂ)^j * (m.choose j : ℂ) * E (h * (j:ℂ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hE]
    ring
  rw [hsplit, hpoly, add_div, mul_div_cancel_right₀ _ (pow_ne_zero m hh0), Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_div_assoc]

noncomputable def Z1 : ℂ → ℂ := Function.update (fun s => (s-1) * riemannZeta s) 1 1

lemma Z1_ne {w : ℂ} (hw : w ≠ 1) : Z1 w = (w-1) * riemannZeta w := by
  simp [Z1, Function.update_of_ne hw]

lemma Z1_one : Z1 1 = 1 := by simp [Z1]

lemma Z1_diff : Differentiable ℂ Z1 := by
  have hd : ∀ w : ℂ, w ≠ 1 → DifferentiableAt ℂ Z1 w := by
    intro w hw
    have h1 : DifferentiableAt ℂ (fun s => (s-1) * riemannZeta s) w :=
      (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hw)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hw] with s hs
    exact Z1_ne hs
  intro w
  by_cases hw : w = 1
  · subst hw
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact hd s hs
    · unfold Z1
      rw [continuousAt_update_same]
      exact riemannZeta_residue_one
  · exact hd w hw

lemma Z1_zero_iff (w : ℂ) : Z1 w = 0 ↔ IsZetaZero w := by
  unfold IsZetaZero
  by_cases hw : w = 1
  · subst hw
    simp [Z1_one]
  · rw [Z1_ne hw, mul_eq_zero, sub_eq_zero]
    simp [hw]

end Mo368533Aux

open Mo368533Aux

theorem OMA.solution : type_of% @OMA.S_mo_368533.main := by
  intro s ρ z hz hρ hnear
  have hz1 : z ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [z] at this
  have hEz : Z1 z ≠ 0 := fun h => hz ((Z1_zero_iff z).mp h)
  have hEρ : Z1 ρ = 0 := (Z1_zero_iff ρ).mpr hρ
  have hρ1 : ρ ≠ 1 := hρ.1
  set d : ℂ := ρ - z with hddef
  have hd : d ≠ 0 := by
    intro h
    rw [hddef, sub_eq_zero] at h
    rw [h] at hEρ
    exact hEz hEρ
  have hEa : ∀ w, AnalyticAt ℂ Z1 w := fun w => Z1_diff.analyticAt w
  have hne : ¬ ∀ᶠ w in 𝓝 ρ, Z1 w = 0 := by
    intro h
    have hA : AnalyticOnNhd ℂ Z1 Set.univ := fun w _ => hEa w
    have := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ ρ) h
    exact hEz (this (Set.mem_univ z))
  have hiso : ∀ᶠ w in 𝓝[≠] ρ, Z1 w ≠ 0 :=
    (hEa ρ).eventually_eq_zero_or_eventually_ne_zero.resolve_left hne
  have hgap : ∃ r : ℝ, ‖d‖ < r ∧ ∀ w ∈ Metric.ball z r, Z1 w = 0 → w = ρ := by
    by_contra hcon
    have hseq : ∀ n : ℕ, ∃ w, w ∈ Metric.ball z (‖d‖ + 1/((n:ℝ)+1)) ∧ Z1 w = 0 ∧ w ≠ ρ := by
      intro n
      by_contra hn
      apply hcon
      refine ⟨‖d‖ + 1/((n:ℝ)+1), ?_, ?_⟩
      · have : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
        linarith
      · intro w hw h0
        by_contra hwρ
        exact hn ⟨w, hw, h0, hwρ⟩
    choose w hwb hw0 hwρ using hseq
    have hmem : ∀ n, w n ∈ Metric.closedBall z (‖d‖ + 1) := by
      intro n
      have h1 := Metric.mem_ball.mp (hwb n)
      have h2 : 1/((n:ℝ)+1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      exact Metric.mem_closedBall.mpr (by linarith)
    obtain ⟨a, _, φ, hφ, hlim⟩ := (isCompact_closedBall z (‖d‖ + 1)).tendsto_subseq hmem
    have ha0 : Z1 a = 0 := by
      have h1 := (Z1_diff.continuous.tendsto a).comp hlim
      have h2 : Tendsto (fun n => Z1 (w (φ n))) atTop (𝓝 0) := by
        simp only [hw0]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique h1 h2
    have hadist : dist a z ≤ ‖d‖ := by
      have h1 : Tendsto (fun n => dist (w (φ n)) z) atTop (𝓝 (dist a z)) :=
        hlim.dist tendsto_const_nhds
      have h2 : Tendsto (fun n : ℕ => ‖d‖ + 1/((n:ℝ)+1)) atTop (𝓝 (‖d‖ + 0)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.const_add _
      rw [add_zero] at h2
      refine le_of_tendsto_of_tendsto' h1 (h2.comp hφ.tendsto_atTop) (fun n => ?_)
      exact (Metric.mem_ball.mp (hwb (φ n))).le
    have haρ : a = ρ := by
      by_contra h
      have h1 := hnear a ((Z1_zero_iff a).mp ha0) h
      rw [dist_comm, dist_eq_norm] at hadist
      rw [norm_sub_rev z ρ] at h1
      exact absurd h1 (not_lt.mpr hadist)
    rw [haρ] at hlim
    have h3 : Tendsto (fun n => w (φ n)) atTop (𝓝[≠] ρ) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall (fun n => hwρ (φ n))⟩
    obtain ⟨n, hn⟩ := (h3.eventually hiso).exists
    exact hn (hw0 (φ n))
  obtain ⟨r, hr, hball⟩ := hgap
  obtain ⟨k, g, hga, hg0, hgeq⟩ := (hEa ρ).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne
  set G : ℂ → ℂ := Function.update (fun w => Z1 w / (w-ρ)^k) ρ (g ρ) with hGdef
  have hfac : ∀ w, Z1 w = (w-ρ)^k * G w := by
    intro w
    by_cases hw : w = ρ
    · subst hw
      have := hgeq.self_of_nhds
      simpa [hGdef, smul_eq_mul] using this
    · have : (w-ρ)^k ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hw)
      simp only [hGdef, Function.update_of_ne hw]
      field_simp
  have hGρ : G ρ = g ρ := by simp [hGdef]
  have hGd : ∀ w, DifferentiableAt ℂ G w := by
    intro w
    by_cases hw : w = ρ
    · subst hw
      refine hga.differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [hgeq] with u hu
      by_cases hu' : u = w
      · rw [hu', hGρ]
      · have : (u-w)^k ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hu')
        simp only [hGdef, Function.update_of_ne hu']
        rw [hu, smul_eq_mul, mul_div_cancel_left₀ _ this]
    · have h1 : DifferentiableAt ℂ (fun u => Z1 u / (u-ρ)^k) w :=
        (Z1_diff w).div ((differentiableAt_id.sub_const ρ).pow k)
          (pow_ne_zero _ (sub_ne_zero.mpr hw))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hw] with u hu
      simp only [hGdef, Function.update_of_ne hu]
  have hk : k ≠ 0 := by
    intro h
    have := hfac ρ
    rw [hEρ, h, pow_zero, one_mul, hGρ] at this
    exact hg0 this.symm
  have hGne : ∀ w ∈ Metric.ball z r, G w ≠ 0 := by
    intro w hw h0
    have h1 : Z1 w = 0 := by rw [hfac w, h0, mul_zero]
    have h2 := hball w hw h1
    rw [h2, hGρ] at h0
    exact hg0 h0
  set H : ℂ → ℂ := fun w => (w-1) / G w with hHdef
  have hHρ : H ρ ≠ 0 := by
    simp only [hHdef, hGρ]
    exact div_ne_zero (sub_ne_zero.mpr hρ1) hg0
  obtain ⟨r', hr'1, hr'2⟩ := exists_between hr
  have hr'0 : 0 < r' := lt_of_le_of_lt (norm_nonneg d) hr'1
  lift r' to NNReal using hr'0.le
  have hHd : DifferentiableOn ℂ H (Metric.closedBall z r') := by
    intro w hw
    have hw' : w ∈ Metric.ball z r := Metric.closedBall_subset_ball hr'2 hw
    exact ((differentiableAt_id.sub_const 1).div (hGd w) (hGne w hw')).differentiableWithinAt
  have hq := hHd.hasFPowerSeriesOnBall (by exact_mod_cast hr'0)
  set q := cauchyPowerSeries H z r'
  have hHa : AnalyticAt ℂ H z := ⟨q, hq.hasFPowerSeriesAt⟩
  have hqc : HasCoeffs z H q.coeff := by
    have := hasFPowerSeriesAt_iff.mp hq.hasFPowerSeriesAt
    simpa [HasCoeffs, smul_eq_mul] using this
  have hsum : HasSum (fun n => q.coeff n * d^n) (H ρ) := by
    have hmem : d ∈ Metric.eball (0:ℂ) (r' : ENNReal) := by
      rw [Metric.eball_coe, mem_ball_zero_iff]
      exact hr'1
    have := hq.hasSum hmem
    have e : z + d = ρ := by rw [hddef]; ring
    rw [e] at this
    refine this.congr_fun (fun n => ?_)
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
  have hzρ : z - ρ ≠ 0 := by
    intro h
    apply hd
    rw [hddef, ← neg_sub, h, neg_zero]
  set F : ℕ → ℂ → ℂ := fun j w => H w / (w-ρ)^j with hFdef
  have hFa : ∀ j, AnalyticAt ℂ (F j) z := by
    intro j
    exact hHa.div ((analyticAt_id.sub analyticAt_const).pow j) (pow_ne_zero _ hzρ)
  have hrel : ∀ j (a b : ℕ → ℂ), HasCoeffs z (F j) a → HasCoeffs z (F (j+1)) b →
      ∀ m, b m * d^m = -(1/d) * ∑ i ∈ Finset.range (m+1), a i * d^i := by
    intro j a b ha hb m
    have hmul : ∀ᶠ u in 𝓝 (0:ℂ), F j (z + u) = (u - d) * F (j+1) (z + u) := by
      have : ∀ᶠ u in 𝓝 (0:ℂ), u ≠ d := isOpen_ne.mem_nhds (Ne.symm hd)
      filter_upwards [this] with u hu
      have e : z + u - ρ = u - d := by rw [hddef]; ring
      have hud : u - d ≠ 0 := sub_ne_zero.mpr hu
      simp only [hFdef, e]
      rw [pow_succ]
      field_simp
    have h1 := coeffs_mul hb hmul
    have h2 := coeffs_unique ha h1
    exact partial_rel hd b a (fun n => congrFun h2 n) m
  have hmain : ∀ n : ℕ, ∃ a : ℕ → ℂ, HasCoeffs z (F (n+1)) a ∧ ∃ L : ℂ, L ≠ 0 ∧
      Tendsto (fun m => a m * d^m / (((m+n).choose n : ℕ) : ℂ)) atTop (𝓝 L) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨b, hb⟩ := coeffs_exist (hFa 1)
      have h0 : HasCoeffs z (F 0) q.coeff := by
        have e : F 0 = H := by
          funext w
          simp [hFdef]
        rw [e]
        exact hqc
      refine ⟨b, hb, -(1/d) * H ρ, ?_, ?_⟩
      · exact mul_ne_zero (neg_ne_zero.mpr (one_div_ne_zero hd)) hHρ
      · have h1 := (hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul (-(1/d))
        refine h1.congr (fun m => ?_)
        simp only [Function.comp_apply, Nat.choose_zero_right, Nat.cast_one, div_one]
        exact (hrel 0 _ _ h0 hb m).symm
    | succ n ih =>
      obtain ⟨a, ha, L, hL, hlim⟩ := ih
      obtain ⟨b, hb⟩ := coeffs_exist (hFa (n+1+1))
      refine ⟨b, hb, -(1/d) * L, ?_, ?_⟩
      · exact mul_ne_zero (neg_ne_zero.mpr (one_div_ne_zero hd)) hL
      · have h1 := (cesaro n (fun m => a m * d^m) L hlim).const_mul (-(1/d))
        refine h1.congr (fun m => ?_)
        rw [hrel (n+1) a b ha hb m, mul_div_assoc]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  obtain ⟨a, ha, L, hL, hlim⟩ := hmain n
  refine ⟨a, ?_, ?_⟩
  · intro m
    have hf : F (n+1) = fun w => (w-1) / Z1 w := by
      funext w
      simp only [hFdef, hHdef]
      rw [hfac w, div_div, mul_comm]
    have hp := (hasCoeffs_iff _ _ _).mp ha
    have h1 := limit_diff z (F (n+1)) _ hp m
    rw [FormalMultilinearSeries.coeff_ofScalars] at h1
    have hc : Tendsto (fun c : ℝ => (c:ℂ)) (𝓝[≠] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact (Complex.continuous_ofReal.tendsto' 1 1 Complex.ofReal_one).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with c hc
        simpa using hc
    have hh : Tendsto (fun c : ℝ => (c:ℂ) - 1) (𝓝[≠] (1:ℝ)) (𝓝[≠] (0:ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have := (hc.mono_right nhdsWithin_le_nhds).sub_const (1:ℂ)
        simpa using this
      · filter_upwards [hc.eventually self_mem_nhdsWithin] with c hc'
        exact sub_ne_zero.mpr hc'
    have h2 := h1.comp hh
    have h3 := (riemannZeta_residue_one.comp hc).pow m
    have h4 := (h3.mul h2).const_mul ((-1:ℂ)^m / (m.factorial : ℂ))
    have hlimval : (-1:ℂ)^m / (m.factorial : ℂ) *
        (1^m * ((-1:ℂ)^m * (m.factorial : ℂ) * a m)) = a m := by
      have hfact : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      have hsq : (-1:ℂ)^m * (-1:ℂ)^m = 1 := by
        rw [← mul_pow]
        simp
      rw [one_pow, one_mul]
      field_simp
      linear_combination (a m) * hsq
    rw [hlimval] at h4
    refine h4.congr' ?_
    have hnot1 : ∀ᶠ c : ℝ in 𝓝[≠] (1:ℝ), ∀ j ∈ Finset.range (m+1),
        z + ((c:ℂ) - 1) * (j:ℂ) ≠ 1 := by
      rw [eventually_all_finset]
      intro j _
      have ht : Tendsto (fun c : ℝ => z + ((c:ℂ) - 1) * (j:ℂ)) (𝓝 (1:ℝ)) (𝓝 z) := by
        have hcont : Continuous (fun c : ℝ => z + ((c:ℂ) - 1) * (j:ℂ)) := by fun_prop
        simpa using hcont.tendsto 1
      exact (ht.mono_left nhdsWithin_le_nhds).eventually (isOpen_ne.mem_nhds hz1)
    filter_upwards [hnot1, hh.eventually self_mem_nhdsWithin] with c hc1 hc0
    have hc0' : (c:ℂ) - 1 ≠ 0 := hc0
    have hsumeq : ∑ j ∈ Finset.range (m+1),
        (-1:ℂ)^j * (m.choose j : ℂ) * F (n+1) (z + ((c:ℂ) - 1) * (j:ℂ))
        = ∑ j ∈ Finset.range (m+1),
          (-1:ℂ)^j * (m.choose j : ℂ) / riemannZeta (z + ((c:ℂ) - 1) * (j:ℂ)) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hw := hc1 j hj
      rw [hf]
      simp only
      rw [Z1_ne hw, div_mul_cancel_left₀ (sub_ne_zero.mpr hw), ← div_eq_mul_inv]
    simp only [Function.comp_apply, difference]
    rw [hsumeq, mul_pow]
    field_simp
  · intro _
    have h1 := ((ratio n (fun m => a m * d^m) L hL hlim).const_mul d).const_add z
    have e : z + d * 1 = ρ := by rw [hddef]; ring
    rw [e] at h1
    refine h1.congr (fun m => ?_)
    congr 1
    by_cases h0 : a (m+1) = 0
    · simp [h0]
    · rw [pow_succ]
      field_simp
