import OMAStatements.S_mo_374083
import Mathlib

open OMA.S_mo_374083 Filter

lemma mo_mono (x : ℝ) (hx : 1 < x) (u : ℕ → ℝ)
    (hu : ∀ k, u (k+2) = u (k+1) + u k / x ^ (2*k+3))
    (h0 : 0 ≤ u 0) (h1 : u 0 ≤ u 1) : ∀ k, 0 ≤ u k ∧ u k ≤ u (k+1) := by
  have hx0 : 0 < x := by linarith
  intro k
  induction k with
  | zero => exact ⟨h0, h1⟩
  | succ n ih =>
    refine ⟨le_trans ih.1 ih.2, ?_⟩
    rw [hu n]
    have : 0 ≤ u n / x ^ (2*n+3) := div_nonneg ih.1 (pow_pos hx0 _).le
    linarith

lemma mo_conv (x : ℝ) (hx : 1 < x) (u : ℕ → ℝ)
    (hu : ∀ k, u (k+2) = u (k+1) + u k / x ^ (2*k+3))
    (h0 : 0 ≤ u 0) (h1 : u 0 ≤ u 1) : ∃ L, Tendsto u atTop (nhds L) ∧ ∀ k, u k ≤ L := by
  have hx0 : 0 < x := by linarith
  have hm := mo_mono x hx u hu h0 h1
  have hmono : Monotone u := monotone_nat_of_le_succ (fun n => (hm n).2)
  have hr0 : 0 ≤ x⁻¹ := (inv_pos.mpr hx0).le
  have hr1 : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have hb : ∀ k, u (k+1) ≤ u 1 * Real.exp (∑ i ∈ Finset.range k, x⁻¹ ^ i) := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      have hpow : (x ^ (2*n+3))⁻¹ ≤ x⁻¹ ^ n := by
        rw [inv_pow]
        have : x ^ n ≤ x ^ (2*n+3) := pow_le_pow_right₀ hx.le (by omega)
        exact inv_anti₀ (pow_pos hx0 _) this
      have hstep : u (n+2) ≤ u (n+1) * Real.exp (x⁻¹ ^ n) := by
        have ha : u n / x ^ (2*n+3) ≤ u (n+1) * x⁻¹ ^ n := by
          rw [div_eq_mul_inv]
          exact mul_le_mul (hm n).2 hpow (inv_nonneg.mpr (pow_pos hx0 _).le) (hm (n+1)).1
        have he : x⁻¹ ^ n + 1 ≤ Real.exp (x⁻¹ ^ n) := Real.add_one_le_exp _
        have := mul_le_mul_of_nonneg_left he (hm (n+1)).1
        rw [hu n]
        nlinarith
      rw [Finset.sum_range_succ, Real.exp_add, ← mul_assoc]
      exact le_trans hstep (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)
  have hbdd : BddAbove (Set.range u) := by
    refine ⟨u 1 * Real.exp ((1 - x⁻¹)⁻¹), ?_⟩
    rintro y ⟨k, rfl⟩
    have hs : ∑ i ∈ Finset.range k, x⁻¹ ^ i ≤ (1 - x⁻¹)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hr0 hr1]
      exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun i _ => pow_nonneg hr0 i)
    refine le_trans (hm k).2 (le_trans (hb k) ?_)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (hm 1).1
  have ht := tendsto_atTop_ciSup hmono hbdd
  exact ⟨_, ht, fun k => hmono.ge_of_tendsto ht k⟩

theorem OMA.solution : type_of% @OMA.S_mo_374083.main := by
  intro x hx
  have hx0 : 0 < x := by linarith
  have hxne : x ≠ 0 := ne_of_gt hx0
  have he : ∀ k : ℕ, (k+2)*(k+2+1)/2 = (k+1)*(k+1+1)/2 + (k+2) := by
    intro k
    have : (k+2)*(k+2+1) = (k+1)*(k+1+1) + (k+2)*2 := by ring
    rw [this, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]
  have he' : ∀ k : ℕ, (k+2)*(k+2+1)/2 = k*(k+1)/2 + (2*k+3) := by
    intro k
    have : (k+2)*(k+2+1) = k*(k+1) + (2*k+3)*2 := by ring
    rw [this, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]
  have key : ∀ (U : ℕ → ℝ), (∀ k, U (k+2) = x^(k+2) * U (k+1) + U k) →
      ∀ k, U (k+2) / x ^ ((k+2)*(k+2+1)/2)
        = U (k+1) / x ^ ((k+1)*(k+1+1)/2) + (U k / x ^ (k*(k+1)/2)) / x ^ (2*k+3) := by
    intro U hU k
    have first : x^(k+2) * U (k+1) / x ^ ((k+2)*(k+2+1)/2)
        = U (k+1) / x ^ ((k+1)*(k+1+1)/2) := by
      have hs : x ^ ((k+2)*(k+2+1)/2) = x^(k+2) * x ^ ((k+1)*(k+1+1)/2) := by
        rw [he k, ← pow_add, Nat.add_comm]
      rw [hs]
      exact mul_div_mul_left _ _ (pow_ne_zero _ hxne)
    have second : U k / x ^ ((k+2)*(k+2+1)/2)
        = (U k / x ^ (k*(k+1)/2)) / x ^ (2*k+3) := by
      have hs : x ^ ((k+2)*(k+2+1)/2) = x ^ (k*(k+1)/2) * x ^ (2*k+3) := by
        rw [he' k, ← pow_add]
      rw [hs, div_div]
    rw [hU k, add_div, first, second]
  let p : ℕ → ℝ := fun k => P k x / x ^ (k*(k+1)/2)
  let q : ℕ → ℝ := fun k => Q k x / x ^ (k*(k+1)/2)
  have hp : ∀ k, p (k+2) = p (k+1) + p k / x ^ (2*k+3) :=
    key (fun k => P k x) (fun k => by simp only [P])
  have hq : ∀ k, q (k+2) = q (k+1) + q k / x ^ (2*k+3) :=
    key (fun k => Q k x) (fun k => by simp only [Q])
  have p0 : p 0 = 1 := by simp [p, P]
  have q0 : q 0 = 1 := by simp [q, Q]
  have p1 : p 1 = 1 + x⁻¹ := by
    have : p 1 = (x+1)/x := by simp [p, P]
    rw [this, add_div, div_self hxne, one_div]
  have q1 : q 1 = 1 := by
    have : q 1 = x/x := by simp [q, Q]
    rw [this, div_self hxne]
  have hinv : 0 < x⁻¹ := inv_pos.mpr hx0
  obtain ⟨M, hM, _⟩ := mo_conv x hx p hp (by rw [p0]; norm_num) (by rw [p0, p1]; linarith)
  obtain ⟨L, hL, hLle⟩ := mo_conv x hx q hq (by rw [q0]; norm_num) (by rw [q0, q1])
  have hL1 : 1 ≤ L := by
    have := hLle 0
    rwa [q0] at this
  have hLpos : 0 < L := by linarith
  let d : ℕ → ℝ := fun k => p (k+1) - q (k+1)
  have hd : ∀ k, d (k+2) = d (k+1) + d k / x ^ (2*(k+1)+3) := by
    intro k
    have h1 : p (k+2+1) = p (k+2) + p (k+1) / x ^ (2*(k+1)+3) := hp (k+1)
    have h2 : q (k+2+1) = q (k+2) + q (k+1) / x ^ (2*(k+1)+3) := hq (k+1)
    show p (k+2+1) - q (k+2+1)
      = (p (k+2) - q (k+2)) + (p (k+1) - q (k+1)) / x ^ (2*(k+1)+3)
    rw [h1, h2]
    ring
  have d0 : d 0 = x⁻¹ := by
    show p 1 - q 1 = x⁻¹
    rw [p1, q1]
    ring
  have d1 : d 1 = x⁻¹ := by
    have h1 : p 2 = p 1 + p 0 / x ^ (2*0+3) := hp 0
    have h2 : q 2 = q 1 + q 0 / x ^ (2*0+3) := hq 0
    show p 2 - q 2 = x⁻¹
    rw [h1, h2, p0, q0, p1, q1]
    ring
  have dge : ∀ k, x⁻¹ ≤ d k ∧ x⁻¹ ≤ d (k+1) := by
    intro k
    induction k with
    | zero => exact ⟨d0.ge, d1.ge⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [hd n]
      have : 0 ≤ d n / x ^ (2*(n+1)+3) :=
        div_nonneg (le_trans hinv.le ih.1) (pow_pos hx0 _).le
      linarith [ih.2]
  have hdlim : Tendsto d atTop (nhds (M - L)) :=
    (hM.sub hL).comp (tendsto_add_atTop_nat 1)
  have hML : x⁻¹ ≤ M - L := ge_of_tendsto' hdlim (fun k => (dge k).1)
  have hMpos : 0 < M := by linarith
  have hR : 1 < M / L := by
    rw [one_lt_div hLpos]
    linarith
  refine ⟨L, M / L, hL1, hR, ?_, hL, ?_, ?_⟩
  · have h := hM.div hL (ne_of_gt hLpos)
    refine h.congr (fun k => ?_)
    show (P k x / x ^ (k*(k+1)/2)) / (Q k x / x ^ (k*(k+1)/2)) = P k x / Q k x
    exact div_div_div_cancel_right₀ (pow_ne_zero _ hxne) _ _
  · have h := hM.div_const (M / L)
    have e : M / (M / L) = L := div_div_cancel₀ (ne_of_gt hMpos)
    rw [e] at h
    refine h.congr (fun k => ?_)
    show (P k x / x ^ (k*(k+1)/2)) / (M / L) = P k x / (M / L * x ^ (k*(k+1)/2))
    rw [div_div, mul_comm]
  · have e : x * L * (M / L - 1) = x * (M - L) := by
      rw [mul_assoc, mul_sub, mul_one, mul_div_cancel₀ M (ne_of_gt hLpos)]
    rw [e]
    rw [← tendsto_add_atTop_iff_nat 1]
    refine (hdlim.const_mul x).congr (fun n => ?_)
    have h1 : (n+1)*(n+1+1)/2 = n*(n+1+2)/2 + 1 := by
      have : (n+1)*(n+1+1) = n*(n+1+2) + 1*2 := by ring
      rw [this, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]
    have h2 : (n+1-1)*(n+1+2)/2 = n*(n+1+2)/2 := by
      rw [Nat.add_sub_cancel]
    show x * (P (n+1) x / x ^ ((n+1)*(n+1+1)/2) - Q (n+1) x / x ^ ((n+1)*(n+1+1)/2))
      = (P (n+1) x - Q (n+1) x) / x ^ ((n+1-1)*(n+1+2)/2)
    rw [h1, h2, ← sub_div, pow_succ, mul_comm (x ^ (n*(n+1+2)/2)) x, ← mul_div_assoc,
      mul_div_mul_left _ _ hxne]
