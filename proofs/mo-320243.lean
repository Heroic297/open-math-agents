import OMAStatements.S_mo_320243
import Mathlib

namespace OMAHelp320243

open Real

lemma unit_cast (u : ℤˣ) : ((u : ℤ) : ℝ) = 1 ∨ ((u : ℤ) : ℝ) = -1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

lemma unit_sq (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rcases unit_cast u with h | h <;> rw [h] <;> norm_num

def iso {n : ℕ} (e : Fin n → ℤˣ) (k : Fin n → ℤ) :
    EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i => ((e i : ℤ) : ℝ) * x i + 2 * (k i : ℝ))
  invFun y := WithLp.toLp 2 (fun i => ((e i : ℤ) : ℝ) * (y i - 2 * (k i : ℝ)))
  left_inv x := by
    ext i
    show ((e i : ℤ) : ℝ) * ((((e i : ℤ) : ℝ) * x i + 2 * (k i : ℝ)) - 2 * (k i : ℝ)) = x i
    rw [add_sub_cancel_right, ← mul_assoc, unit_sq, one_mul]
  right_inv y := by
    ext i
    show ((e i : ℤ) : ℝ) * (((e i : ℤ) : ℝ) * (y i - 2 * (k i : ℝ))) + 2 * (k i : ℝ) = y i
    rw [← mul_assoc, unit_sq, one_mul, sub_add_cancel]
  isometry_toFun := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    show dist (((e i : ℤ) : ℝ) * x i + 2 * (k i : ℝ))
        (((e i : ℤ) : ℝ) * y i + 2 * (k i : ℝ)) ^ 2 = dist (x i) (y i) ^ 2
    rw [Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    have h := unit_sq (e i)
    linear_combination (x i - y i) ^ 2 * h

lemma iso_apply {n : ℕ} (e : Fin n → ℤˣ) (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : iso e k x i = ((e i : ℤ) : ℝ) * x i + 2 * (k i : ℝ) := rfl

def G (n : ℕ) : Subgroup (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) where
  carrier := {g | ∃ e : Fin n → ℤˣ, ∃ k : Fin n → ℤ, ∏ i, e i = 1 ∧
    ∀ x i, g x i = ((e i : ℤ) : ℝ) * x i + 2 * (k i : ℝ)}
  one_mem' := ⟨fun _ => 1, fun _ => 0, by simp, fun x i => by simp⟩
  mul_mem' := by
    rintro g h ⟨e, k, he, hg⟩ ⟨e', k', he', hh⟩
    refine ⟨fun i => e i * e' i, fun i => k i + (e i : ℤ) * k' i, ?_, fun x i => ?_⟩
    · rw [Finset.prod_mul_distrib, he, he', one_mul]
    · show g (h x) i = _
      rw [hg, hh]
      push_cast
      ring
  inv_mem' := by
    rintro g ⟨e, k, he, hg⟩
    refine ⟨e, fun i => -((e i : ℤ) * k i), he, fun x i => ?_⟩
    have h1 := hg (g⁻¹ x) i
    have h2 : g (g⁻¹ x) = x := g.apply_symm_apply x
    rw [h2] at h1
    have h3 := unit_sq (e i)
    push_cast
    linear_combination (-((e i : ℤ) : ℝ)) * h1 - (g⁻¹ x) i * h3

noncomputable def v {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n+1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => cos (π * x i)) (∏ i, sin (π * x i)))

lemma v_cast {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    v x i.castSucc = cos (π * x i) := by
  simp [v]

lemma v_last {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    v x (Fin.last n) = ∏ i, sin (π * x i) := by
  simp [v]

lemma v_ne {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : v x ≠ 0 := by
  intro h
  have h1 : ∏ i, sin (π * x i) = 0 := by
    rw [← v_last, h]; rfl
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h1
  have h2 : cos (π * x i) = 0 := by
    rw [← v_cast, h]; rfl
  have h3 := sin_sq_add_cos_sq (π * x i)
  rw [hi, h2] at h3
  norm_num at h3

lemma v_cont (n : ℕ) : Continuous (v (n := n)) := by
  unfold v
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  have hc : ∀ i : Fin n, Continuous fun x : EuclideanSpace ℝ (Fin n) => x i :=
    fun i => PiLp.continuous_apply 2 _ i
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Fin.snoc_last]
    exact continuous_finset_prod _ fun i _ =>
      Real.continuous_sin.comp (continuous_const.mul (hc i))
  · simp only [Fin.snoc_castSucc]
    exact Real.continuous_cos.comp (continuous_const.mul (hc i))

noncomputable def F {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n+1)) :=
  ‖v x‖⁻¹ • v x

lemma F_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ‖F x‖ = 1 := by
  have h : ‖v x‖ ≠ 0 := norm_ne_zero_iff.mpr (v_ne x)
  rw [F, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]

lemma F_cont (n : ℕ) : Continuous (F (n := n)) := by
  unfold F
  exact ((v_cont n).norm.inv₀ fun x => norm_ne_zero_iff.mpr (v_ne x)).smul (v_cont n)

lemma trig (u : ℤˣ) (k : ℤ) (t : ℝ) :
    cos (π * (((u : ℤ) : ℝ) * t + 2 * (k : ℝ))) = cos (π * t) ∧
    sin (π * (((u : ℤ) : ℝ) * t + 2 * (k : ℝ))) = ((u : ℤ) : ℝ) * sin (π * t) := by
  have h : π * (((u : ℤ) : ℝ) * t + 2 * (k : ℝ))
      = ((u : ℤ) : ℝ) * (π * t) + (k : ℝ) * (2 * π) := by ring
  rw [h, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  rcases unit_cast u with hu | hu <;> rw [hu] <;> simp

lemma prod_sin {n : ℕ} (e : Fin n → ℤˣ) (k : Fin n → ℤ) (x y : EuclideanSpace ℝ (Fin n))
    (h : ∀ i, y i = ((e i : ℤ) : ℝ) * x i + 2 * (k i : ℝ)) :
    ∏ i, sin (π * y i) = (((∏ i, e i : ℤˣ) : ℤ) : ℝ) * ∏ i, sin (π * x i) := by
  have h1 : (((∏ i, e i : ℤˣ) : ℤ) : ℝ) = ∏ i, ((e i : ℤ) : ℝ) := by
    rw [Units.coe_prod, Int.cast_prod]
  rw [h1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [h i, (trig _ _ _).2]

lemma v_inv {n : ℕ} (e : Fin n → ℤˣ) (k : Fin n → ℤ) (x y : EuclideanSpace ℝ (Fin n))
    (he : ∏ i, e i = 1)
    (h : ∀ i, y i = ((e i : ℤ) : ℝ) * x i + 2 * (k i : ℝ)) : v y = v x := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [v_last, v_last, prod_sin e k x y h, he]
    simp
  · rw [v_cast, v_cast, h i, (trig _ _ _).1]

lemma radial {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (l : ℝ) (h0 : 0 < l) (h1 : l < 1)
    (h : v x = l • v y) : False := by
  have hc : ∀ i, cos (π * x i) = l * cos (π * y i) := by
    intro i
    rw [← v_cast, ← v_cast, h]; rfl
  have hs : ∏ i, sin (π * x i) = l * ∏ i, sin (π * y i) := by
    rw [← v_last, ← v_last, h]; rfl
  have key : ∀ z : EuclideanSpace ℝ (Fin n),
      (∏ i, sin (π * z i)) ^ 2 = ∏ i, (1 - cos (π * z i) ^ 2) := by
    intro z
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => sin_sq _
  have e1 : ∏ i, (1 - (l * cos (π * y i)) ^ 2)
      = l ^ 2 * ∏ i, (1 - cos (π * y i) ^ 2) := by
    rw [← key y, ← mul_pow, ← hs, key x]
    exact Finset.prod_congr rfl fun i _ => by rw [hc i]
  have hl : l ^ 2 < 1 := by nlinarith
  have hpos : 0 < ∏ i, (1 - (l * cos (π * y i)) ^ 2) := by
    refine Finset.prod_pos fun i _ => ?_
    have := cos_sq_le_one (π * y i)
    rw [mul_pow]
    nlinarith [sq_nonneg l]
  have hle : ∏ i, (1 - cos (π * y i) ^ 2) ≤ ∏ i, (1 - (l * cos (π * y i)) ^ 2) := by
    refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
    · have := cos_sq_le_one (π * y i)
      linarith
    · rw [mul_pow]
      nlinarith [sq_nonneg (cos (π * y i))]
  have hnn : 0 ≤ ∏ i, (1 - cos (π * y i) ^ 2) := by
    rw [← key y]; positivity
  nlinarith

lemma F_inj {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (h : F x = F y) : v x = v y := by
  have hx : 0 < ‖v x‖ := norm_pos_iff.mpr (v_ne x)
  have hy : 0 < ‖v y‖ := norm_pos_iff.mpr (v_ne y)
  have h1 : v x = (‖v x‖ * ‖v y‖⁻¹) • v y := by
    have h2 := congrArg (fun w => ‖v x‖ • w) h
    simpa [F, smul_smul, mul_inv_cancel₀ hx.ne'] using h2
  have hl : 0 < ‖v x‖ * ‖v y‖⁻¹ := mul_pos hx (inv_pos.mpr hy)
  rcases lt_trichotomy (‖v x‖ * ‖v y‖⁻¹) 1 with c | c | c
  · exact (radial x y _ hl c h1).elim
  · rw [c, one_smul] at h1
    exact h1
  · have h3 : v y = (‖v x‖ * ‖v y‖⁻¹)⁻¹ • v x := by
      conv_rhs => arg 2; rw [h1]
      rw [smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
    exact (radial y x _ (inv_pos.mpr hl) (inv_lt_one_of_one_lt₀ c) h3).elim

lemma orbit {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (h : v x = v y) :
    ∃ g ∈ G n, g x = y := by
  have hc : ∀ i, ∃ u : ℤˣ, ∃ k : ℤ, y i = ((u : ℤ) : ℝ) * x i + 2 * (k : ℝ) := by
    intro i
    have h1 : cos (π * x i) = cos (π * y i) := by
      rw [← v_cast, ← v_cast, h]
    obtain ⟨k, hk | hk⟩ := cos_eq_cos_iff.mp h1
    · refine ⟨1, k, ?_⟩
      have : π * y i = π * (x i + 2 * (k : ℝ)) := by rw [hk]; ring
      have := mul_left_cancel₀ pi_ne_zero this
      simpa using this
    · refine ⟨-1, k, ?_⟩
      have : π * y i = π * (-x i + 2 * (k : ℝ)) := by rw [hk]; ring
      have := mul_left_cancel₀ pi_ne_zero this
      simpa using this
  choose e k hek using hc
  have main : ∀ (e' : Fin n → ℤˣ) (k' : Fin n → ℤ), ∏ i, e' i = 1 →
      (∀ i, y i = ((e' i : ℤ) : ℝ) * x i + 2 * (k' i : ℝ)) → ∃ g ∈ G n, g x = y := by
    intro e' k' he' hy
    refine ⟨iso e' k', ⟨e', k', he', fun z i => iso_apply e' k' z i⟩, ?_⟩
    ext i
    rw [iso_apply, hy i]
  rcases Int.units_eq_one_or (∏ i, e i) with hp | hp
  · exact main e k hp hek
  · have hs : ∏ i, sin (π * x i) = ∏ i, sin (π * y i) := by
      rw [← v_last, ← v_last, h]
    have h2 := prod_sin e k x y hek
    rw [hp, ← hs] at h2
    have h3 : ∏ i, sin (π * x i) = 0 := by
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h2
      linarith
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp h3
    obtain ⟨m, hm⟩ := sin_eq_zero_iff.mp hj
    have hxj : x j = (m : ℝ) := by
      have : π * x j = π * (m : ℝ) := by rw [← hm]; ring
      exact mul_left_cancel₀ pi_ne_zero this
    refine main (fun i => e i * (if i = j then -1 else 1))
      (fun i => if i = j then k i + (e i : ℤ) * m else k i) ?_ ?_
    · rw [Finset.prod_mul_distrib, hp, Finset.prod_ite_eq']
      simp
    · intro i
      by_cases hi : i = j
      · subst hi
        simp only [if_true]
        rw [hek i, hxj]
        push_cast
        ring
      · simp only [if_neg hi, mul_one]
        exact hek i

lemma F_surj {n : ℕ} (hn : 2 ≤ n) (p : EuclideanSpace ℝ (Fin (n+1))) (hp : ‖p‖ = 1) :
    ∃ x : EuclideanSpace ℝ (Fin n), F x = p := by
  obtain ⟨a, ha⟩ : ∃ a : Fin n → ℝ, ∀ i, a i = p i.castSucc := ⟨_, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = p (Fin.last n) := ⟨_, rfl⟩
  have hl : ∃ l : ℝ, 0 < l ∧ (∀ i, -1 ≤ l * a i ∧ l * a i ≤ 1) ∧
      (l * b) ^ 2 = ∏ i, (1 - (l * a i) ^ 2) := by
    by_cases h0 : ∀ i, a i = 0
    · refine ⟨1, one_pos, fun i => by simp [h0 i], ?_⟩
      have h1 := EuclideanSpace.norm_eq p
      rw [hp, Fin.sum_univ_castSucc] at h1
      simp only [← ha, h0, ← hb, norm_zero] at h1
      have h2 : b ^ 2 = 1 := by
        have h3 := h1.symm
        rw [Real.sqrt_eq_one] at h3
        simpa using h3
      simp [h0, h2]
    · push Not at h0
      obtain ⟨i1, hi1⟩ := h0
      obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => |a i|)
        ⟨i1, Finset.mem_univ _⟩
      have hM : 0 < |a j| := lt_of_lt_of_le (abs_pos.mpr hi1) (hj i1 (Finset.mem_univ _))
      let f : ℝ → ℝ := fun l => (l * b) ^ 2 - ∏ i, (1 - (l * a i) ^ 2)
      have hf : Continuous f := by
        refine ((continuous_id.mul continuous_const).pow 2).sub ?_
        exact continuous_finset_prod _ fun i _ =>
          continuous_const.sub ((continuous_id.mul continuous_const).pow 2)
      have f0 : f 0 = -1 := by simp [f]
      have f1 : 0 ≤ f (|a j|⁻¹) := by
        have hz : ∏ i, (1 - (|a j|⁻¹ * a i) ^ 2) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          rw [mul_pow, inv_pow, sq_abs, inv_mul_cancel₀, sub_self]
          exact pow_ne_zero _ (abs_pos.mp hM)
        simp only [f, hz, sub_zero]
        positivity
      have hmem : (0:ℝ) ∈ Set.Icc (f 0) (f (|a j|⁻¹)) := ⟨by rw [f0]; norm_num, f1⟩
      obtain ⟨l, hlI, hfl⟩ := intermediate_value_Icc (inv_nonneg.mpr hM.le) hf.continuousOn hmem
      have hlpos : 0 < l := by
        rcases lt_or_eq_of_le hlI.1 with c | c
        · exact c
        · rw [← c, f0] at hfl
          norm_num at hfl
      refine ⟨l, hlpos, fun i => ?_, ?_⟩
      · apply abs_le.mp
        rw [abs_mul, abs_of_pos hlpos]
        calc l * |a i| ≤ |a j|⁻¹ * |a j| :=
              mul_le_mul hlI.2 (hj i (Finset.mem_univ _)) (abs_nonneg _)
                (inv_nonneg.mpr hM.le)
          _ = 1 := inv_mul_cancel₀ hM.ne'
      · exact sub_eq_zero.mp hfl
  obtain ⟨l, lpos, lb, leq⟩ := hl
  have hx : ∃ x : EuclideanSpace ℝ (Fin n), (∀ i, cos (π * x i) = l * a i) ∧
      ∏ i, sin (π * x i) = l * b := by
    obtain ⟨t, ht⟩ : ∃ t : Fin n → ℝ, ∀ i, t i = arccos (l * a i) := ⟨_, fun _ => rfl⟩
    have hcos : ∀ i, cos (t i) = l * a i := fun i => by
      rw [ht, cos_arccos (lb i).1 (lb i).2]
    have hsin : ∀ i, 0 ≤ sin (t i) := fun i => by
      rw [ht, sin_arccos]; positivity
    have hsq : (∏ i, sin (t i)) ^ 2 = (l * b) ^ 2 := by
      rw [leq, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => by rw [sin_sq, hcos]
    have hpi : ∀ s : ℝ, π * (s / π) = s := fun s => mul_div_cancel₀ s pi_ne_zero
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with c | c
    · refine ⟨WithLp.toLp 2 (fun i => t i / π), fun i => ?_, ?_⟩
      · show cos (π * (t i / π)) = _
        rw [hpi, hcos]
      · show ∏ i, sin (π * (t i / π)) = _
        simp only [hpi]
        exact c
    · let i0 : Fin n := ⟨0, by omega⟩
      let s : Fin n → ℝ := fun i => if i = i0 then -1 else 1
      have hs : ∀ i, cos (s i * t i) = cos (t i) ∧ sin (s i * t i) = s i * sin (t i) := by
        intro i
        by_cases hi : i = i0 <;> simp [s, hi]
      refine ⟨WithLp.toLp 2 (fun i => s i * t i / π), fun i => ?_, ?_⟩
      · show cos (π * (s i * t i / π)) = _
        rw [hpi, (hs i).1, hcos]
      · show ∏ i, sin (π * (s i * t i / π)) = _
        simp only [hpi, (hs _).2]
        rw [Finset.prod_mul_distrib, c]
        have : ∏ i, s i = -1 := by
          simp only [s]
          rw [Finset.prod_ite_eq']
          simp
        rw [this]
        ring
  obtain ⟨x, x1, x2⟩ := hx
  have hv : v x = l • p := by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [v_last, x2, hb]; rfl
    · rw [v_cast, x1, ha]; rfl
  refine ⟨x, ?_⟩
  rw [F, hv, norm_smul, hp, mul_one, Real.norm_of_nonneg lpos.le, smul_smul,
    inv_mul_cancel₀ lpos.ne', one_smul]

end OMAHelp320243

open OMAHelp320243 in
theorem OMA.solution : type_of% @OMA.S_mo_320243.main := by
  intro n hn
  refine ⟨G n, ?_, ?_⟩
  · intro K L hK hL
    obtain ⟨RK, hRK⟩ := hK.isBounded.exists_norm_le
    obtain ⟨RL, hRL⟩ := hL.isBounded.exists_norm_le
    obtain ⟨N, hN⟩ := exists_nat_ge (RK + RL)
    let T : Set ((Fin n → ℤˣ) × (Fin n → ℤ)) :=
      Set.univ ×ˢ Set.pi Set.univ (fun _ => Set.Icc (-(N:ℤ)) N)
    have hT : T.Finite :=
      Set.finite_univ.prod (Set.Finite.pi fun _ => Set.finite_Icc _ _)
    have hU : (⋃ q ∈ T, {g : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) |
        ∀ x i, g x i = ((q.1 i : ℤ) : ℝ) * x i + 2 * (q.2 i : ℝ)}).Finite := by
      refine hT.biUnion fun q _ => Set.Subsingleton.finite ?_
      intro g hg h hh
      refine IsometryEquiv.ext fun x => ?_
      ext i
      rw [hg x i, hh x i]
    refine hU.subset ?_
    rintro g ⟨⟨e, k, _, hg⟩, z, ⟨x, hxK, rfl⟩, hzL⟩
    refine Set.mem_biUnion (x := (e, k)) ⟨Set.mem_univ _, fun i _ => ?_⟩ hg
    have h1 : |x i| ≤ RK := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le x i).trans (hRK x hxK)
    have h2 : |g x i| ≤ RL := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (g x) i).trans (hRL _ hzL)
    rw [hg x i] at h2
    have h3 : |((e i : ℤ) : ℝ) * x i| = |x i| := by
      rcases unit_cast (e i) with c | c <;> simp [c]
    rw [← h3] at h1
    have a1 := abs_le.mp h1
    have a2 := abs_le.mp h2
    have b1 : -(N:ℝ) ≤ (k i : ℝ) := by linarith [a1.1, a1.2, a2.1, a2.2]
    have b2 : (k i : ℝ) ≤ (N:ℝ) := by linarith [a1.1, a1.2, a2.1, a2.2]
    exact ⟨by exact_mod_cast b1, by exact_mod_cast b2⟩
  · let r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Prop :=
      fun x y => ∃ g ∈ G n, g x = y
    have hmem : ∀ x : EuclideanSpace ℝ (Fin n),
        F x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun x => by
      rw [mem_sphere_zero_iff_norm]
      exact F_norm x
    have hwd : ∀ x y, r x y →
        (⟨F x, hmem x⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
          = ⟨F y, hmem y⟩ := by
      rintro x y ⟨g, ⟨e, k, he, hg⟩, rfl⟩
      have h1 : v (g x) = v x := v_inv e k x (g x) he (hg x)
      apply Subtype.ext
      show F x = F (g x)
      unfold F
      rw [h1]
    let f : Quot r → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
      Quot.lift (fun x => ⟨F x, hmem x⟩) hwd
    have fc : Continuous f := continuous_quot_lift hwd ((F_cont n).subtype_mk hmem)
    have fi : Function.Injective f := by
      intro p q
      induction p using Quot.ind with
      | mk x =>
        induction q using Quot.ind with
        | mk y =>
          intro h
          have h1 : F x = F y := congrArg Subtype.val h
          exact Quot.sound (orbit x y (F_inj x y h1))
    have fs : Function.Surjective f := by
      rintro ⟨p, hp⟩
      obtain ⟨x, hx⟩ := F_surj hn p (mem_sphere_zero_iff_norm.mp hp)
      exact ⟨Quot.mk r x, Subtype.ext hx⟩
    have : CompactSpace (Quot r) := by
      constructor
      have himg : Quot.mk r '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt n)
          = Set.univ := by
        refine Set.eq_univ_of_forall fun q => ?_
        induction q using Quot.ind with
        | mk x =>
          let k : Fin n → ℤ := fun i => -round (x i / 2)
          let g := iso (fun _ => 1) k
          have hg : g ∈ G n :=
            ⟨fun _ => 1, k, by simp, fun z i => iso_apply _ _ z i⟩
          refine ⟨g x, ?_, ?_⟩
          · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
            apply Real.sqrt_le_sqrt
            have h1 : ∀ i, ‖g x i‖ ^ 2 ≤ 1 := by
              intro i
              have h2 : g x i = x i - 2 * (round (x i / 2) : ℝ) := by
                simp only [g, iso_apply, k]
                push_cast
                ring
              have h3 := abs_le.mp (abs_sub_round (x i / 2))
              rw [Real.norm_eq_abs, sq_abs, h2]
              nlinarith [h3.1, h3.2]
            calc ∑ i, ‖g x i‖ ^ 2 ≤ ∑ _i : Fin n, (1:ℝ) := Finset.sum_le_sum fun i _ => h1 i
              _ = n := by simp
          · exact (Quot.sound (show r x (g x) from ⟨g, hg, rfl⟩)).symm
      rw [← himg]
      exact (isCompact_closedBall _ _).image continuous_quot_mk
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨fi, fs⟩) fc⟩
