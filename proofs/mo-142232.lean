import OMAStatements.S_mo_142232
import Mathlib

open MeasureTheory OMA.S_mo_142232

noncomputable def Rr (x y : ℝ) : ℝ := Real.sqrt ((1 - x) ^ 2 + y ^ 2)

noncomputable def Ss (x y : ℝ) : ℝ := Real.sqrt ((Rr x y + (1 - x)) / 2)

noncomputable def Uu (p : ℝ × ℝ) : ℝ := Ss p.1 p.2

lemma Rpos (x y : ℝ) (hx : x < 1) : 0 < Rr x y := by
  have : 0 < 1 - x := by linarith
  unfold Rr
  apply Real.sqrt_pos.2
  positivity

lemma Rsq (x y : ℝ) : Rr x y ^ 2 = (1 - x) ^ 2 + y ^ 2 := by
  unfold Rr
  exact Real.sq_sqrt (by positivity)

lemma Spos (x y : ℝ) (hx : x < 1) : 0 < Ss x y := by
  have h1 := Rpos x y hx
  have : 0 < (Rr x y + (1 - x)) / 2 := by linarith
  exact Real.sqrt_pos.2 this

lemma Rge (x y : ℝ) : |1 - x| ≤ Rr x y := by
  unfold Rr
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg y]

lemma Ssq (x y : ℝ) : Ss x y ^ 2 = (Rr x y + (1 - x)) / 2 := by
  unfold Ss
  apply Real.sq_sqrt
  have := Rge x y
  have := neg_le_abs (1 - x)
  linarith

lemma Rdx (x y : ℝ) (hx : x < 1) :
    HasDerivAt (fun z => Rr z y) (-(1 - x) / Rr x y) x := by
  have hr := Rpos x y hx
  have hne : (1 - x) ^ 2 + y ^ 2 ≠ 0 := by
    rw [← Rsq]; positivity
  have h := ((((hasDerivAt_id x).const_sub 1).pow 2).add_const (y ^ 2)).sqrt hne
  have h' : HasDerivAt (fun z => Rr z y)
      ((2 : ℕ) * (1 - x) ^ (2 - 1) * (-1) / (2 * Rr x y)) x := h
  refine h'.congr_deriv ?_
  norm_num
  try field_simp
  try ring

lemma Rdy (x y : ℝ) (hx : x < 1) :
    HasDerivAt (fun z => Rr x z) (y / Rr x y) y := by
  have hr := Rpos x y hx
  have hne : (1 - x) ^ 2 + y ^ 2 ≠ 0 := by
    rw [← Rsq]; positivity
  have h := (((hasDerivAt_id y).pow 2).const_add ((1 - x) ^ 2)).sqrt hne
  have h' : HasDerivAt (fun z => Rr x z)
      ((2 : ℕ) * y ^ (2 - 1) * 1 / (2 * Rr x y)) y := h
  refine h'.congr_deriv ?_
  norm_num
  try field_simp
  try ring

lemma Sdx (x y : ℝ) (hx : x < 1) :
    HasDerivAt (fun z => Ss z y) (-(Ss x y) / (2 * Rr x y)) x := by
  have hr := Rpos x y hx
  have hs := Spos x y hx
  have hne : (Rr x y + (1 - x)) / 2 ≠ 0 := by
    rw [← Ssq]; positivity
  have h := (((Rdx x y hx).add ((hasDerivAt_id x).const_sub 1)).div_const 2).sqrt hne
  have h' : HasDerivAt (fun z => Ss z y)
      ((-(1 - x) / Rr x y + -1) / 2 / (2 * Ss x y)) x := h
  refine h'.congr_deriv ?_
  have key : (-(1 - x) / Rr x y + -1) / 2 = -(Ss x y ^ 2) / Rr x y := by
    rw [Ssq]
    field_simp
    try ring
  rw [key]
  field_simp
  try ring

lemma Sdy (x y : ℝ) (hx : x < 1) :
    HasDerivAt (fun z => Ss x z) (y / (4 * Rr x y * Ss x y)) y := by
  have hr := Rpos x y hx
  have hs := Spos x y hx
  have hne : (Rr x y + (1 - x)) / 2 ≠ 0 := by
    rw [← Ssq]; positivity
  have h := (((Rdy x y hx).add_const (1 - x)).div_const 2).sqrt hne
  have h' : HasDerivAt (fun z => Ss x z)
      (y / Rr x y / 2 / (2 * Ss x y)) y := h
  refine h'.congr_deriv ?_
  field_simp
  try ring

lemma dxU (x y : ℝ) (hx : x < 1) : dx Uu (x, y) = -(Ss x y) / (2 * Rr x y) :=
  (Sdx x y hx).deriv

lemma dyU (x y : ℝ) (hx : x < 1) : dy Uu (x, y) = y / (4 * Rr x y * Ss x y) :=
  (Sdy x y hx).deriv

lemma dxxU (x y : ℝ) (hx : x < 1) :
    dxx Uu (x, y) = Ss x y * (Rr x y - 2 * (1 - x)) / (4 * Rr x y ^ 3) := by
  have hr := Rpos x y hx
  have hs := Spos x y hx
  have heq : (fun z => dx Uu (z, y)) =ᶠ[nhds x] (fun z => -(Ss z y) / (2 * Rr z y)) := by
    filter_upwards [Iio_mem_nhds hx] with z hz
    exact dxU z y hz
  have hne : 2 * Rr x y ≠ 0 := by positivity
  have h := ((Sdx x y hx).neg).div ((Rdx x y hx).const_mul 2) hne
  have h' : HasDerivAt (fun z => -(Ss z y) / (2 * Rr z y))
      ((-(-(Ss x y) / (2 * Rr x y)) * (2 * Rr x y) - -(Ss x y) * (2 * (-(1 - x) / Rr x y)))
        / (2 * Rr x y) ^ 2) x := h
  show deriv (fun z => dx Uu (z, y)) x = _
  rw [heq.deriv_eq, h'.deriv]
  field_simp
  try ring

lemma dyyU (x y : ℝ) (hx : x < 1) :
    dyy Uu (x, y) = (1 * (4 * Rr x y * Ss x y) - y * (4 * (y / Rr x y) * Ss x y
        + 4 * Rr x y * (y / (4 * Rr x y * Ss x y)))) / (4 * Rr x y * Ss x y) ^ 2 := by
  have hr := Rpos x y hx
  have hs := Spos x y hx
  have heq : (fun z => dy Uu (x, z)) = (fun z => z / (4 * Rr x z * Ss x z)) := by
    funext z
    exact dyU x z hx
  have hne : 4 * Rr x y * Ss x y ≠ 0 := by positivity
  have h := (hasDerivAt_id y).div (((Rdy x y hx).const_mul 4).mul (Sdy x y hx)) hne
  have h' : HasDerivAt (fun z => z / (4 * Rr x z * Ss x z))
      ((1 * (4 * Rr x y * Ss x y) - y * (4 * (y / Rr x y) * Ss x y
        + 4 * Rr x y * (y / (4 * Rr x y * Ss x y)))) / (4 * Rr x y * Ss x y) ^ 2) y := h
  show deriv (fun z => dy Uu (x, z)) y = _
  rw [heq, h'.deriv]

lemma harm (x y : ℝ) (hx : x < 1) : dxx Uu (x, y) + dyy Uu (x, y) = 0 := by
  have hr := Rpos x y hx
  have hs := Spos x y hx
  rw [dxxU x y hx, dyyU x y hx]
  have hS := Ssq x y
  have hy : y ^ 2 = Rr x y ^ 2 - (1 - x) ^ 2 := by rw [Rsq]; ring
  generalize Rr x y = r at *
  generalize Ss x y = s at *
  have e : s * (r - 2 * (1 - x)) / (4 * r ^ 3)
      + (1 * (4 * r * s) - y * (4 * (y / r) * s + 4 * r * (y / (4 * r * s)))) / (4 * r * s) ^ 2
      = (4 * (s ^ 2) ^ 2 * (r - 2 * (1 - x)) + 4 * r ^ 2 * s ^ 2 - 4 * y ^ 2 * s ^ 2 - y ^ 2 * r)
        / (16 * r ^ 3 * s ^ 3) := by
    field_simp
    try ring
  have n : 4 * (s ^ 2) ^ 2 * (r - 2 * (1 - x)) + 4 * r ^ 2 * s ^ 2 - 4 * y ^ 2 * s ^ 2
      - y ^ 2 * r = 0 := by
    rw [hS, hy]; ring
  rw [e, n, zero_div]

lemma grad (x y : ℝ) (hx : x < 1) :
    dx Uu (x, y) ^ 2 + dy Uu (x, y) ^ 2 = (1 / 4) * (Rr x y)⁻¹ := by
  have hr := Rpos x y hx
  have hs := Spos x y hx
  rw [dxU x y hx, dyU x y hx]
  have hS := Ssq x y
  have hy : y ^ 2 = Rr x y ^ 2 - (1 - x) ^ 2 := by rw [Rsq]; ring
  generalize Rr x y = r at *
  generalize Ss x y = s at *
  have e : (-s / (2 * r)) ^ 2 + (y / (4 * r * s)) ^ 2
      = (4 * (s ^ 2) ^ 2 + y ^ 2) / (16 * r ^ 2 * s ^ 2) := by
    field_simp
    try ring
  have n : 4 * (s ^ 2) ^ 2 + y ^ 2 = 4 * r * s ^ 2 := by
    rw [hS, hy]; ring
  rw [e, n]
  field_simp
  try ring

lemma disk_lt (p : ℝ × ℝ) (hp : p ∈ openDisk) : p.1 < 1 := by
  have h : p.1 ^ 2 + p.2 ^ 2 < 1 := hp
  nlinarith [sq_nonneg p.2, sq_nonneg (p.1 - 1)]

lemma Ucont : Continuous Uu := by
  unfold Uu Ss Rr
  fun_prop

lemma sqrtInt (b : ℝ) (hb : 0 ≤ b) :
    IntervalIntegrable (fun t : ℝ => (Real.sqrt t)⁻¹) volume 0 b := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b)
    (r := -(1 / 2)) (by norm_num)
  refine h.congr ?_
  intro t ht
  rw [Set.uIoc_of_le hb] at ht
  show t ^ (-(1 / 2) : ℝ) = (Real.sqrt t)⁻¹
  rw [Real.sqrt_eq_rpow, Real.rpow_neg ht.1.le]

lemma sqrtInt_sub (c : ℝ) (hc : 0 ≤ c) :
    IntervalIntegrable (fun t : ℝ => (Real.sqrt (c - t))⁻¹) volume 0 c := by
  have h := (sqrtInt c hc).comp_sub_left c
  rw [sub_zero, sub_self] at h
  exact h.symm

lemma xInt : IntegrableOn (fun t : ℝ => (Real.sqrt (1 - t))⁻¹) (Set.Icc (-1) 1) := by
  have h := (sqrtInt 2 (by norm_num)).comp_sub_left 1
  have e1 : (1 : ℝ) - 0 = 1 := by norm_num
  have e2 : (1 : ℝ) - 2 = -1 := by norm_num
  rw [e1, e2] at h
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1 h.symm

lemma yInt : IntegrableOn (fun t : ℝ => (Real.sqrt |t|)⁻¹) (Set.Icc (-1) 1) := by
  have h1 : IntervalIntegrable (fun t : ℝ => (Real.sqrt |t|)⁻¹) volume 0 1 := by
    refine (sqrtInt 1 (by norm_num)).congr ?_
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    show (Real.sqrt t)⁻¹ = (Real.sqrt |t|)⁻¹
    rw [abs_of_pos ht.1]
  have h2 : IntervalIntegrable (fun t : ℝ => (Real.sqrt |t|)⁻¹) volume (-1) 0 := by
    have h := h1.comp_sub_left 0
    have e0 : (0 : ℝ) - 0 = 0 := by norm_num
    have e1 : (0 : ℝ) - 1 = -1 := by norm_num
    rw [e0, e1] at h
    simp only [zero_sub, abs_neg] at h
    exact h.symm
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1 (h2.trans h1)

lemma prodInt (f g : ℝ → ℝ) (s t : Set ℝ) (hf : IntegrableOn f s) (hg : IntegrableOn g t) :
    IntegrableOn (fun z : ℝ × ℝ => f z.1 * g z.2) (s ×ˢ t) := by
  unfold IntegrableOn
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact Integrable.mul_prod hf hg

lemma ae_fst (c : ℝ) : ∀ᵐ p : ℝ × ℝ, p.1 ≠ c := by
  rw [ae_iff]
  have e : {a : ℝ × ℝ | ¬a.1 ≠ c} = ({c} : Set ℝ) ×ˢ Set.univ := by
    ext p; simp
  rw [e, Measure.volume_eq_prod, Measure.prod_prod]
  simp

lemma ae_snd (c : ℝ) : ∀ᵐ p : ℝ × ℝ, p.2 ≠ c := by
  rw [ae_iff]
  have e : {a : ℝ × ℝ | ¬a.2 ≠ c} = Set.univ ×ˢ ({c} : Set ℝ) := by
    ext p; simp
  rw [e, Measure.volume_eq_prod, Measure.prod_prod]
  simp

lemma openDisk_open : IsOpen openDisk :=
  isOpen_lt (f := fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) (g := fun _ => (1 : ℝ))
    (by fun_prop) continuous_const

lemma disk_sub : openDisk ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
  intro p hp
  have h : p.1 ^ 2 + p.2 ^ 2 < 1 := hp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    nlinarith [sq_nonneg p.1, sq_nonneg p.2, sq_nonneg (p.1 - 1), sq_nonneg (p.1 + 1),
      sq_nonneg (p.2 - 1), sq_nonneg (p.2 + 1)]

lemma invR_int : IntegrableOn (fun p : ℝ × ℝ => (Rr p.1 p.2)⁻¹) openDisk := by
  have hg := (prodInt _ _ _ _ xInt yInt).mono_set disk_sub
  refine Integrable.mono' hg ?_ ?_
  · have : Measurable (fun p : ℝ × ℝ => (Rr p.1 p.2)⁻¹) := by
      unfold Rr; fun_prop
    exact this.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem openDisk_open.measurableSet,
      ae_restrict_of_ae (ae_snd 0)] with p hp hy
    have hx := disk_lt p hp
    have hr := Rpos p.1 p.2 hx
    have ha : 0 < 1 - p.1 := by linarith
    have hb : 0 < |p.2| := abs_pos.2 hy
    rw [Real.norm_of_nonneg (inv_nonneg.2 hr.le), ← mul_inv]
    apply inv_anti₀ (mul_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hb))
    rw [← Real.sqrt_mul ha.le]
    unfold Rr
    apply Real.sqrt_le_sqrt
    have h2 := sq_abs p.2
    nlinarith [sq_nonneg (1 - p.1 - |p.2|), mul_pos ha hb]

lemma H1_int : IntegrableOn
    (fun p : ℝ × ℝ => (Uu p) ^ 2 + (dx Uu p) ^ 2 + (dy Uu p) ^ 2) openDisk := by
  have h1 : IntegrableOn (fun p => (Uu p) ^ 2) openDisk := by
    have hc : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :=
      isCompact_Icc.prod isCompact_Icc
    exact ((Ucont.pow 2).continuousOn.integrableOn_compact hc).mono_set disk_sub
  have h2 := h1.add (invR_int.const_mul (1 / 4))
  refine IntegrableOn.congr_fun h2 ?_ openDisk_open.measurableSet
  intro p hp
  have h := grad p.1 p.2 (disk_lt p hp)
  simp only [Prod.mk.eta] at h
  simp only [Pi.add_apply]
  rw [← h]
  ring

noncomputable def Hh (θ : ℝ) : ℝ := (Real.sqrt (Real.sin (θ / 2)))⁻¹

lemma sin_half_pos (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 2 * Real.pi) : 0 < Real.sin (θ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

lemma inv_sqrt_le (s t : ℝ) (ht : 0 < t) (h : t / Real.pi ≤ s) :
    (Real.sqrt s)⁻¹ ≤ 2 * (Real.sqrt t)⁻¹ := by
  have hpi := Real.pi_pos
  have h4 := Real.pi_le_four
  have h1 : t / 4 ≤ s := le_trans (div_le_div_of_nonneg_left ht.le hpi h4) h
  have h2 : Real.sqrt t / 2 ≤ Real.sqrt s := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, Real.sq_sqrt ht.le]
    linarith
  have h3 : 0 < Real.sqrt t / 2 := by
    have := Real.sqrt_pos.2 ht
    positivity
  have := inv_anti₀ h3 h2
  rw [inv_div] at this
  rw [← div_eq_mul_inv]
  exact this

lemma H_int : IntegrableOn Hh (Set.Icc 0 (2 * Real.pi)) := by
  have hpi := Real.pi_pos
  have h2 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hg : IntegrableOn (fun t => 2 * ((Real.sqrt t)⁻¹ + (Real.sqrt (2 * Real.pi - t))⁻¹))
      (Set.Icc 0 (2 * Real.pi)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h2).1
      (((sqrtInt _ h2).add (sqrtInt_sub _ h2)).const_mul 2)
  refine Integrable.mono' hg ?_ ?_
  · have : Measurable Hh := by
      unfold Hh; fun_prop
    exact this.aestronglyMeasurable
  · have n0 : ∀ᵐ t : ℝ, t ≠ 0 := Measure.ae_ne volume 0
    have n1 : ∀ᵐ t : ℝ, t ≠ 2 * Real.pi := Measure.ae_ne volume _
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae n0,
      ae_restrict_of_ae n1] with t ht h0 h1
    have t0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
    have t1 : t < 2 * Real.pi := lt_of_le_of_ne ht.2 h1
    have t2 : 0 < 2 * Real.pi - t := by linarith
    unfold Hh
    rw [Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    have a0 : 0 ≤ (Real.sqrt t)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    have a1 : 0 ≤ (Real.sqrt (2 * Real.pi - t))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    rcases le_total t Real.pi with h | h
    · have j := Real.mul_le_sin (x := t / 2) (by linarith) (by linarith)
      have e : 2 / Real.pi * (t / 2) = t / Real.pi := by field_simp
      rw [e] at j
      have := inv_sqrt_le _ _ t0 j
      linarith
    · have j := Real.mul_le_sin (x := Real.pi - t / 2) (by linarith) (by linarith)
      have e : 2 / Real.pi * (Real.pi - t / 2) = (2 * Real.pi - t) / Real.pi := by
        field_simp
        try ring
      rw [e, Real.sin_pi_sub] at j
      have := inv_sqrt_le _ _ t2 j
      linarith

lemma chord (a b : ℝ) : (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2
    = 4 * (Real.sin ((a - b) / 2)) ^ 2 := by
  have h1 := Real.sin_sq_add_cos_sq a
  have h2 := Real.sin_sq_add_cos_sq b
  have h3 := Real.cos_sub a b
  have h4 := Real.cos_two_mul ((a - b) / 2)
  have e : 2 * ((a - b) / 2) = a - b := by ring
  rw [e] at h4
  have h5 := Real.sin_sq_add_cos_sq ((a - b) / 2)
  nlinarith

lemma bdry (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 2 * Real.pi) :
    ∃ u v : ℝ, u = Uu (Real.cos θ, Real.sin θ) ∧ 0 < u ∧ |v| ≤ u ∧
      u ^ 2 - v ^ 2 = 1 - Real.cos θ ∧ 2 * u * v = Real.sin θ ∧
      u ^ 2 + v ^ 2 = 2 * Real.sin (θ / 2) := by
  have hs := sin_half_pos θ h0 h1
  have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h4 := Real.cos_two_mul (θ / 2)
    have e : 2 * (θ / 2) = θ := by ring
    rw [e] at h4
    have h5 := Real.sin_sq_add_cos_sq (θ / 2)
    nlinarith
  have hx : Real.cos θ < 1 := by nlinarith [mul_pos hs hs]
  have hR : Rr (Real.cos θ) (Real.sin θ) = 2 * Real.sin (θ / 2) := by
    unfold Rr
    have h5 := Real.sin_sq_add_cos_sq θ
    have : (1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
      nlinarith
    rw [this]
    exact Real.sqrt_sq (by linarith)
  have hS := Ssq (Real.cos θ) (Real.sin θ)
  have hp := Spos (Real.cos θ) (Real.sin θ) hx
  have hy : Real.sin θ ^ 2 = Rr (Real.cos θ) (Real.sin θ) ^ 2 - (1 - Real.cos θ) ^ 2 := by
    rw [Rsq]; ring
  have main : ∀ r u y c : ℝ, 0 < u → u ^ 2 = (r + (1 - c)) / 2 → y ^ 2 = r ^ 2 - (1 - c) ^ 2 →
      0 ≤ 1 - c →
      ∃ v : ℝ, |v| ≤ u ∧ u ^ 2 - v ^ 2 = 1 - c ∧ 2 * u * v = y ∧ u ^ 2 + v ^ 2 = r := by
    intro r u y c hu hS hy hc1
    have huv : 2 * u * (y / (2 * u)) = y := by field_simp
    have hv2 : (y / (2 * u)) ^ 2 = (r - (1 - c)) / 2 := by
      have e : (y / (2 * u)) ^ 2 = y ^ 2 / (4 * u ^ 2) := by
        rw [div_pow]; ring
      have hu2 : 0 < u ^ 2 := by positivity
      rw [e, div_eq_iff (by positivity), hy, hS]
      ring
    refine ⟨y / (2 * u), ?_, ?_, huv, ?_⟩
    · apply abs_le_of_sq_le_sq _ hu.le
      rw [hv2, hS]
      linarith
    · rw [hv2, hS]; ring
    · rw [hv2, hS]; ring
  obtain ⟨v, m1, m2, m3, m4⟩ := main _ _ _ _ hp hS hy (by linarith)
  exact ⟨Ss (Real.cos θ) (Real.sin θ), v, rfl, hp, m1, m2, m3, m4.trans hR⟩

lemma quot (a b : ℝ) (a0 : 0 < a) (a1 : a < 2 * Real.pi) (b0 : 0 < b) (b1 : b < 2 * Real.pi) :
    (Uu (Real.cos a, Real.sin a) - Uu (Real.cos b, Real.sin b)) ^ 2 /
      (4 * (Real.sin ((a - b) / 2)) ^ 2) ≤ Hh a * Hh b := by
  have sa := sin_half_pos a a0 a1
  have sb := sin_half_pos b b0 b1
  obtain ⟨u, v, hu, up, uv, e1, e2, e3⟩ := bdry a a0 a1
  obtain ⟨w, z, hw, wp, wz, f1, f2, f3⟩ := bdry b b0 b1
  rw [← hu, ← hw]
  have hH : Hh a * Hh b = (Real.sqrt (Real.sin (a / 2)) * Real.sqrt (Real.sin (b / 2)))⁻¹ := by
    unfold Hh; rw [mul_inv]
  have pa := Real.sqrt_pos.2 sa
  have pb := Real.sqrt_pos.2 sb
  rcases eq_or_lt_of_le (show 0 ≤ 4 * (Real.sin ((a - b) / 2)) ^ 2 by positivity) with hD | hD
  · rw [← hD, div_zero, hH]
    positivity
  have hid : 4 * (Real.sin ((a - b) / 2)) ^ 2
      = ((u - w) ^ 2 + (v - z) ^ 2) * ((u + w) ^ 2 + (v + z) ^ 2) := by
    rw [← chord a b]
    have c1 : Real.cos a = 1 - (u ^ 2 - v ^ 2) := by linarith
    have c2 : Real.cos b = 1 - (w ^ 2 - z ^ 2) := by linarith
    rw [c1, c2, ← e2, ← f2]
    ring
  have hcross : 0 ≤ u * w + v * z := by
    have : |v * z| ≤ u * w := by
      rw [abs_mul]
      exact mul_le_mul uv wz (abs_nonneg _) up.le
    have := neg_le_of_abs_le this
    linarith
  have hsum : 2 * Real.sin (a / 2) + 2 * Real.sin (b / 2) ≤ (u + w) ^ 2 + (v + z) ^ 2 := by
    nlinarith
  have hgm : Real.sqrt (Real.sin (a / 2)) * Real.sqrt (Real.sin (b / 2))
      ≤ 2 * Real.sin (a / 2) + 2 * Real.sin (b / 2) := by
    have q1 := Real.sq_sqrt sa.le
    have q2 := Real.sq_sqrt sb.le
    nlinarith [sq_nonneg (Real.sqrt (Real.sin (a / 2)) - Real.sqrt (Real.sin (b / 2)))]
  rw [hH, inv_eq_one_div, div_le_div_iff₀ hD (mul_pos pa pb), one_mul, hid]
  apply mul_le_mul
  · nlinarith [sq_nonneg (v - z)]
  · exact le_trans hgm hsum
  · positivity
  · positivity

lemma gag_int : IntegrableOn
    (fun q : ℝ × ℝ =>
      (Uu (Real.cos q.1, Real.sin q.1) - Uu (Real.cos q.2, Real.sin q.2)) ^ 2 /
        (4 * (Real.sin ((q.1 - q.2) / 2)) ^ 2))
    (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  have hg := prodInt _ _ _ _ H_int H_int
  refine Integrable.mono' hg ?_ ?_
  · have : Measurable (fun q : ℝ × ℝ =>
        (Uu (Real.cos q.1, Real.sin q.1) - Uu (Real.cos q.2, Real.sin q.2)) ^ 2 /
          (4 * (Real.sin ((q.1 - q.2) / 2)) ^ 2)) := by
      have m1 : Measurable (fun q : ℝ × ℝ => Uu (Real.cos q.1, Real.sin q.1)) :=
        (Ucont.comp (by fun_prop : Continuous
          (fun q : ℝ × ℝ => (Real.cos q.1, Real.sin q.1)))).measurable
      have m2 : Measurable (fun q : ℝ × ℝ => Uu (Real.cos q.2, Real.sin q.2)) :=
        (Ucont.comp (by fun_prop : Continuous
          (fun q : ℝ × ℝ => (Real.cos q.2, Real.sin q.2)))).measurable
      have m3 : Measurable (fun q : ℝ × ℝ => 4 * (Real.sin ((q.1 - q.2) / 2)) ^ 2) := by
        fun_prop
      exact ((m1.sub m2).pow_const 2).div m3
    exact this.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc),
      ae_restrict_of_ae (ae_fst 0), ae_restrict_of_ae (ae_fst (2 * Real.pi)),
      ae_restrict_of_ae (ae_snd 0), ae_restrict_of_ae (ae_snd (2 * Real.pi))]
      with q hq h1 h2 h3 h4
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _)
      (mul_nonneg (by norm_num) (sq_nonneg _)))]
    exact quot q.1 q.2 (lt_of_le_of_ne hq.1.1 (Ne.symm h1)) (lt_of_le_of_ne hq.1.2 h2)
      (lt_of_le_of_ne hq.2.1 (Ne.symm h3)) (lt_of_le_of_ne hq.2.2 h4)

lemma lower (x y t : ℝ) (t0 : 0 < t) (ta : t ≤ 1 - x) (tb : 1 - x ≤ 2 * t)
    (hy : y ^ 2 ≤ t ^ 2) (hx : x < 1) :
    1 / (4096 * t ^ 3) ≤ (dxx Uu (x, y)) ^ 2 := by
  have hr := Rpos x y hx
  have hR := Rsq x y
  have hS := Ssq x y
  rw [dxxU x y hx]
  have e : (Ss x y * (Rr x y - 2 * (1 - x)) / (4 * Rr x y ^ 3)) ^ 2
      = Ss x y ^ 2 * (Rr x y - 2 * (1 - x)) ^ 2 / (16 * (Rr x y ^ 2) ^ 3) := by
    rw [div_pow]; ring
  rw [e, hS]
  have a0 : 0 < 1 - x := by linarith
  have main : ∀ r a : ℝ, 0 < r → 0 < a → r ^ 2 = a ^ 2 + y ^ 2 → t ≤ a → a ≤ 2 * t →
      1 / (4096 * t ^ 3) ≤ (r + a) / 2 * (r - 2 * a) ^ 2 / (16 * (r ^ 2) ^ 3) := by
    intro r a hr a0 hR ta tb
    have hya : y ^ 2 ≤ a ^ 2 := le_trans hy (pow_le_pow_left₀ t0.le ta 2)
    have r1 : a ≤ r := by nlinarith [sq_nonneg y]
    have r2 : r ≤ 3 / 2 * a := by nlinarith
    have r3 : r ^ 2 ≤ 2 * a ^ 2 := by linarith
    have n1 : a ≤ (r + a) / 2 := by linarith
    have n2 : (a / 2) ^ 2 ≤ (r - 2 * a) ^ 2 := by
      have : (a / 2) ^ 2 ≤ (2 * a - r) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith
    have d1 : (r ^ 2) ^ 3 ≤ (2 * a ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) r3 3
    have step1 : 1 / (4096 * t ^ 3) ≤ 1 / (512 * a ^ 3) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : a ^ 3 ≤ (2 * t) ^ 3 := pow_le_pow_left₀ a0.le tb 3
      nlinarith
    have step2 : 1 / (512 * a ^ 3) = a * (a / 2) ^ 2 / (16 * (2 * a ^ 2) ^ 3) := by
      field_simp
      try ring
    refine le_trans step1 (step2.le.trans ?_)
    have hr2 : 0 < (r ^ 2) ^ 3 := by positivity
    apply div_le_div₀
    · exact mul_nonneg (by linarith) (sq_nonneg _)
    · exact mul_le_mul n1 n2 (sq_nonneg _) (by linarith)
    · positivity
    · linarith
  exact main _ _ hr a0 hR ta tb

lemma not_int : ¬ IntegrableOn (fun p : ℝ × ℝ => (dxx Uu p) ^ 2) openDisk := by
  intro h
  obtain ⟨C, hC⟩ : ∃ C, C = ∫ p in openDisk, (dxx Uu p) ^ 2 := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by
    rw [hC]; exact integral_nonneg (fun p => sq_nonneg _)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min (1 / 8) (1 / (4096 * (C + 1))) := ⟨_, rfl⟩
  have t0 : 0 < t := by
    rw [ht]; exact lt_min (by norm_num) (by positivity)
  have t8 : t ≤ 1 / 8 := ht ▸ min_le_left _ _
  have tC : t ≤ 1 / (4096 * (C + 1)) := ht ▸ min_le_right _ _
  obtain ⟨B, hB⟩ : ∃ B : Set (ℝ × ℝ), B = Set.Icc (1 - 2 * t) (1 - t) ×ˢ Set.Icc (-t) t :=
    ⟨_, rfl⟩
  have Bm : MeasurableSet B := by
    rw [hB]; exact measurableSet_Icc.prod measurableSet_Icc
  have Bc : IsCompact B := by
    rw [hB]; exact isCompact_Icc.prod isCompact_Icc
  have key : ∀ p ∈ B, p ∈ openDisk ∧ 1 / (4096 * t ^ 3) ≤ (dxx Uu p) ^ 2 := by
    intro p hp
    rw [hB] at hp
    obtain ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩ := hp
    have hy : p.2 ^ 2 ≤ t ^ 2 := sq_le_sq' y1 y2
    have hx : p.1 < 1 := by linarith
    refine ⟨?_, ?_⟩
    · show p.1 ^ 2 + p.2 ^ 2 < 1
      have : t ^ 2 ≤ (1 - p.1) ^ 2 := pow_le_pow_left₀ t0.le (by linarith) 2
      nlinarith [mul_pos (show 0 < 1 - p.1 by linarith) (show 0 < 2 * p.1 - 1 by linarith)]
    · exact lower p.1 p.2 t t0 (by linarith) (by linarith) hy hx
  have sub : B ⊆ openDisk := fun p hp => (key p hp).1
  have i1 : (∫ p in B, (dxx Uu p) ^ 2) ≤ ∫ p in openDisk, (dxx Uu p) ^ 2 :=
    setIntegral_mono_set h (ae_of_all _ (fun p => sq_nonneg _))
      (HasSubset.Subset.eventuallyLE sub)
  have i2 : (∫ _p in B, 1 / (4096 * t ^ 3)) ≤ ∫ p in B, (dxx Uu p) ^ 2 :=
    setIntegral_mono_on (continuousOn_const.integrableOn_compact Bc) (h.mono_set sub) Bm
      (fun p hp => (key p hp).2)
  have vol : volume.real B = t * (2 * t) := by
    have v1 : volume.real (Set.Icc (1 - 2 * t) (1 - t)) = t := by
      rw [Real.volume_real_Icc_of_le (by linarith)]; ring
    have v2 : volume.real (Set.Icc (-t) t) = 2 * t := by
      rw [Real.volume_real_Icc_of_le (by linarith)]; ring
    rw [hB, Measure.volume_eq_prod, measureReal_prod_prod, v1, v2]
  rw [setIntegral_const, vol, smul_eq_mul] at i2
  have e : t * (2 * t) * (1 / (4096 * t ^ 3)) = 1 / (2048 * t) := by
    field_simp
    try ring
  rw [e] at i2
  have le : 1 / (2048 * t) ≤ C := hC ▸ le_trans i2 i1
  rw [div_le_iff₀ (by positivity)] at le
  rw [le_div_iff₀ (by positivity)] at tC
  nlinarith [mul_le_mul_of_nonneg_left tC C0]

theorem OMA.solution : type_of% @OMA.S_mo_142232.main := by
  refine ⟨Uu, Ucont.continuousOn, ?_, ?_, H1_int, ?_, gag_int, not_int⟩
  · intro p hp
    have hx := disk_lt p hp
    have hr := Rpos p.1 p.2 hx
    have hs := Spos p.1 p.2 hx
    have n1 : (1 - p.1) ^ 2 + p.2 ^ 2 ≠ 0 := by
      rw [← Rsq]; positivity
    have n2 : (Real.sqrt ((1 - p.1) ^ 2 + p.2 ^ 2) + (1 - p.1)) / 2 ≠ 0 := by
      have : (Rr p.1 p.2 + (1 - p.1)) / 2 ≠ 0 := by
        rw [← Ssq]; positivity
      exact this
    apply ContDiffAt.contDiffWithinAt
    have c0 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : ℝ × ℝ => 1 - q.1) p :=
      contDiffAt_const.sub contDiffAt_fst
    have c1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun q : ℝ × ℝ => (1 - q.1) ^ 2 + q.2 ^ 2) p :=
      (c0.pow 2).add (contDiffAt_snd.pow 2)
    have c2 := ((c1.sqrt n1).add c0).div_const 2
    exact c2.sqrt n2
  · intro p hp
    exact harm p.1 p.2 (disk_lt p hp)
  · have hc : Continuous (fun θ : ℝ => (Uu (Real.cos θ, Real.sin θ)) ^ 2) :=
      (Ucont.comp (by fun_prop : Continuous (fun θ : ℝ => (Real.cos θ, Real.sin θ)))).pow 2
    exact hc.continuousOn.integrableOn_compact isCompact_Icc
