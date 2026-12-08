import OMAStatements.S_mo_102903
import Mathlib

open scoped ComplexOrder
open Complex

lemma oma_state {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Nontrivial B]
    (h : B) (hh : 0 ≤ h) :
    ∃ g : B →L[ℂ] ℂ, ‖g‖ ≤ 1 ∧ g 1 = 1 ∧ g h = (‖h‖ : ℂ) := by
  have hnorm : ‖1 + h‖ = 1 + ‖h‖ := by
    apply le_antisymm
    · exact le_trans (norm_add_le _ _) (by rw [norm_one])
    · have h1 : ‖h‖ ∈ spectrum ℝ h := CStarAlgebra.norm_mem_spectrum_of_nonneg hh
      have h2 : 1 + ‖h‖ ∈ spectrum ℝ (1 + h) := by
        have := (spectrum.add_mem_add_iff (a := h) (r := ‖h‖) (s := (1:ℝ))).mpr h1
        simpa [add_comm] using this
      have h3 := spectrum.norm_le_norm_of_mem h2
      exact le_trans (Real.le_norm_self _) h3
  have hne : (1 + h) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    linarith [norm_nonneg h]
  obtain ⟨g, hg1, hg2⟩ := exists_dual_vector ℂ (1 + h) (norm_ne_zero_iff.mpr hne)
  have b1 : ‖g 1‖ ≤ 1 := by
    have := g.le_opNorm (1 : B)
    rwa [hg1, norm_one, one_mul] at this
  have b2 : ‖g h‖ ≤ ‖h‖ := by
    have := g.le_opNorm h
    rwa [hg1, one_mul] at this
  have hs : g 1 + g h = ((1 + ‖h‖ : ℝ) : ℂ) := by
    rw [← map_add, hg2, hnorm]
    rfl
  have hre : (g 1).re + (g h).re = 1 + ‖h‖ := by
    have := congrArg Complex.re hs
    rwa [Complex.add_re, Complex.ofReal_re] at this
  have r1 : (g 1).re ≤ 1 := le_trans (Complex.re_le_norm _) b1
  have r2 : (g h).re ≤ ‖h‖ := le_trans (Complex.re_le_norm _) b2
  have key : ∀ (z : ℂ) (c : ℝ), ‖z‖ ≤ c → z.re = c → z = (c : ℂ) := by
    intro z c hz hzc
    have h1 : ‖z‖ * ‖z‖ = z.re * z.re + z.im * z.im := by
      rw [Complex.norm_mul_self_eq_normSq, Complex.normSq_apply]
    have h2 : ‖z‖ * ‖z‖ ≤ c * c :=
      mul_le_mul hz hz (norm_nonneg _) (le_trans (norm_nonneg _) hz)
    rw [h1, hzc] at h2
    have h3 : z.im * z.im = 0 := le_antisymm (by linarith) (mul_self_nonneg _)
    apply Complex.ext
    · simpa using hzc
    · simpa using mul_self_eq_zero.mp h3
  refine ⟨g, hg1.le, ?_, ?_⟩
  · have := key (g 1) 1 b1 (by linarith)
    simpa using this
  · exact key (g h) ‖h‖ b2 (by linarith)

lemma oma_pos {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Nontrivial B]
    (g : B →L[ℂ] ℂ) (hg : ‖g‖ ≤ 1) (hg1 : g 1 = 1) (k : B) (hk : 0 ≤ k) :
    0 ≤ (g k).re ∧ (g k).im = 0 := by
  have hsa : IsSelfAdjoint k := IsSelfAdjoint.of_nonneg hk
  have bound : ∀ x : B, ‖g x‖ ≤ ‖x‖ := by
    intro x
    exact le_trans (g.le_opNorm x) (by
      have := mul_le_mul_of_nonneg_right hg (norm_nonneg x)
      rwa [one_mul] at this)
  constructor
  · have hle : k ≤ algebraMap ℝ B ‖k‖ := IsSelfAdjoint.le_algebraMap_norm_self hsa
    have h1 : 0 ≤ algebraMap ℝ B ‖k‖ - k := sub_nonneg.mpr hle
    have h2 : algebraMap ℝ B ‖k‖ - k ≤ algebraMap ℝ B ‖k‖ := sub_le_self _ hk
    have h3 := CStarAlgebra.norm_le_norm_of_nonneg_of_le h1 h2
    rw [norm_algebraMap', norm_norm] at h3
    have h4 := le_trans (bound _) h3
    have e : algebraMap ℝ B ‖k‖ = (‖k‖ : ℂ) • (1 : B) := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact (Complex.coe_smul _ _).symm
    rw [e, map_sub, map_smul, hg1, smul_eq_mul, mul_one] at h4
    have h5 := le_trans (Complex.re_le_norm _) h4
    rw [Complex.sub_re, Complex.ofReal_re] at h5
    linarith
  · have main : ∀ t : ℝ, (g k).re * (g k).re + ((g k).im + t) * ((g k).im + t)
        ≤ ‖k‖ * ‖k‖ + t ^ 2 := by
      intro t
      set x : B := k + ((t : ℂ) * I) • (1 : B) with hx
      have hstar : star ((t : ℂ) * I) = -((t : ℂ) * I) := by simp
      have h2 : -((t : ℂ) * I) * ((t : ℂ) * I) = (t : ℂ) ^ 2 := by
        ring_nf
        rw [Complex.I_sq]
        ring
      have hprod : star x * x = k * k + ((t : ℂ) ^ 2) • (1 : B) := by
        rw [hx, star_add, star_smul, star_one, hsa.star_eq, hstar, ← h2]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
        module
      have hx2 : ‖x‖ * ‖x‖ ≤ ‖k‖ * ‖k‖ + t ^ 2 := by
        rw [← CStarRing.norm_star_mul_self, hprod]
        refine le_trans (norm_add_le _ _) (add_le_add (norm_mul_le _ _) ?_)
        rw [norm_smul, norm_one, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hgx : g x = g k + (t : ℂ) * I := by
        rw [hx, map_add, map_smul, hg1, smul_eq_mul, mul_one]
      have h3 : ‖g x‖ * ‖g x‖ ≤ ‖x‖ * ‖x‖ :=
        mul_le_mul (bound x) (bound x) (norm_nonneg _) (norm_nonneg _)
      have h4 := le_trans h3 hx2
      rw [Complex.norm_mul_self_eq_normSq, Complex.normSq_apply, hgx] at h4
      simpa using h4
    by_contra hne
    have := main ((‖k‖ * ‖k‖ + 1) / (2 * (g k).im))
    have e : 2 * (g k).im * ((‖k‖ * ‖k‖ + 1) / (2 * (g k).im)) = ‖k‖ * ‖k‖ + 1 := by
      field_simp
    nlinarith [mul_self_nonneg (g k).re, mul_self_nonneg (g k).im]

lemma oma_unital (B : Type) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Nontrivial B]
    [TopologicalSpace.SeparableSpace B] :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H) (π : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)),
      Function.Injective π := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq B
  have hst : ∀ n, ∃ g : B →L[ℂ] ℂ, ‖g‖ ≤ 1 ∧ g 1 = 1 ∧
      g (star (d n) * d n) = (‖star (d n) * d n‖ : ℂ) :=
    fun n => oma_state _ (star_mul_self_nonneg _)
  choose φ hφ1 hφ2 hφ3 using hst
  have hsum : Summable (fun n => (((1/2 : ℝ) ^ n : ℝ) : ℂ) • φ n) := by
    refine Summable.of_norm_bounded (g := fun n => (1/2 : ℝ) ^ n) summable_geometric_two ?_
    intro n
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left (hφ1 n) (show (0:ℝ) ≤ (1/2)^n by positivity)
    rwa [mul_one] at this
  obtain ⟨F, hF⟩ := hsum
  have hFx : ∀ x : B, HasSum (fun n => (((1/2 : ℝ) ^ n : ℝ) : ℂ) * φ n x) (F x) := by
    intro x
    have := hF.mapL (ContinuousLinearMap.apply ℂ ℂ x)
    simpa using this
  have hre : ∀ x : B, HasSum (fun n => (1/2 : ℝ) ^ n * (φ n x).re) (F x).re := by
    intro x
    have := Complex.hasSum_re (hFx x)
    simpa only [Complex.re_ofReal_mul] using this
  have him : ∀ x : B, HasSum (fun n => (1/2 : ℝ) ^ n * (φ n x).im) (F x).im := by
    intro x
    have := Complex.hasSum_im (hFx x)
    simpa only [Complex.im_ofReal_mul] using this
  have hpos : ∀ x : B, 0 ≤ x → 0 ≤ F x := by
    intro x hx
    have hp := fun n => oma_pos (φ n) (hφ1 n) (hφ2 n) x hx
    rw [Complex.le_def]
    constructor
    · rw [Complex.zero_re]
      exact (hre x).nonneg (fun n => mul_nonneg (by positivity) (hp n).1)
    · rw [Complex.zero_im]
      have h0 : HasSum (fun n => (1/2 : ℝ) ^ n * (φ n x).im) 0 := by
        have e : (fun n => (1/2 : ℝ) ^ n * (φ n x).im) = fun _ => (0:ℝ) := by
          funext n
          rw [(hp n).2, mul_zero]
        rw [e]
        exact hasSum_zero
      exact h0.unique (him x)
  have faithful : ∀ b : B, (F (star b * b)).re = 0 → b = 0 := by
    intro b hb
    have hz : ∀ n, φ n (star b * b) = 0 := by
      intro n
      have hp := fun m => oma_pos (φ m) (hφ1 m) (hφ2 m) _ (star_mul_self_nonneg b)
      have h1 : (1/2 : ℝ) ^ n * (φ n (star b * b)).re ≤ (F (star b * b)).re :=
        le_hasSum (hre _) n (fun m _ => mul_nonneg (by positivity) (hp m).1)
      rw [hb] at h1
      have h2 : (0:ℝ) < (1/2)^n := by positivity
      have h3 : (φ n (star b * b)).re = 0 :=
        le_antisymm (by
          by_contra hc
          have := mul_pos h2 (not_le.mp hc)
          linarith) (hp n).1
      exact Complex.ext h3 (hp n).2
    have hS : ∀ x : B, ‖x‖ * ‖x‖ ≤ ‖star x * x - star b * b‖ := by
      intro x
      refine hd.induction_on x ?_ ?_
      · exact isClosed_le (continuous_norm.mul continuous_norm)
          (((continuous_star.mul continuous_id).sub continuous_const).norm)
      · intro n
        have h1 : φ n (star (d n) * d n - star b * b) = (‖star (d n) * d n‖ : ℂ) := by
          rw [map_sub, hφ3 n, hz n, sub_zero]
        have h2 := (φ n).le_opNorm (star (d n) * d n - star b * b)
        rw [h1, Complex.norm_real, norm_norm, CStarRing.norm_star_mul_self] at h2
        refine le_trans h2 ?_
        have := mul_le_mul_of_nonneg_right (hφ1 n)
          (norm_nonneg (star (d n) * d n - star b * b))
        rwa [one_mul] at this
    have := hS b
    rw [sub_self, norm_zero] at this
    have h0 : ‖b‖ * ‖b‖ = 0 := le_antisymm this (mul_self_nonneg _)
    exact norm_eq_zero.mp (mul_self_eq_zero.mp h0)
  let f : B →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ F.toLinearMap hpos
  have hfF : ∀ x, f x = F x := fun _ => rfl
  let T : B →ₗ[ℂ] f.GNS :=
    (UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := f.PreGNS)).toLinearMap.comp
      f.toPreGNS.toLinearMap
  have hT : ∀ b, T b = ((f.toPreGNS b : f.PreGNS) : f.GNS) := fun _ => rfl
  have hTn : ∀ b, ‖T b‖ = Real.sqrt (F (star b * b)).re := by
    intro b
    rw [hT, UniformSpace.Completion.norm_coe, PositiveLinearMap.preGNS_norm_def]
    simp [hfF]
  have hTc : Continuous T := by
    refine AddMonoidHomClass.continuous_of_bound T (Real.sqrt ‖F‖) (fun b => ?_)
    rw [hTn]
    have h1 : (F (star b * b)).re ≤ ‖F‖ * (‖b‖ * ‖b‖) := by
      refine le_trans (Complex.re_le_norm _) ?_
      have := F.le_opNorm (star b * b)
      rwa [CStarRing.norm_star_mul_self] at this
    refine le_trans (Real.sqrt_le_sqrt h1) ?_
    rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_mul_self (norm_nonneg _)]
  have hTd : DenseRange T := by
    have h1 : DenseRange ((↑) : f.PreGNS → f.GNS) := UniformSpace.Completion.denseRange_coe
    have h2 : Set.range T = Set.range ((↑) : f.PreGNS → f.GNS) := by
      ext y
      constructor
      · rintro ⟨b, rfl⟩
        exact ⟨f.toPreGNS b, rfl⟩
      · rintro ⟨c, rfl⟩
        refine ⟨f.toPreGNS.symm c, ?_⟩
        rw [hT, LinearEquiv.apply_symm_apply]
    unfold DenseRange
    rw [h2]
    exact h1
  have hsep : TopologicalSpace.SeparableSpace f.GNS := hTd.separableSpace hTc
  refine ⟨f.GNS, inferInstance, inferInstance, inferInstance, hsep,
    f.gnsNonUnitalStarAlgHom, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h1 : f.gnsNonUnitalStarAlgHom a ((f.toPreGNS 1 : f.PreGNS) : f.GNS) = 0 := by
    rw [ha]
    rfl
  rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe] at h1
  have h2 : f.leftMulMapPreGNS a (f.toPreGNS 1) = f.toPreGNS a := by
    simp
  rw [h2, ← hT] at h1
  have h3 := hTn a
  rw [h1, norm_zero] at h3
  have h4 : 0 ≤ (F (star a * a)).re := by
    have := (Complex.le_def.mp (hpos _ (star_mul_self_nonneg a))).1
    simpa using this
  exact faithful a ((Real.sqrt_eq_zero h4).mp h3.symm)

theorem OMA.solution : type_of% @OMA.S_mo_102903.main := by
  intro A _ _
  letI : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
  have : TopologicalSpace.SeparableSpace (Unitization ℂ A) := by
    let e := (Unitization.uniformEquivProd (𝕜 := ℂ) (A := A)).toHomeomorph.symm
    exact e.surjective.denseRange.separableSpace e.continuous
  obtain ⟨H, i1, i2, i3, i4, π, hπ⟩ := oma_unital (Unitization ℂ A)
  refine ⟨H, i1, i2, i3, i4, π.comp (Unitization.inrNonUnitalStarAlgHom ℂ A), ?_⟩
  have h1 : Isometry π := NonUnitalStarAlgHom.isometry π hπ
  have h2 : Isometry (fun a : A => (a : Unitization ℂ A)) := Unitization.isometry_inr (𝕜 := ℂ)
  exact h1.comp h2
