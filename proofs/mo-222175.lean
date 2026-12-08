import OMAStatements.S_mo_222175
import Mathlib

open OMA.S_mo_222175
open scoped ContDiff Topology Matrix ComplexOrder
open Complex

section Levi

variable {E E' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedSpace ℂ E'] [IsScalarTower ℝ ℂ E']

noncomputable def D2o (f : E → ℝ) (z u v : E) : ℝ := fderiv ℝ (fderiv ℝ f) z u v

noncomputable def levio (f : E → ℝ) (z u v : E) : ℂ :=
  (((D2o f z u v + D2o f z (I • u) (I • v) : ℝ) : ℂ)
    + I * ((D2o f z (I • u) v - D2o f z u (I • v) : ℝ) : ℂ)) / 4

lemma two_ne_inf : (2 : WithTop ℕ∞) ≠ ∞ := by
  intro h
  have h' : ((2 : ℕ∞) : WithTop ℕ∞) = ((⊤ : ℕ∞) : WithTop ℕ∞) := h
  have h'' := WithTop.coe_injective h'
  exact (ENat.coe_ne_top 2) h''

lemma two_le_inf : (2 : WithTop ℕ∞) ≤ ∞ := by
  show ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  exact WithTop.coe_le_coe.2 le_top

lemma levi_comp (f : E' → ℝ) (F : E → E') (z u v : E)
    (hf : ContDiffAt ℝ 2 f (F z)) (hF : ContDiffAt ℂ 2 F z) :
    levio (f ∘ F) z u v = levio f (F z) (fderiv ℂ F z u) (fderiv ℂ F z v) := by
  have h1 : fderiv ℝ (f ∘ F) =ᶠ[𝓝 z]
      fun y => (fderiv ℝ f (F y)).comp ((fderiv ℂ F y).restrictScalars ℝ) := by
    have a : ∀ᶠ y in 𝓝 z, ContDiffAt ℂ 2 F y := hF.eventually two_ne_inf
    have b : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 f (F y) :=
      hF.continuousAt.eventually (hf.eventually two_ne_inf)
    filter_upwards [a, b] with y hy hfy
    have hFy : HasFDerivAt F ((fderiv ℂ F y).restrictScalars ℝ) y :=
      (hy.differentiableAt (by norm_num)).hasFDerivAt.restrictScalars ℝ
    exact ((hfy.differentiableAt (by norm_num)).hasFDerivAt.comp y hFy).fderiv
  have hFz : HasFDerivAt F ((fderiv ℂ F z).restrictScalars ℝ) z :=
    (hF.differentiableAt (by norm_num)).hasFDerivAt.restrictScalars ℝ
  have h2 : HasFDerivAt (fun y => fderiv ℝ f (F y))
      ((fderiv ℝ (fderiv ℝ f) (F z)).comp ((fderiv ℂ F z).restrictScalars ℝ)) z := by
    have hd : DifferentiableAt ℝ (fderiv ℝ f) (F z) :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact hd.hasFDerivAt.comp z hFz
  have h3 : HasFDerivAt (fun y => (fderiv ℂ F y).restrictScalars ℝ)
      ((ContinuousLinearMap.restrictScalarsL ℂ E E' ℝ ℝ).comp
        ((fderiv ℂ (fderiv ℂ F) z).restrictScalars ℝ)) z := by
    have hd : DifferentiableAt ℂ (fderiv ℂ F) z :=
      (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact (ContinuousLinearMap.restrictScalarsL ℂ E E' ℝ ℝ).hasFDerivAt.comp z
      (hd.hasFDerivAt.restrictScalars ℝ)
  have key : ∀ a b : E, D2o (f ∘ F) z a b
      = D2o f (F z) (fderiv ℂ F z a) (fderiv ℂ F z b)
        + fderiv ℝ f (F z) (fderiv ℂ (fderiv ℂ F) z a b) := by
    intro a b
    unfold D2o
    rw [h1.fderiv_eq, (h2.clm_comp h3).fderiv]
    simp [add_comm]
  have e1 : fderiv ℂ (fderiv ℂ F) z (I • u) (I • v) = -(fderiv ℂ (fderiv ℂ F) z u v) := by
    simp [smul_smul]
  have e2 : fderiv ℂ (fderiv ℂ F) z (I • u) v = I • fderiv ℂ (fderiv ℂ F) z u v := by
    simp
  have e3 : fderiv ℂ (fderiv ℂ F) z u (I • v) = I • fderiv ℂ (fderiv ℂ F) z u v := by
    simp
  have e4 : ∀ w, fderiv ℂ F z (I • w) = I • fderiv ℂ F z w := fun w => map_smul _ _ _
  unfold levio
  rw [key u v, key (I • u) (I • v), key (I • u) v, key u (I • v), e1, e2, e3, e4, e4, map_neg]
  push_cast
  ring

lemma levi_congr {f g : E → ℝ} {z : E} (h : f =ᶠ[𝓝 z] g) (u v : E) :
    levio f z u v = levio g z u v := by
  unfold levio D2o
  rw [h.fderiv.fderiv_eq]

lemma levi_add {f g : E → ℝ} {z : E} (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z)
    (u v : E) : levio (fun y => f y + g y) z u v = levio f z u v + levio g z u v := by
  have h1 : fderiv ℝ (fun y => f y + g y) =ᶠ[𝓝 z] fun y => fderiv ℝ f y + fderiv ℝ g y := by
    filter_upwards [hf.eventually two_ne_inf, hg.eventually two_ne_inf] with y a b
    exact ((a.differentiableAt (by norm_num)).hasFDerivAt.add
      (b.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have df : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have dg : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 : fderiv ℝ (fderiv ℝ (fun y => f y + g y)) z
      = fderiv ℝ (fderiv ℝ f) z + fderiv ℝ (fderiv ℝ g) z := by
    rw [h1.fderiv_eq]
    exact (df.hasFDerivAt.add dg.hasFDerivAt).fderiv
  unfold levio D2o
  rw [h2]
  simp only [ContinuousLinearMap.add_apply]
  push_cast
  ring

lemma levi_affine (c : ℝ) (T : E →L[ℝ] ℝ) (z u v : E) :
    levio (fun w => c + T w) z u v = 0 := by
  have h : fderiv ℝ (fun w => c + T w) = fun _ => T := by
    funext y
    exact (T.hasFDerivAt.const_add c).fderiv
  unfold levio D2o
  rw [h]
  simp

lemma levi_logsq (h : E → ℂ) (z u v : E) (hh : ContDiffAt ℂ 2 h z) (h0 : h z ≠ 0) :
    levio (fun y => Real.log (normSq (h y))) z u v = 0 := by
  have hs : h z * (h z)⁻¹ ∈ slitPlane := by
    rw [mul_inv_cancel₀ h0]; exact one_mem_slitPlane
  have hk : ContDiffAt ℂ 2 (fun y => Complex.log (h y * (h z)⁻¹)) z := by
    have hlog : ContDiffAt ℂ 2 Complex.log (h z * (h z)⁻¹) := (analyticAt_clog hs).contDiffAt
    exact hlog.comp z (hh.mul contDiffAt_const)
  have heq : (fun y => Real.log (normSq (h y))) =ᶠ[𝓝 z]
      ((fun w : ℂ => Real.log (normSq (h z)) + ((2 : ℝ) • reCLM) w) ∘
        (fun y => Complex.log (h y * (h z)⁻¹))) := by
    filter_upwards [hh.continuousAt.eventually_ne h0] with y hy
    have n1 : ‖h y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    have n2 : ‖h z‖ ≠ 0 := norm_ne_zero_iff.2 h0
    simp only [Function.comp, ContinuousLinearMap.smul_apply, reCLM_apply, smul_eq_mul]
    rw [Complex.log_re, norm_mul, norm_inv, Real.log_mul n1 (inv_ne_zero n2), Real.log_inv,
      normSq_eq_norm_sq, normSq_eq_norm_sq, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hf : ContDiffAt ℝ 2 (fun w : ℂ => Real.log (normSq (h z)) + ((2 : ℝ) • reCLM) w)
      (Complex.log (h z * (h z)⁻¹)) :=
    contDiffAt_const.add (ContinuousLinearMap.contDiff _).contDiffAt
  rw [levi_congr heq, levi_comp _ _ z u v hf hk, levi_affine]

lemma levi_herm (f : E → ℝ) (z u v : E) (hf : ContDiffAt ℝ 2 f z) :
    star (levio f z u v) = levio f z v u := by
  have s : ∀ a b, D2o f z a b = D2o f z b a := fun a b =>
    (hf.isSymmSndFDerivAt (by simp)) a b
  unfold levio
  rw [s v u, s (I • v) (I • u), s (I • v) u, s v (I • u)]
  apply Complex.ext <;> simp <;> ring

noncomputable def leviLin (f : E → ℝ) (z u : E) : E →ₗ[ℂ] ℂ where
  toFun v := levio f z u v
  map_add' v w := by
    simp only [levio, D2o, smul_add, map_add]
    push_cast
    ring
  map_smul' c v := by
    have hr : ∀ (r : ℝ) (w : E), (r : ℂ) • w = r • w := fun r w =>
      IsScalarTower.algebraMap_smul ℂ r w
    have h1 : c • v = c.re • v + c.im • (I • v) := by
      conv_lhs => rw [← Complex.re_add_im c]
      rw [add_smul, mul_smul, hr c.re v, hr c.im (I • v)]
    have h2 : I • (c • v) = c.re • (I • v) + c.im • (-v) := by
      rw [h1, smul_add, smul_comm I c.re v, smul_comm I c.im (I • v), smul_smul I I,
        I_mul_I, neg_one_smul]
    have hc : (c.re : ℂ) + c.im * I = c := Complex.re_add_im c
    simp only [levio, D2o, RingHom.id_apply, smul_eq_mul]
    rw [h2, h1]
    simp only [map_add, map_smul, map_neg, smul_eq_mul]
    generalize c.re = a at hc ⊢
    generalize c.im = b at hc ⊢
    subst hc
    push_cast
    ring_nf
    simp only [I_sq]
    ring

end Levi

lemma expand {d : ℕ} (b : Coordinates d) :
    ∑ i, b i • (Pi.single i 1 : Coordinates d) = b := by
  simpa using (Pi.basisFun ℂ (Fin d)).sum_repr b

lemma mh_eq {d : ℕ} (f : Coordinates d → ℝ) (z : Coordinates d) (i j : Fin d) :
    mixedHessian f z i j = levio f z (Pi.single i 1) (Pi.single j 1) := by
  simp [mixedHessian, levio, D2o, iteratedFDeriv_two_apply]

lemma levi_matrix {d : ℕ} (f : Coordinates d → ℝ) (z a b : Coordinates d)
    (hf : ContDiffAt ℝ 2 f z) :
    levio f z a b = star a ⬝ᵥ (mixedHessian f z).mulVec b := by
  have lin : ∀ u w : Coordinates d,
      levio f z u w = ∑ j, w j * levio f z u (Pi.single j 1) := by
    intro u w
    change leviLin f z u w = ∑ j, w j * leviLin f z u (Pi.single j 1)
    conv_lhs => rw [← expand w]
    simp only [map_sum, map_smul, smul_eq_mul]
  have h2 : ∀ j, levio f z a (Pi.single j 1)
      = ∑ i, star (a i) * mixedHessian f z i j := by
    intro j
    rw [← levi_herm f z _ _ hf, lin, star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul', levi_herm f z _ _ hf, mh_eq]
  rw [lin]
  simp only [h2, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma mh_comp {d : ℕ} (f : Coordinates d → ℝ) (F : Coordinates d → Coordinates d)
    (z : Coordinates d) (hf : ContDiffAt ℝ 2 f (F z)) (hF : ContDiffAt ℂ 2 F z) :
    mixedHessian (f ∘ F) z
      = (jacobian F z).conjTranspose * mixedHessian f (F z) * jacobian F z := by
  ext i j
  rw [mh_eq, levi_comp f F z _ _ hf hF, levi_matrix f (F z) _ _ hf, Matrix.mul_assoc]
  rfl

lemma det_smooth {d : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (M : G → Matrix (Fin d) (Fin d) ℂ) (z : G)
    (h : ∀ i j, ContDiffAt 𝕜 ∞ (fun y => M y i j) z) :
    ContDiffAt 𝕜 ∞ (fun y => (M y).det) z := by
  simp only [Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  exact contDiffAt_prod fun i _ => h _ _

lemma pot_smooth {N d : ℕ} {X : Set (AmbientMatrix N)} (a : ProjectiveChart X d)
    (z : Coordinates d) (hz : z ∈ a.param.source) :
    ContDiffAt ℝ ∞ (fubiniStudyPotential a.lift) z := by
  have hl : ContDiffAt ℝ ∞ a.lift z :=
    ((a.analytic_lift z hz).contDiffAt (n := ∞)).restrict_scalars ℝ
  unfold fubiniStudyPotential
  refine ContDiffAt.log (ContDiffAt.sum fun k _ => ?_) ?_
  · have hk : ContDiffAt ℝ ∞ (fun y => a.lift y k) z := contDiffAt_pi.1 hl k
    have hr : ContDiffAt ℝ ∞ (fun y => (a.lift y k).re) z :=
      reCLM.contDiff.contDiffAt.comp z hk
    have hi : ContDiffAt ℝ ∞ (fun y => (a.lift y k).im) z :=
      imCLM.contDiff.contDiffAt.comp z hk
    simp only [normSq_apply]
    exact (hr.mul hr).add (hi.mul hi)
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 (a.lift_ne_zero z hz)
    exact (Finset.sum_pos' (fun i _ => normSq_nonneg _)
      ⟨k, Finset.mem_univ _, normSq_pos.2 hk⟩).ne'

lemma mh_smooth {d : ℕ} (φ : Coordinates d → ℝ) (z : Coordinates d)
    (h : ContDiffAt ℝ ∞ φ z) (i j : Fin d) :
    ContDiffAt ℝ ∞ (fun y => mixedHessian φ y i j) z := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ φ) z := h.fderiv_right (m := ∞) (by simp)
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ φ)) z := h1.fderiv_right (m := ∞) (by simp)
  have hD : ∀ u v : Coordinates d, ContDiffAt ℝ ∞ (fun y => ((D2o φ y u v : ℝ) : ℂ)) z :=
    fun u v => ofRealCLM.contDiff.contDiffAt.comp z
      ((h2.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  simp only [mh_eq, levio, div_eq_mul_inv, ofReal_add, ofReal_sub]
  exact (((hD _ _).add (hD _ _)).add
    (contDiffAt_const.mul ((hD _ _).sub (hD _ _)))).mul contDiffAt_const

lemma metric_posDef {N d : ℕ} {X : Set (AmbientMatrix N)} (a : ProjectiveChart X d)
    (z : Coordinates d) (hz : z ∈ a.param.source) : (metric a z).PosDef := by
  have h := a.positive z hz
  exact Matrix.PosDef.of_dotProduct_mulVec_pos h.1 fun x hx =>
    Complex.pos_iff.2 ⟨h.2 x hx, (h.1.im_star_dotProduct_mulVec_self x).symm⟩

lemma metric_det {N d : ℕ} {X : Set (AmbientMatrix N)} (a : ProjectiveChart X d)
    (z : Coordinates d) (hz : z ∈ a.param.source) :
    0 < (metric a z).det.re ∧ 0 = (metric a z).det.im :=
  Complex.pos_iff.1 (metric_posDef a z hz).det_pos

lemma ric_smooth {N d : ℕ} {X : Set (AmbientMatrix N)} (a : ProjectiveChart X d)
    (z : Coordinates d) (hz : z ∈ a.param.source) :
    ContDiffAt ℝ 2 (fun y => -Real.log (metric a y).det.re) z := by
  have h1 : ContDiffAt ℝ ∞ (fun y => (metric a y).det) z :=
    det_smooth _ z fun i j => mh_smooth _ z (pot_smooth a z hz) i j
  have h2 : ContDiffAt ℝ ∞ (fun y => (metric a y).det.re) z :=
    reCLM.contDiff.contDiffAt.comp z h1
  exact ((h2.log (metric_det a z hz).1.ne').neg).of_le two_le_inf

lemma transform {N d : ℕ} {X : Set (AmbientMatrix N)} (A : Set (ProjectiveChart X d))
    (a b : ProjectiveChart X d) (f : Equiv.Perm X) (hf : IsHolomorphicIsometry A f)
    (ha : a ∈ A) (hb : b ∈ A) (z : Coordinates d) (hz : z ∈ coordinateDomain a b f) :
    metric a z = (jacobian (coordinateMap a b f) z).conjTranspose
        * metric b (coordinateMap a b f z) * jacobian (coordinateMap a b f) z ∧
    ricci a z = (jacobian (coordinateMap a b f) z).conjTranspose
        * ricci b (coordinateMap a b f z) * jacobian (coordinateMap a b f) z := by
  have hiso := hf.2.2 a ha b hb
  refine ⟨hiso.2 z hz, ?_⟩
  have hopen : IsOpen (coordinateDomain a b f) :=
    a.param.isOpen_inter_preimage (b.param.open_target.preimage hf.1)
  have hmaps : ∀ y ∈ coordinateDomain a b f, coordinateMap a b f y ∈ b.param.source :=
    fun y hy => b.param.map_target hy.2
  have hF : ContDiffAt ℂ ∞ (coordinateMap a b f) z := (hiso.1 z hz).contDiffAt
  have hJ : ContDiffAt ℂ ∞ (fun y => (jacobian (coordinateMap a b f) y).det) z := by
    refine det_smooth _ z fun i j => ?_
    have h1 : ContDiffAt ℂ ∞ (fderiv ℂ (coordinateMap a b f)) z :=
      hF.fderiv_right (m := ∞) (by simp)
    exact contDiffAt_pi.1 (h1.clm_apply (contDiffAt_const (c := Pi.single j (1 : ℂ)))) i
  have key : ∀ y ∈ coordinateDomain a b f,
      normSq (jacobian (coordinateMap a b f) y).det ≠ 0 ∧
      -Real.log (metric b (coordinateMap a b f y)).det.re
        = -Real.log (metric a y).det.re
          + Real.log (normSq (jacobian (coordinateMap a b f) y).det) := by
    intro y hy
    have hm := hiso.2 y hy
    have pa := metric_det a y hy.1
    have pb := metric_det b _ (hmaps y hy)
    have e : (metric a y).det.re = normSq (jacobian (coordinateMap a b f) y).det
        * (metric b (coordinateMap a b f y)).det.re := by
      have hm' : metric a y = (jacobian (coordinateMap a b f) y).conjTranspose
          * metric b (coordinateMap a b f y) * jacobian (coordinateMap a b f) y := hm
      rw [hm', Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
      simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply, ← pb.2]
      ring
    have n0 : normSq (jacobian (coordinateMap a b f) y).det ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at e
      exact pa.1.ne' e
    refine ⟨n0, ?_⟩
    rw [e, Real.log_mul n0 pb.1.ne']
    ring
  have hlog : ContDiffAt ℝ 2
      (fun y => Real.log (normSq (jacobian (coordinateMap a b f) y).det)) z := by
    have hR := hJ.restrict_scalars ℝ
    have hr : ContDiffAt ℝ ∞ (fun y => (jacobian (coordinateMap a b f) y).det.re) z :=
      reCLM.contDiff.contDiffAt.comp z hR
    have hi : ContDiffAt ℝ ∞ (fun y => (jacobian (coordinateMap a b f) y).det.im) z :=
      imCLM.contDiff.contDiffAt.comp z hR
    have hn : ContDiffAt ℝ ∞ (fun y => normSq (jacobian (coordinateMap a b f) y).det) z := by
      simp only [normSq_apply]
      exact (hr.mul hr).add (hi.mul hi)
    exact (hn.log (key z hz).1).of_le two_le_inf
  have heq : ((fun w => -Real.log (metric b w).det.re) ∘ coordinateMap a b f) =ᶠ[𝓝 z]
      fun y => -Real.log (metric a y).det.re
        + Real.log (normSq (jacobian (coordinateMap a b f) y).det) := by
    filter_upwards [hopen.mem_nhds hz] with y hy
    exact (key y hy).2
  have h0 : (jacobian (coordinateMap a b f) z).det ≠ 0 :=
    fun h => (key z hz).1 (by rw [h, map_zero])
  have step : ricci a z = mixedHessian
      ((fun w => -Real.log (metric b w).det.re) ∘ coordinateMap a b f) z := by
    ext i j
    unfold ricci
    rw [mh_eq, mh_eq, levi_congr heq, levi_add (ric_smooth a z hz.1) hlog,
      levi_logsq _ z _ _ (hJ.of_le two_le_inf) h0, add_zero]
  rw [step]
  exact mh_comp _ _ z (ric_smooth b _ (hmaps z hz)) (hF.of_le two_le_inf)

lemma fderiv_jac {d : ℕ} (F : Coordinates d → Coordinates d) (z v : Coordinates d) :
    fderiv ℂ F z v = (jacobian F z).mulVec v := by
  conv_lhs => rw [← expand v]
  ext i
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, jacobian]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem OMA.solution : type_of% @OMA.S_mo_222175.main := by
  intro N d X A hd hX _ _ cover pair
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hz0 : pair.baseCoord ∈ pair.baseChart.param.source := pair.baseCoord_mem
  have main : ∃ c : ℝ, ricci pair.baseChart pair.baseCoord
      = (c : ℂ) • metric pair.baseChart pair.baseCoord := by
    have hpd := metric_posDef pair.baseChart pair.baseCoord hz0
    have hgdet : (metric pair.baseChart pair.baseCoord).det ≠ 0 := hpd.det_pos.ne'
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin'
      ((metric pair.baseChart pair.baseCoord)⁻¹ * ricci pair.baseChart pair.baseCoord))
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    have hv1 : ((metric pair.baseChart pair.baseCoord)⁻¹
        * ricci pair.baseChart pair.baseCoord).mulVec v = c • v := by
      have := Module.End.mem_eigenspace_iff.1 hv.1
      rwa [Matrix.toLin'_apply] at this
    let W : Submodule ℂ (Coordinates d) := LinearMap.ker (Matrix.toLin'
      (ricci pair.baseChart pair.baseCoord - c • metric pair.baseChart pair.baseCoord))
    have memW : ∀ w, w ∈ W ↔ (ricci pair.baseChart pair.baseCoord
        - c • metric pair.baseChart pair.baseCoord).mulVec w = 0 := by
      intro w
      simp only [W, LinearMap.mem_ker, Matrix.toLin'_apply]
    have hvW : v ∈ W := by
      have h1 : (ricci pair.baseChart pair.baseCoord).mulVec v
          = (metric pair.baseChart pair.baseCoord).mulVec
            (((metric pair.baseChart pair.baseCoord)⁻¹
              * ricci pair.baseChart pair.baseCoord).mulVec v) := by
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hgdet), Matrix.one_mul]
      rw [memW, Matrix.sub_mulVec, h1, hv1, Matrix.mulVec_smul, Matrix.smul_mulVec, sub_self]
    have hinv : ∀ u, pair.action u (pair.baseChart.param pair.baseCoord)
          = pair.baseChart.param pair.baseCoord →
        ∀ w ∈ W.restrictScalars ℝ, fderiv ℂ (coordinateMap pair.baseChart pair.baseChart
          (pair.action u)) pair.baseCoord w ∈ W.restrictScalars ℝ := by
      intro u hu w hw
      have hdom : pair.baseCoord ∈ coordinateDomain pair.baseChart pair.baseChart
          (pair.action u) :=
        ⟨hz0, by rw [hu]; exact pair.baseChart.param.map_source hz0⟩
      have hfix : coordinateMap pair.baseChart pair.baseChart (pair.action u) pair.baseCoord
          = pair.baseCoord := by
        unfold coordinateMap
        rw [hu, pair.baseChart.param.left_inv hz0]
      obtain ⟨hG, hR⟩ := transform A _ _ _ (pair.isometric u) pair.baseChart_mem
        pair.baseChart_mem _ hdom
      rw [hfix] at hG hR
      rw [Submodule.restrictScalars_mem] at hw ⊢
      rw [memW] at hw ⊢
      rw [fderiv_jac]
      generalize jacobian (coordinateMap pair.baseChart pair.baseChart (pair.action u))
        pair.baseCoord = J at hG hR ⊢
      have hJ : J.conjTranspose.det ≠ 0 := by
        intro h
        apply hgdet
        rw [hG, Matrix.det_mul, Matrix.det_mul, h, zero_mul, zero_mul]
      have hS : J.conjTranspose * (ricci pair.baseChart pair.baseCoord
            - c • metric pair.baseChart pair.baseCoord) * J
          = ricci pair.baseChart pair.baseCoord
            - c • metric pair.baseChart pair.baseCoord := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← hR, ← hG]
      apply Matrix.eq_zero_of_mulVec_eq_zero hJ
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hS]
      exact hw
    have hRg : ricci pair.baseChart pair.baseCoord
        = c • metric pair.baseChart pair.baseCoord := by
      rcases pair.irreducible_isotropy (W.restrictScalars ℝ) hinv with h | h
      · have : v ∈ W.restrictScalars ℝ := hvW
        rw [h, Submodule.mem_bot] at this
        exact absurd this hv.2
      · have hall : ∀ w, w ∈ W := by
          intro w
          have : w ∈ W.restrictScalars ℝ := by rw [h]; trivial
          exact this
        have h0 : Matrix.toLin' (ricci pair.baseChart pair.baseCoord
            - c • metric pair.baseChart pair.baseCoord) = 0 := by
          apply LinearMap.ext
          intro w
          rw [Matrix.toLin'_apply, LinearMap.zero_apply]
          exact (memW w).1 (hall w)
        exact sub_eq_zero.1 ((LinearEquiv.map_eq_zero_iff _).1 h0)
    let i0 : Fin d := ⟨0, hd⟩
    have hRim : (ricci pair.baseChart pair.baseCoord i0 i0).im = 0 := by
      have h := levi_herm _ pair.baseCoord (Pi.single i0 1) (Pi.single i0 1)
        (ric_smooth pair.baseChart pair.baseCoord hz0)
      rw [← mh_eq] at h
      exact Complex.conj_eq_iff_im.1 h
    have hgpos := Complex.pos_iff.1 (hpd.diag_pos (i := i0))
    have hcim : c.im = 0 := by
      have e := congrFun (congrFun hRg i0) i0
      rw [Matrix.smul_apply, smul_eq_mul] at e
      rw [e, Complex.mul_im, ← hgpos.2, mul_zero, zero_add] at hRim
      exact (mul_eq_zero.1 hRim).resolve_right hgpos.1.ne'
    have hcre : (c.re : ℂ) = c := Complex.ext (by simp) (by simp [hcim])
    exact ⟨c.re, by rw [hcre]; exact hRg⟩
  obtain ⟨c, hc⟩ := main
  refine ⟨c, fun a ha => ⟨⟨fubiniStudyPotential a.lift,
    fun z hz => (pot_smooth a z hz).contDiffWithinAt, fun z _ => rfl⟩, fun z hz => ?_⟩⟩
  obtain ⟨u, hu⟩ := pair.transitive (a.param z) (pair.baseChart.param pair.baseCoord)
  have hdom : z ∈ coordinateDomain a pair.baseChart (pair.action u) :=
    ⟨hz, by rw [hu]; exact pair.baseChart.param.map_source hz0⟩
  have hmap : coordinateMap a pair.baseChart (pair.action u) z = pair.baseCoord := by
    unfold coordinateMap
    rw [hu, pair.baseChart.param.left_inv hz0]
  obtain ⟨hG, hR⟩ := transform A _ _ _ (pair.isometric u) ha pair.baseChart_mem _ hdom
  rw [hmap] at hG hR
  rw [hR, hG, hc, Matrix.mul_smul, Matrix.smul_mul]
