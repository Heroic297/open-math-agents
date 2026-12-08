import OMAStatements.S_mo_84468
import Mathlib

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

universe u

lemma oma_projective {R L : Type u} [CommRing R] [IsDedekindDomain R] [Field L]
    [Algebra R L] [IsFractionRing R L] (P : FractionalIdeal (nonZeroDivisors R) L) :
    Module.Projective R ↥(P : Submodule R L) := by
  by_cases hP : P = 0
  · subst hP
    have : Subsingleton ↥((0 : FractionalIdeal (nonZeroDivisors R) L) : Submodule R L) := by
      rw [FractionalIdeal.coe_zero]
      infer_instance
    refine ⟨0, fun x => Subsingleton.elim _ _⟩
  · have key : ∀ y ∈ (P : Submodule R L) * ((P⁻¹ : FractionalIdeal (nonZeroDivisors R) L) : Submodule R L),
        ∃ s : ↥(P : Submodule R L) →ₗ[R] (↥(P : Submodule R L) →₀ R),
          ∀ x, ((Finsupp.linearCombination R id (s x) : ↥(P : Submodule R L)) : L) = y * (x : L) := by
      intro y hy
      refine Submodule.mul_induction_on hy ?_ ?_
      · intro a ha b hb
        have inj : Function.Injective (Algebra.linearMap R L) := IsFractionRing.injective R L
        let m : ↥(P : Submodule R L) →ₗ[R] L :=
          (LinearMap.mulLeft R b).comp (P : Submodule R L).subtype
        have hm : ∀ x, m x ∈ LinearMap.range (Algebra.linearMap R L) := by
          intro x
          have h1 := (FractionalIdeal.mem_inv_iff hP).1 hb (x : L) x.2
          obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).1 h1
          exact ⟨r, hr⟩
        let g : ↥(P : Submodule R L) →ₗ[R] R :=
          (LinearEquiv.ofInjective (Algebra.linearMap R L) inj).symm.toLinearMap.comp
            (LinearMap.codRestrict _ m hm)
        have hg : ∀ x, algebraMap R L (g x) = b * (x : L) := by
          intro x
          have h2 := (LinearEquiv.ofInjective (Algebra.linearMap R L) inj).apply_symm_apply
            (LinearMap.codRestrict _ m hm x)
          exact congrArg Subtype.val h2
        refine ⟨(Finsupp.lsingle (⟨a, ha⟩ : ↥(P : Submodule R L))).comp g, fun x => ?_⟩
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
          id_eq, Submodule.coe_smul]
        rw [Algebra.smul_def, hg]
        ring
      · rintro y z ⟨s, hs⟩ ⟨s', hs'⟩
        refine ⟨s + s', fun x => ?_⟩
        rw [LinearMap.add_apply, map_add, Submodule.coe_add, hs, hs', add_mul]
    have h1 : (1 : L) ∈ (P : Submodule R L) * ((P⁻¹ : FractionalIdeal (nonZeroDivisors R) L) : Submodule R L) := by
      rw [← FractionalIdeal.coe_mul, mul_inv_cancel₀ hP]
      exact FractionalIdeal.one_mem_one _
    obtain ⟨s, hs⟩ := key 1 h1
    refine ⟨s, fun x => Subtype.ext ?_⟩
    rw [hs, one_mul]

lemma oma_retract_integral {Z W : Scheme.{u}} [IsIntegral W] (i : Z ⟶ W) (r : W ⟶ Z)
    (h : i ≫ r = 𝟙 Z) : IsIntegral Z := by
  have hpt : ∀ z : Z, r (i z) = z := by
    intro z
    change (i ≫ r) z = z
    rw [h]
    rfl
  have : Nonempty Z := ⟨r (Classical.choice (inferInstance : Nonempty W))⟩
  have : IrreducibleSpace Z := by
    have h1 : IsIrreducible (Set.range r) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ W).image r r.continuous.continuousOn
    have h2 : Set.range r = Set.univ :=
      Set.eq_univ_of_forall fun z => ⟨i z, hpt z⟩
    rw [h2] at h1
    exact { toPreirreducibleSpace := ⟨h1.2⟩, toNonempty := inferInstance }
  have : IsReduced Z := by
    have key : ∀ (g : Z ⟶ Z), g = 𝟙 Z → ∀ U : Z.Opens, Function.Injective (g.app U) := by
      rintro g rfl U a b hab
      exact hab
    refine ⟨fun U => ?_⟩
    have inj : Function.Injective (r.app U) := by
      intro a b hab
      apply key (i ≫ r) h U
      change i.app _ (r.app U a) = i.app _ (r.app U b)
      rw [hab]
    exact isReduced_of_injective (r.app U).hom inj
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

lemma oma_retract {k : Type u} [Field k] {B X : Over (Spec (CommRingCat.of k))}
    (inc : B ⟶ X) (ret : X ⟶ B) (h : inc ≫ ret = 𝟙 B) [IsProper X.hom]
    [GeometricallyIntegral X.hom] :
    IsProper B.hom ∧ GeometricallyIntegral B.hom := by
  have hl : inc.left ≫ ret.left = 𝟙 B.left := by
    rw [← Over.comp_left, h, Over.id_left]
  have hρ : ret.left ≫ B.hom = X.hom := Over.w ret
  have hι : inc.left ≫ X.hom = B.hom := Over.w inc
  constructor
  · have : IsSeparated (ret.left ≫ B.hom) := by rw [hρ]; infer_instance
    have : IsSeparated ret.left := IsSeparated.of_comp ret.left B.hom
    have : IsClosedImmersion (inc.left ≫ ret.left) := by rw [hl]; infer_instance
    have : IsClosedImmersion inc.left := IsClosedImmersion.of_comp inc.left ret.left
    rw [← hι]
    infer_instance
  · constructor
    intro K _ y Z fst snd hZ
    have hW : IsIntegral (pullback X.hom y) :=
      GeometricallyIntegral.geometrically_isIntegral (f := X.hom) y _ _
        (IsPullback.of_hasPullback X.hom y)
    have w1 : (fst ≫ inc.left) ≫ X.hom = snd ≫ y := by
      rw [Category.assoc, hι, hZ.w]
    have w2 : (pullback.fst X.hom y ≫ ret.left) ≫ B.hom = pullback.snd X.hom y ≫ y := by
      rw [Category.assoc, hρ, pullback.condition]
    refine oma_retract_integral (pullback.lift (fst ≫ inc.left) snd w1)
      (hZ.lift (pullback.fst X.hom y ≫ ret.left) (pullback.snd X.hom y) w2) ?_
    apply hZ.hom_ext
    · rw [Category.assoc, hZ.lift_fst, pullback.lift_fst_assoc, Category.assoc, hl,
        Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hZ.lift_snd, pullback.lift_snd, Category.id_comp]

lemma oma_base_integral {k : Type u} [Field k] {W X : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of k)) (f : X ⟶ Spec (CommRingCat.of k))
    [IsProper f] [GeometricallyIntegral f] [IsIntegral W] [IsLocallyNoetherian W] :
    IsIntegral (pullback g f) := by
  have hflat : Flat f := by infer_instance
  have hopen : UniversallyOpen f := by infer_instance
  have h1 : GeometricallyIntegral (pullback.fst g f) := by infer_instance
  have h2 : Flat (pullback.fst g f) := by infer_instance
  have h3 : UniversallyOpen (pullback.fst g f) := by infer_instance
  have hirr : IrreducibleSpace ↥(pullback g f) := by
    first
      | infer_instance
      | exact GeometricallyIrreducible.irreducibleSpace (pullback.fst g f)
          (pullback.fst g f).isOpenMap
      | exact GeometricallyIrreducible.irreducibleSpace_of_subsingleton (pullback.fst g f)
      | exact GeometricallyIrreducible.irreducibleSpace (pullback.fst g f)
  have hred : IsReduced (pullback g f) := by
    first
      | infer_instance
      | exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (pullback.fst g f)
      | exact isReduced_of_flat_of_isLocallyNoetherian (pullback.fst g f)
      | exact GeometricallyReduced.isReduced_of_flat_of_finite_irreducibleComponents
          (pullback.fst g f)
      | exact isReduced_of_flat_of_finite_irreducibleComponents (pullback.fst g f)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

lemma oma_prod {k : Type u} [Field k] {A X : Scheme.{u}}
    (a₀ : A ⟶ Spec (CommRingCat.of k)) (x₀ : X ⟶ Spec (CommRingCat.of k))
    [IsProper a₀] [GeometricallyIntegral a₀] [IsProper x₀] [GeometricallyIntegral x₀] :
    GeometricallyIntegral (pullback.fst a₀ x₀ ≫ a₀) := by
  constructor
  intro K _ y Z fst snd hZ
  have hW : IsIntegral (pullback a₀ y) :=
    GeometricallyIntegral.geometrically_isIntegral (f := a₀) y _ _
      (IsPullback.of_hasPullback a₀ y)
  have hN : IsLocallyNoetherian (pullback a₀ y) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd a₀ y)
  have hV : IsIntegral (pullback (pullback.fst a₀ y ≫ a₀) x₀) :=
    oma_base_integral (pullback.fst a₀ y ≫ a₀) x₀
  have w0 : (fst ≫ pullback.fst a₀ x₀) ≫ a₀ = snd ≫ y := by
    rw [Category.assoc]
    exact hZ.w
  obtain ⟨a, ha1, ha2⟩ : ∃ a : Z ⟶ pullback a₀ y,
      a ≫ pullback.fst a₀ y = fst ≫ pullback.fst a₀ x₀ ∧ a ≫ pullback.snd a₀ y = snd :=
    ⟨pullback.lift (fst ≫ pullback.fst a₀ x₀) snd w0, pullback.lift_fst _ _ _,
      pullback.lift_snd _ _ _⟩
  have w1 : a ≫ (pullback.fst a₀ y ≫ a₀) = (fst ≫ pullback.snd a₀ x₀) ≫ x₀ :=
    calc a ≫ (pullback.fst a₀ y ≫ a₀)
        = (a ≫ pullback.fst a₀ y) ≫ a₀ := (Category.assoc _ _ _).symm
      _ = (fst ≫ pullback.fst a₀ x₀) ≫ a₀ := congrArg (fun m => m ≫ a₀) ha1
      _ = fst ≫ (pullback.fst a₀ x₀ ≫ a₀) := Category.assoc _ _ _
      _ = fst ≫ (pullback.snd a₀ x₀ ≫ x₀) := congrArg (fun m => fst ≫ m) pullback.condition
      _ = (fst ≫ pullback.snd a₀ x₀) ≫ x₀ := (Category.assoc _ _ _).symm
  obtain ⟨i, hi1, hi2⟩ : ∃ i : Z ⟶ pullback (pullback.fst a₀ y ≫ a₀) x₀,
      i ≫ pullback.fst (pullback.fst a₀ y ≫ a₀) x₀ = a ∧
      i ≫ pullback.snd (pullback.fst a₀ y ≫ a₀) x₀ = fst ≫ pullback.snd a₀ x₀ :=
    ⟨pullback.lift a (fst ≫ pullback.snd a₀ x₀) w1, pullback.lift_fst _ _ _,
      pullback.lift_snd _ _ _⟩
  have w2 : (pullback.fst (pullback.fst a₀ y ≫ a₀) x₀ ≫ pullback.fst a₀ y) ≫ a₀
      = pullback.snd (pullback.fst a₀ y ≫ a₀) x₀ ≫ x₀ := by
    rw [Category.assoc]
    exact pullback.condition
  obtain ⟨b, hb1, hb2⟩ : ∃ b : pullback (pullback.fst a₀ y ≫ a₀) x₀ ⟶ pullback a₀ x₀,
      b ≫ pullback.fst a₀ x₀
        = pullback.fst (pullback.fst a₀ y ≫ a₀) x₀ ≫ pullback.fst a₀ y ∧
      b ≫ pullback.snd a₀ x₀ = pullback.snd (pullback.fst a₀ y ≫ a₀) x₀ :=
    ⟨pullback.lift _ _ w2, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have w3 : b ≫ (pullback.fst a₀ x₀ ≫ a₀)
      = (pullback.fst (pullback.fst a₀ y ≫ a₀) x₀ ≫ pullback.snd a₀ y) ≫ y :=
    calc b ≫ (pullback.fst a₀ x₀ ≫ a₀)
        = (b ≫ pullback.fst a₀ x₀) ≫ a₀ := (Category.assoc _ _ _).symm
      _ = (pullback.fst (pullback.fst a₀ y ≫ a₀) x₀ ≫ pullback.fst a₀ y) ≫ a₀ :=
          congrArg (fun m => m ≫ a₀) hb1
      _ = pullback.fst (pullback.fst a₀ y ≫ a₀) x₀ ≫ (pullback.fst a₀ y ≫ a₀) :=
          Category.assoc _ _ _
      _ = pullback.fst (pullback.fst a₀ y ≫ a₀) x₀ ≫ (pullback.snd a₀ y ≫ y) :=
          congrArg (fun m => pullback.fst (pullback.fst a₀ y ≫ a₀) x₀ ≫ m) pullback.condition
      _ = (pullback.fst (pullback.fst a₀ y ≫ a₀) x₀ ≫ pullback.snd a₀ y) ≫ y :=
          (Category.assoc _ _ _).symm
  obtain ⟨r, hr1, hr2⟩ : ∃ r : pullback (pullback.fst a₀ y ≫ a₀) x₀ ⟶ Z,
      r ≫ fst = b ∧
      r ≫ snd = pullback.fst (pullback.fst a₀ y ≫ a₀) x₀ ≫ pullback.snd a₀ y :=
    ⟨hZ.lift b _ w3, hZ.lift_fst _ _ _, hZ.lift_snd _ _ _⟩
  refine oma_retract_integral i r ?_
  apply hZ.hom_ext
  · rw [Category.assoc, Category.id_comp, hr1]
    apply pullback.hom_ext
    · rw [Category.assoc, hb1, ← Category.assoc, hi1, ha1]
    · rw [Category.assoc, hb2, hi2]
  · rw [Category.assoc, Category.id_comp, hr2, ← Category.assoc, hi1, ha2]

lemma oma_id (k : Type u) [Field k] :
    GeometricallyIntegral (𝟙 (Spec (CommRingCat.of k))) := by
  constructor
  intro K _ y Z fst snd hZ
  have w : y ≫ 𝟙 (Spec (CommRingCat.of k)) = 𝟙 _ ≫ y := by simp
  refine oma_retract_integral snd (hZ.lift y (𝟙 _) w) ?_
  apply hZ.hom_ext
  · have h := hZ.w
    rw [Category.comp_id] at h
    rw [Category.assoc, hZ.lift_fst, Category.id_comp, h]
  · rw [Category.assoc, hZ.lift_snd, Category.comp_id, Category.id_comp]

lemma oma_power {k : Type u} [Field k] (A : Over (Spec (CommRingCat.of k)))
    [IsProper A.hom] [GeometricallyIntegral A.hom] (n : ℕ) :
    ∃ X : Over (Spec (CommRingCat.of k)), IsProper X.hom ∧ GeometricallyIntegral X.hom ∧
      ∃ pr : Fin n → (X ⟶ A), ∀ T : Over (Spec (CommRingCat.of k)),
        Function.Bijective (fun (f : T ⟶ X) (a : Fin n) => f ≫ pr a) := by
  induction n with
  | zero =>
    refine ⟨𝟙_ (Over (Spec (CommRingCat.of k))), ?_, ?_, Fin.elim0, fun T => ⟨?_, ?_⟩⟩
    · change IsProper (𝟙 (Spec (CommRingCat.of k)))
      infer_instance
    · exact oma_id k
    · intro f g _
      exact toUnit_unique f g
    · intro v
      exact ⟨toUnit T, funext fun a => a.elim0⟩
  | succ n ih =>
    obtain ⟨X, hp, hg, pr, hb⟩ := ih
    haveI := hp
    haveI := hg
    refine ⟨A ⊗ X, ?_, ?_, Fin.cases (fst A X) (fun a => snd A X ≫ pr a), fun T => ⟨?_, ?_⟩⟩
    · change IsProper (pullback.fst A.hom X.hom ≫ A.hom)
      infer_instance
    · exact oma_prod A.hom X.hom
    · intro f g hfg
      apply CartesianMonoidalCategory.hom_ext
      · simpa using congrFun hfg 0
      · apply (hb T).1
        funext a
        simpa using congrFun hfg a.succ
    · intro v
      obtain ⟨f, hf⟩ := (hb T).2 (fun a => v a.succ)
      refine ⟨lift (v 0) f, funext fun a => ?_⟩
      refine Fin.cases ?_ (fun b => ?_) a
      · simp
      · simpa using congrFun hf b

section
open CategoryTheory.AddMonObj CategoryTheory.AddGrpObj

lemma oma_comm.{v, w} {C : Type w} [Category.{v} C] [CartesianMonoidalCategory C]
    [BraidedCategory C] (B : C) [AddGrpObj B] (G : Cᵒᵖ ⥤ AddGrpCat.{v})
    (e : yonedaAddGrpObj B ≅ G)
    (h : ∀ (T : Cᵒᵖ) (a b : G.obj T), a + b = b + a) : IsCommAddMonObj B := by
  have hc : ∀ (T : C) (f g : T ⟶ B), f + g = g + f := by
    intro T f g
    have inj : Function.Injective (AddGrpCat.Hom.hom (e.hom.app (Opposite.op T))) := by
      intro a b hab
      have hid : ∀ c, AddGrpCat.Hom.hom (e.inv.app (Opposite.op T))
          (AddGrpCat.Hom.hom (e.hom.app (Opposite.op T)) c) = c := fun c =>
        ConcreteCategory.congr_hom (e.hom_inv_id_app (Opposite.op T)) c
      rw [← hid a, ← hid b, hab]
    apply inj
    refine (map_add (AddGrpCat.Hom.hom (e.hom.app (Opposite.op T))) f g).trans
      (Eq.trans ?_ (map_add (AddGrpCat.Hom.hom (e.hom.app (Opposite.op T))) g f).symm)
    exact h _ _ _
  refine ⟨?_⟩
  have hβ : (β_ B B).hom = lift (snd B B) (fst B B) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have := hc _ (fst B B) (snd B B)
  rw [Hom.add_def, Hom.add_def, lift_fst_snd, Category.id_comp, ← hβ] at this
  exact this.symm

end

theorem OMA.solution : type_of% @OMA.S_mo_84468.main := by
  intro k L _ _ _ S R U A hA1 hA2 hA3 F e t _ P
  have hproj : Module.Projective R ↥(P : Submodule R L) := oma_projective P
  have hnoet : IsNoetherian R ↥(P : Submodule R L) := FractionalIdeal.isNoetherian P
  obtain ⟨n, p, i, _, _, hpi⟩ :=
    Module.Finite.exists_comp_eq_id_of_projective R ↥(P : Submodule R L)
  have hpi' : ∀ m, p (i m) = m := fun m => LinearMap.congr_fun hpi m
  obtain ⟨X, hXp, hXg, pr, hb⟩ := oma_power A.X n
  -- the points of A
  let toH : ∀ T : Over S, F.obj (Opposite.op T) → (T ⟶ A.X) := fun T x =>
    AddGrpCat.Hom.hom (e.hom.app (Opposite.op T)) x
  let ofH : ∀ T : Over S, (T ⟶ A.X) → F.obj (Opposite.op T) := fun T f =>
    AddGrpCat.Hom.hom (e.inv.app (Opposite.op T)) f
  have h1 : ∀ T x, ofH T (toH T x) = x := fun T x =>
    ConcreteCategory.congr_hom (e.hom_inv_id_app (Opposite.op T)) x
  have h2 : ∀ T f, toH T (ofH T f) = f := fun T f =>
    ConcreteCategory.congr_hom (e.inv_hom_id_app (Opposite.op T)) f
  have hnat : ∀ (T T' : Over S) (g : T' ⟶ T) (f : T ⟶ A.X),
      ofH T' (g ≫ f) = (F.map g.op).hom (ofH T f) := fun T T' g f =>
    ConcreteCategory.congr_hom (e.inv.naturality g.op) f
  -- points of the power
  let q : ∀ T : Over S, (T ⟶ X) ≃ (Fin n → F.obj (Opposite.op T)) := fun T =>
    (Equiv.ofBijective _ (hb T)).trans
      (Equiv.piCongrRight fun _ =>
        { toFun := ofH T, invFun := toH T, left_inv := h2 T, right_inv := h1 T })
  have qnat : ∀ (T T' : Over S) (g : T' ⟶ T) (f : T ⟶ X) (a : Fin n),
      q T' (g ≫ f) a = (F.map g.op).hom (q T f a) := by
    intro T T' g f a
    change ofH T' ((g ≫ f) ≫ pr a) = (F.map g.op).hom (ofH T (f ≫ pr a))
    rw [Category.assoc, hnat]
  -- the splitting
  let τ : ∀ T : Over S, (F.obj (Opposite.op T)) ⊗[R] ↥(P : Submodule R L) →ₗ[R]
      (Fin n → F.obj (Opposite.op T)) := fun T =>
    LinearMap.pi fun a =>
      (TensorProduct.rid R (F.obj (Opposite.op T))).toLinearMap.comp
        (LinearMap.lTensor (F.obj (Opposite.op T)) ((LinearMap.proj a).comp i))
  let sg : ∀ T : Over S, (Fin n → F.obj (Opposite.op T)) →ₗ[R]
      (F.obj (Opposite.op T)) ⊗[R] ↥(P : Submodule R L) := fun T =>
    ∑ a : Fin n, ((TensorProduct.mk R (F.obj (Opposite.op T)) ↥(P : Submodule R L)).flip
      (p (Pi.single a 1))).comp (LinearMap.proj a)
  have τtmul : ∀ (T : Over S) (x : F.obj (Opposite.op T)) (m : ↥(P : Submodule R L)) (a : Fin n),
      τ T (x ⊗ₜ[R] m) a = i m a • x := by
    intro T x m a
    simp [τ]
  have σapp : ∀ (T : Over S) (v : Fin n → F.obj (Opposite.op T)),
      sg T v = ∑ a : Fin n, v a ⊗ₜ[R] p (Pi.single a 1) := by
    intro T v
    simp [sg]
  have στ : ∀ (T : Over S) (z : (F.obj (Opposite.op T)) ⊗[R] ↥(P : Submodule R L)),
      sg T (τ T z) = z := by
    intro T z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x m =>
      rw [σapp]
      simp only [τtmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, ← map_smul,
        ← map_sum]
      have hs : ∑ a : Fin n, i m a • (Pi.single a 1 : Fin n → R) = i m := by
        funext b
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hs, hpi']
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have σnat : ∀ (T T' : Over S) (g : T' ⟶ T) (v : Fin n → F.obj (Opposite.op T)),
      sg T' (fun a => (F.map g.op).hom (v a)) =
        LinearMap.rTensor ↥(P : Submodule R L) (F.map g.op).hom (sg T v) := by
    intro T T' g v
    rw [σapp, σapp, map_sum]
    rfl
  have τσnat : ∀ (T T' : Over S) (g : T' ⟶ T) (v : Fin n → F.obj (Opposite.op T)),
      τ T' (sg T' (fun a => (F.map g.op).hom (v a))) =
        fun a => (F.map g.op).hom (τ T (sg T v) a) := by
    intro T T' g v
    rw [σnat]
    generalize sg T v = z
    induction z using TensorProduct.induction_on with
    | zero =>
      funext a
      simp
    | tmul x m =>
      funext a
      rw [LinearMap.rTensor_tmul, τtmul, τtmul, map_smul]
    | add x y hx hy =>
      funext a
      simp only [map_add, Pi.add_apply, congrFun hx a, congrFun hy a]
  -- the idempotent
  let φ : X ⟶ X := (q X).symm (τ X (sg X (q X (𝟙 X))))
  have hφ : ∀ (T : Over S) (f : T ⟶ X), q T (f ≫ φ) = τ T (sg T (q T f)) := by
    intro T f
    have e1 : q T f = fun a => (F.map f.op).hom (q X (𝟙 X) a) := by
      funext a
      rw [← qnat, Category.comp_id]
    rw [e1, τσnat]
    funext a
    rw [qnat]
    simp only [φ, Equiv.apply_symm_apply]
  have hφφ : φ ≫ φ = φ := by
    apply (q X).injective
    rw [hφ]
    simp only [φ, Equiv.apply_symm_apply, στ]
  let B : Over S := equalizer φ (𝟙 X)
  let inc : B ⟶ X := equalizer.ι φ (𝟙 X)
  have hι : inc ≫ φ = inc := by
    have := equalizer.condition φ (𝟙 X)
    rwa [Category.comp_id] at this
  let ret : X ⟶ B := equalizer.lift φ (by rw [Category.comp_id, hφφ])
  have hρι : ret ≫ inc = φ := equalizer.lift_ι _ _
  have hιρ : inc ≫ ret = 𝟙 B := by
    apply equalizer.hom_ext
    change (inc ≫ ret) ≫ inc = 𝟙 B ≫ inc
    rw [Category.assoc, hρι, hι, Category.id_comp]
  have hB := oma_retract inc ret hιρ
  let G := F ⋙ MonoidalCategory.tensorRight (ModuleCat.of R ↥(P : Submodule R L)) ⋙ U
  have lift_cond : ∀ (T : Over S) (z : (F.obj (Opposite.op T)) ⊗[R] ↥(P : Submodule R L)),
      (q T).symm (τ T z) ≫ φ = (q T).symm (τ T z) ≫ 𝟙 X := by
    intro T z
    rw [Category.comp_id]
    apply (q T).injective
    rw [hφ, Equiv.apply_symm_apply, στ]
  let E : ∀ T : Over S, (T ⟶ B) ≃ ((F.obj (Opposite.op T)) ⊗[R] ↥(P : Submodule R L)) := fun T =>
    { toFun := fun h => sg T (q T (h ≫ inc))
      invFun := fun z => equalizer.lift ((q T).symm (τ T z)) (lift_cond T z)
      left_inv := by
        intro h
        apply equalizer.hom_ext
        rw [equalizer.lift_ι]
        change (q T).symm (τ T (sg T (q T (h ≫ inc)))) = h ≫ inc
        rw [← hφ, Category.assoc, hι, Equiv.symm_apply_apply]
      right_inv := by
        intro z
        change sg T (q T (equalizer.lift ((q T).symm (τ T z)) (lift_cond T z) ≫
          equalizer.ι φ (𝟙 X))) = z
        rw [equalizer.lift_ι, Equiv.apply_symm_apply, στ] }
  let α : (G ⋙ forget AddGrpCat).RepresentableBy B :=
    { homEquiv := fun {T} => E T
      homEquiv_comp := by
        intro T T' g h
        change sg T (q T ((g ≫ h) ≫ inc)) =
          LinearMap.rTensor ↥(P : Submodule R L) (F.map g.op).hom (sg T' (q T' (h ≫ inc)))
        rw [← σnat, Category.assoc]
        congr 1
        funext a
        exact qnat _ _ g (h ≫ inc) a }
  letI : AddGrpObj B := AddGrpObj.ofRepresentableBy B G α
  have e' : yonedaAddGrpObj B ≅ G := yonedaAddGrpObjIsoOfRepresentableBy B G α
  have hcomm : IsCommAddMonObj B := by
    refine oma_comm B G e' ?_
    intro T a b
    exact add_comm (G := (F.obj T) ⊗[R] ↥(P : Submodule R L)) a b
  exact ⟨AddGrp.mk B, hB.1, hB.2, hcomm,
    ⟨(yonedaAddGrpObjIsoOfRepresentableBy B G α).symm⟩⟩
