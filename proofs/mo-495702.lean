import OMAStatements.S_mo_495702
import Mathlib

open CategoryTheory CategoryTheory.Limits

universe u

namespace OMAHelp

section Generic

variable {C D : Type*} [Category C] [Category D]

lemma mono_map (F : C ≌ D) {X Y : C} (f : X ⟶ Y) [Mono f] : Mono (F.functor.map f) := by
  infer_instance

lemma mono_j (F : C ≌ D) {X : D} {M : C} (g : X ⟶ F.functor.obj M) [Mono g] :
    Mono (F.inverse.map g ≫ F.unitInv.app M) := by
  have : Mono (F.inverse.map g) := mono_map F.symm g
  exact mono_comp _ _

lemma epi_j (F : C ≌ D) {X : C} {Y : D} (e : X ⟶ F.inverse.obj Y) [IsIso e] :
    Epi (F.functor.map e ≫ F.counit.app Y) := by
  infer_instance

end Generic

section Forward

variable {R S : Type u} [Ring R] [Ring S]

lemma range_comp_subtype {M : Type u} [AddCommGroup M] [Module S M] (K : Submodule S M)
    (A : ModuleCat.{u} S) (a : A ⟶ ModuleCat.of S K) (ha : Function.Surjective a.hom) :
    LinearMap.range (a ≫ ModuleCat.ofHom K.subtype).hom = K := by
  rw [ModuleCat.hom_comp, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 ha)]
  exact K.range_subtype

lemma fin_of_equiv (F : ModuleCat.{u} R ≌ ModuleCat.{u} S) (M : ModuleCat.{u} R)
    [Module.Finite R M] : Module.Finite S (F.functor.obj M) := by
  let Φf : Submodule R M → Submodule S (F.functor.obj M) := fun N =>
    LinearMap.range (F.functor.map (ModuleCat.ofHom N.subtype)).hom
  have hle : ∀ N N' : Submodule R M, Φf N ≤ Φf N' ↔ N ≤ N' := by
    intro N N'
    constructor
    · intro h
      have m1 : Mono (ModuleCat.ofHom N'.subtype) :=
        (ModuleCat.mono_iff_injective _).2 N'.injective_subtype
      have m2 : Mono (F.functor.map (ModuleCat.ofHom N'.subtype)) :=
        mono_map F (ModuleCat.ofHom N'.subtype)
      have inj : Function.Injective (F.functor.map (ModuleCat.ofHom N'.subtype)).hom :=
        (ModuleCat.mono_iff_injective _).1 m2
      let k := (LinearEquiv.ofInjective _ inj).symm.toLinearMap ∘ₗ
        (F.functor.map (ModuleCat.ofHom N.subtype)).hom.codRestrict
          (LinearMap.range (F.functor.map (ModuleCat.ofHom N'.subtype)).hom)
          (fun x => h ⟨x, rfl⟩)
      have hk : ModuleCat.ofHom k ≫ F.functor.map (ModuleCat.ofHom N'.subtype)
          = F.functor.map (ModuleCat.ofHom N.subtype) := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        have := (LinearEquiv.ofInjective _ inj).apply_symm_apply
          ((F.functor.map (ModuleCat.ofHom N.subtype)).hom.codRestrict
            (LinearMap.range (F.functor.map (ModuleCat.ofHom N'.subtype)).hom)
            (fun x => h ⟨x, rfl⟩) x)
        exact congrArg Subtype.val this
      have e : F.functor.preimage (ModuleCat.ofHom k) ≫ ModuleCat.ofHom N'.subtype
          = ModuleCat.ofHom N.subtype := by
        apply F.functor.map_injective
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_preimage, hk]
      intro x hx
      have := congrArg (fun m => m.hom (⟨x, hx⟩ : N)) e
      change (((F.functor.preimage (ModuleCat.ofHom k)).hom (⟨x, hx⟩ : N) : N') : M) = x at this
      rw [← this]
      exact Subtype.prop _
    · intro h
      have e : ModuleCat.ofHom N.subtype
          = ModuleCat.ofHom (Submodule.inclusion h) ≫ ModuleCat.ofHom N'.subtype := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        rfl
      simp only [Φf]
      rw [e, CategoryTheory.Functor.map_comp, ModuleCat.hom_comp]
      exact LinearMap.range_comp_le_range _ _
  have hsurj : Function.Surjective Φf := by
    intro K
    have m1 : Mono (ModuleCat.ofHom K.subtype) :=
      (ModuleCat.mono_iff_injective _).2 K.injective_subtype
    let j := F.inverse.map (ModuleCat.ofHom K.subtype) ≫ F.unitInv.app M
    have mj : Mono j := mono_j F (ModuleCat.ofHom K.subtype)
    have jinj : Function.Injective j.hom := (ModuleCat.mono_iff_injective j).1 mj
    refine ⟨LinearMap.range j.hom, ?_⟩
    let e := (LinearEquiv.ofInjective j.hom jinj).toModuleIso
    have he : ModuleCat.ofHom (LinearMap.range j.hom).subtype = e.inv ≫ j := by
      rw [Iso.eq_inv_comp]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl
    have hj : F.functor.map j = F.counit.app _ ≫ ModuleCat.ofHom K.subtype := by
      simp only [j, CategoryTheory.Functor.map_comp]
      rw [← F.counit_app_functor]
      exact F.counit.naturality (ModuleCat.ofHom K.subtype)
    have h2 : F.functor.map (ModuleCat.ofHom (LinearMap.range j.hom).subtype)
        = (F.functor.map e.inv ≫ F.counit.app _) ≫ ModuleCat.ofHom K.subtype := by
      rw [he, CategoryTheory.Functor.map_comp, hj, Category.assoc]
    have ei : Epi (F.functor.map e.inv ≫ F.counit.app (ModuleCat.of S K)) := epi_j F e.inv
    have es := (ModuleCat.epi_iff_surjective _).1 ei
    exact (congrArg (fun m => LinearMap.range m.hom) h2).trans
      (range_comp_subtype K _ _ es)
  let Φ : Submodule R M ≃o Submodule S (F.functor.obj M) :=
    RelIso.ofSurjective (OrderEmbedding.ofMapLEIff Φf hle) hsurj
  have h1 : ⨆ x : F.functor.obj M, Φ.symm (Submodule.span S {x}) = ⊤ := by
    rw [← Φ.symm.map_iSup]
    have : ⨆ x : F.functor.obj M, Submodule.span S {x} = ⊤ :=
      eq_top_iff.2 (fun x _ => Submodule.mem_iSup_of_mem x (Submodule.mem_span_singleton_self x))
    rw [this, Φ.symm.map_top]
  obtain ⟨g, hg⟩ := (Module.Finite.fg_top : (⊤ : Submodule R M).FG)
  have h3 : ∀ a : M, ∃ s : Finset (F.functor.obj M),
      a ∈ ⨆ x ∈ s, Φ.symm (Submodule.span S {x}) := by
    intro a
    apply Submodule.exists_finset_of_mem_iSup
    rw [h1]
    trivial
  choose s hs using h3
  classical
  let T := g.biUnion s
  have h4 : (⊤ : Submodule R M) ≤ ⨆ x ∈ T, Φ.symm (Submodule.span S {x}) := by
    rw [← hg, Submodule.span_le]
    intro a ha
    have : (⨆ x ∈ s a, Φ.symm (Submodule.span S {x}))
        ≤ ⨆ x ∈ T, Φ.symm (Submodule.span S {x}) :=
      iSup₂_le fun x hx => le_iSup₂_of_le x (Finset.mem_biUnion.2 ⟨a, ha, hx⟩) le_rfl
    exact this (hs a)
  have h5 : (⊤ : Submodule S (F.functor.obj M)) ≤ ⨆ x ∈ T, Submodule.span S {x} := by
    have := Φ.monotone h4
    rw [Φ.map_top] at this
    simpa only [OrderIso.map_iSup, OrderIso.apply_symm_apply] using this
  refine ⟨⟨T, eq_top_iff.2 (h5.trans ?_)⟩⟩
  exact iSup₂_le fun x hx => Submodule.span_mono (Set.singleton_subset_iff.2 hx)

lemma forward (F : ModuleCat.{u} R ≌ ModuleCat.{u} S) :
    Nonempty (FGModuleCat.{u} R ≌ FGModuleCat.{u} S) := by
  let Φ : FGModuleCat.{u} R ⥤ FGModuleCat.{u} S :=
    ObjectProperty.lift (ModuleCat.isFG S) (ObjectProperty.ι (ModuleCat.isFG R) ⋙ F.functor)
      (fun X => by
        have : Module.Finite R X.obj := X.property
        exact fin_of_equiv F X.obj)
  have h1 : Φ.Faithful := by
    constructor
    intro X Y a b h
    apply ObjectProperty.hom_ext
    apply F.functor.map_injective
    exact congrArg (fun m => m.hom) h
  have h2 : Φ.Full := by
    constructor
    intro X Y g
    refine ⟨ObjectProperty.homMk (F.functor.preimage g.hom), ?_⟩
    apply ObjectProperty.hom_ext
    exact F.functor.map_preimage g.hom
  have h3 : Φ.EssSurj := by
    constructor
    intro Y
    have : Module.Finite S Y.obj := Y.property
    have hf : Module.Finite R (F.inverse.obj Y.obj) := fin_of_equiv F.symm Y.obj
    refine ⟨⟨F.inverse.obj Y.obj, hf⟩, ⟨?_⟩⟩
    exact ObjectProperty.isoMk _ (F.counitIso.app Y.obj)
  have : Φ.IsEquivalence := { }
  exact ⟨Φ.asEquivalence⟩

end Forward

section Morita

variable {R S : Type u} [Ring R] [Ring S] {P : Type u} [AddCommGroup P] [Module S P]

def H (_θ : R →+* (Module.End S P)ᵐᵒᵖ) (M : Type u) [AddCommGroup M] [Module S M] : Type u :=
  P →ₗ[S] M

variable (θ : R →+* (Module.End S P)ᵐᵒᵖ)

instance (M : Type u) [AddCommGroup M] [Module S M] : AddCommGroup (H θ M) :=
  inferInstanceAs (AddCommGroup (P →ₗ[S] M))

variable {M N : Type u} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]

def mk (h : P →ₗ[S] M) : H θ M := h
def un (h : H θ M) : P →ₗ[S] M := h

instance : Module R (H θ M) where
  smul r h := mk θ (un θ h ∘ₗ (θ r).unop)
  one_smul h := by
    change un θ h ∘ₗ (θ 1).unop = un θ h
    rw [map_one]; rfl
  mul_smul a b h := by
    change un θ h ∘ₗ (θ (a * b)).unop = (un θ h ∘ₗ (θ b).unop) ∘ₗ (θ a).unop
    rw [map_mul]; rfl
  smul_zero r := by
    change (0 : P →ₗ[S] M) ∘ₗ (θ r).unop = 0
    exact LinearMap.zero_comp _
  smul_add r a b := by
    change (un θ a + un θ b) ∘ₗ (θ r).unop = un θ a ∘ₗ (θ r).unop + un θ b ∘ₗ (θ r).unop
    exact LinearMap.add_comp _ _ _
  add_smul a b h := by
    change un θ h ∘ₗ (θ (a + b)).unop = un θ h ∘ₗ (θ a).unop + un θ h ∘ₗ (θ b).unop
    rw [map_add, MulOpposite.unop_add]
    exact LinearMap.comp_add _ _ _
  zero_smul h := by
    change un θ h ∘ₗ (θ 0).unop = 0
    rw [map_zero, MulOpposite.unop_zero]
    exact LinearMap.comp_zero _

def push (g : M →ₗ[S] N) : H θ M →ₗ[R] H θ N where
  toFun h := mk θ (g ∘ₗ un θ h)
  map_add' a b := by
    change g ∘ₗ (un θ a + un θ b) = g ∘ₗ un θ a + g ∘ₗ un θ b
    exact LinearMap.comp_add _ _ _
  map_smul' _ _ := rfl

def T : ModuleCat.{u} S ⥤ ModuleCat.{u} R where
  obj M := ModuleCat.of R (H θ M)
  map g := ModuleCat.ofHom (push θ g.hom)
  map_id _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  map_comp _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

variable {n : ℕ} (f : Fin n → (P →ₗ[S] S)) (p : Fin n → P)

lemma decomp (hfp : ∑ i, f i (p i) = 1) {A : Type u} [AddCommGroup A] [Module S A] (m : A) :
    ∑ i, (f i).smulRight m (p i) = m := by
  simp only [LinearMap.smulRight_apply]
  rw [← Finset.sum_smul, hfp, one_smul]

lemma faithful (hfp : ∑ i, f i (p i) = 1) : (T θ).Faithful := by
  constructor
  intro X Y a b hab
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  have key : ∀ h : P →ₗ[S] X, a.hom ∘ₗ h = b.hom ∘ₗ h := fun h =>
    congrArg (fun q => un θ (q.hom (mk θ h))) hab
  rw [← decomp f p hfp m, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (key ((f i).smulRight m)) (p i)

lemma full (hθ : Function.Surjective θ) (hfp : ∑ i, f i (p i) = 1) : (T θ).Full := by
  constructor
  intro X Y φ'
  let φ : H θ X →ₗ[R] H θ Y := φ'.hom
  let g0 : X → Y := fun m => ∑ i, un θ (φ (mk θ ((f i).smulRight m))) (p i)
  have gadd : ∀ a b, g0 (a + b) = g0 a + g0 b := by
    intro a b
    simp only [g0]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : mk θ ((f i).smulRight (a + b))
        = mk θ ((f i).smulRight a) + mk θ ((f i).smulRight b) := by
      change (f i).smulRight (a + b) = (f i).smulRight a + (f i).smulRight b
      apply LinearMap.ext
      intro y
      simp [smul_add]
    rw [e, map_add]
    rfl
  let g1 : X →+ Y := AddMonoidHom.mk' g0 gadd
  have key : ∀ (h : P →ₗ[S] X) (x : P), g0 (h x) = un θ (φ (mk θ h)) x := by
    intro h x
    have step : ∀ i, un θ (φ (mk θ ((f i).smulRight (h x)))) (p i)
        = un θ (φ (mk θ h)) (f i (p i) • x) := by
      intro i
      obtain ⟨r, hr⟩ := hθ (MulOpposite.op ((f i).smulRight x))
      have e : mk θ ((f i).smulRight (h x)) = r • mk θ h := by
        change (f i).smulRight (h x) = h ∘ₗ (θ r).unop
        rw [hr]
        apply LinearMap.ext
        intro y
        simp
      rw [e, map_smul]
      change un θ (φ (mk θ h)) ((θ r).unop (p i)) = _
      rw [hr]
      rfl
    simp only [g0, step]
    rw [← map_sum, ← Finset.sum_smul, hfp, one_smul]
  have gsmul : ∀ (s : S) (m : X), g0 (s • m) = s • g0 m := by
    intro s m
    have e : s • m = ∑ i, (f i).smulRight m (s • p i) := by
      conv_lhs => rw [← decomp f p hfp m]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
    have e2 : g0 (∑ i, (f i).smulRight m (s • p i))
        = ∑ i, g0 ((f i).smulRight m (s • p i)) :=
      map_sum g1 _ _
    have e3 : ∀ i, g0 ((f i).smulRight m (s • p i))
        = s • un θ (φ (mk θ ((f i).smulRight m))) (p i) := by
      intro i
      rw [key ((f i).smulRight m) (s • p i), map_smul]
    rw [e, e2, Finset.sum_congr rfl (fun i _ => e3 i), ← Finset.smul_sum]
  let g : X →ₗ[S] Y := { toFun := g0, map_add' := gadd, map_smul' := gsmul }
  refine ⟨ModuleCat.ofHom g, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro h
  change g ∘ₗ un θ h = un θ (φ h)
  apply LinearMap.ext
  intro x
  exact key (un θ h) x

noncomputable def Φ (I : Type u) : (I →₀ R) →ₗ[R] H θ (I →₀ P) :=
  Finsupp.linearCombination R (fun i => mk θ (Finsupp.lsingle i))

lemma Φ_single (I : Type u) (i : I) : Φ θ I (Finsupp.single i 1) = mk θ (Finsupp.lsingle i) := by
  simp [Φ]

lemma Φ_apply (I : Type u) (c : I →₀ R) (y : P) (i : I) :
    un θ (Φ θ I c) y i = (θ (c i)).unop y := by
  classical
  let ev : H θ (I →₀ P) →+ P := AddMonoidHom.mk' (fun h => un θ h y i) (fun _ _ => rfl)
  change ev (Φ θ I c) = _
  rw [Φ, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  have e : ∀ j, ev (c j • mk θ (Finsupp.lsingle j))
      = if j = i then (θ (c j)).unop y else 0 := by
    intro j
    change (Finsupp.single j ((θ (c j)).unop y) : I →₀ P) i = _
    rw [Finsupp.single_apply]
  simp only [e]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, map_zero, MulOpposite.unop_zero]
    rfl

lemma Φ_inj (hθ : Function.Injective θ) (I : Type u) : Function.Injective (Φ θ I) := by
  intro a b hab
  ext i
  apply hθ
  apply MulOpposite.unop_injective
  apply LinearMap.ext
  intro y
  rw [← Φ_apply θ I a y i, ← Φ_apply θ I b y i, hab]

lemma Φ_surj [Module.Finite S P] (hθ : Function.Surjective θ) (I : Type u) :
    Function.Surjective (Φ θ I) := by
  classical
  intro h'
  let h : P →ₗ[S] (I →₀ P) := un θ h'
  obtain ⟨g, hg⟩ := (Module.Finite.fg_top : (⊤ : Submodule S P).FG)
  let t : Finset I := g.biUnion (fun a => (h a).support)
  have hsup : Submodule.map h ⊤ ≤ Finsupp.supported P S (t : Set I) := by
    rw [← hg, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, Finsupp.mem_supported]
    exact Finset.coe_subset.2 (Finset.subset_biUnion_of_mem (fun a => (h a).support) ha)
  choose r hr using fun i : I => hθ (MulOpposite.op (Finsupp.lapply i ∘ₗ h))
  let c : I →₀ R := Finsupp.onFinset t (fun i => if i ∈ t then r i else 0)
    (fun i hi => by
      by_contra hc
      exact hi (if_neg hc))
  refine ⟨c, ?_⟩
  change un θ (Φ θ I c) = h
  apply LinearMap.ext
  intro y
  apply Finsupp.ext
  intro i
  rw [Φ_apply]
  change (θ (if i ∈ t then r i else 0)).unop y = h y i
  split_ifs with hi
  · rw [hr]
    rfl
  · rw [map_zero, MulOpposite.unop_zero]
    have hy : h y ∈ Finsupp.supported P S (t : Set I) := hsup ⟨y, trivial, rfl⟩
    rw [Finsupp.mem_supported] at hy
    have : i ∉ (h y).support := fun hc => hi (hy hc)
    rw [Finsupp.notMem_support_iff.1 this]
    rfl

lemma essSurj [Module.Finite S P] [Module.Projective S P]
    (hi : Function.Injective θ) (hs : Function.Surjective θ) : (T θ).EssSurj := by
  constructor
  intro X
  let π : (X →₀ R) →ₗ[R] X := Finsupp.linearCombination R (id : X → X)
  have πs : Function.Surjective π := fun x => ⟨Finsupp.single x 1, by simp [π]⟩
  let K := LinearMap.ker π
  let ρ : (K →₀ R) →ₗ[R] (X →₀ R) := Finsupp.linearCombination R (fun k : K => (k : X →₀ R))
  have hρ : ∀ c, c ∈ K ↔ ∃ d, ρ d = c := by
    intro c
    constructor
    · intro hc
      exact ⟨Finsupp.single ⟨c, hc⟩ 1, by simp [ρ]⟩
    · rintro ⟨d, rfl⟩
      simp only [ρ, Finsupp.linearCombination_apply, Finsupp.sum]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ k.2
  let δ : (K →₀ P) →ₗ[S] (X →₀ P) :=
    Finsupp.lsum ℕ (fun k : K => un θ (Φ θ X (k : X →₀ R)))
  have comm : (push θ δ) ∘ₗ (Φ θ K) = (Φ θ X) ∘ₗ ρ := by
    apply Finsupp.lhom_ext
    intro k r
    have e : (Finsupp.single k r : K →₀ R) = r • Finsupp.single k 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul]
    congr 1
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Φ_single]
    have e2 : ρ (Finsupp.single k 1) = (k : X →₀ R) := by simp [ρ]
    rw [e2]
    change δ ∘ₗ Finsupp.lsingle k = un θ (Φ θ X (k : X →₀ R))
    apply LinearMap.ext
    intro y
    simp [δ]
  have comm' : ∀ d, δ ∘ₗ un θ (Φ θ K d) = un θ (Φ θ X (ρ d)) := fun d =>
    LinearMap.congr_fun comm d
  let q := (LinearMap.range δ).mkQ
  let Ψ : (X →₀ R) →ₗ[R] H θ ((X →₀ P) ⧸ LinearMap.range δ) := push θ q ∘ₗ Φ θ X
  have Ψs : Function.Surjective Ψ := by
    intro h
    obtain ⟨l, hl⟩ := Module.projective_lifting_property q (un θ h)
      (Submodule.mkQ_surjective _)
    obtain ⟨c, hc⟩ := Φ_surj θ hs X (mk θ l)
    refine ⟨c, ?_⟩
    change q ∘ₗ un θ (Φ θ X c) = un θ h
    rw [hc]
    exact hl
  have Ψk : LinearMap.ker π = LinearMap.ker Ψ := by
    ext c
    rw [LinearMap.mem_ker (f := Ψ)]
    change c ∈ K ↔ _
    constructor
    · intro hc
      obtain ⟨d, rfl⟩ := (hρ c).1 hc
      change q ∘ₗ un θ (Φ θ X (ρ d)) = (0 : P →ₗ[S] ((X →₀ P) ⧸ LinearMap.range δ))
      rw [← comm']
      apply LinearMap.ext
      intro y
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩
    · intro hc
      have hc' : q ∘ₗ un θ (Φ θ X c) = (0 : P →ₗ[S] ((X →₀ P) ⧸ LinearMap.range δ)) := hc
      have hm : ∀ y, un θ (Φ θ X c) y ∈ LinearMap.range δ := fun y =>
        (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun hc' y)
      obtain ⟨l, hl⟩ := Module.projective_lifting_property δ.rangeRestrict
        ((un θ (Φ θ X c)).codRestrict (LinearMap.range δ) hm) δ.surjective_rangeRestrict
      obtain ⟨d, hd⟩ := Φ_surj θ hs K (mk θ l)
      refine (hρ c).2 ⟨d, ?_⟩
      apply Φ_inj θ hi X
      change un θ (Φ θ X (ρ d)) = un θ (Φ θ X c)
      rw [← comm', hd]
      apply LinearMap.ext
      intro y
      exact congrArg Subtype.val (LinearMap.congr_fun hl y)
  let E : X ≃ₗ[R] H θ ((X →₀ P) ⧸ LinearMap.range δ) :=
    (π.quotKerEquivOfSurjective πs).symm.trans
      ((Submodule.quotEquivOfEq _ _ Ψk).trans (Ψ.quotKerEquivOfSurjective Ψs))
  exact ⟨ModuleCat.of S ((X →₀ P) ⧸ LinearMap.range δ), ⟨E.symm.toModuleIso⟩⟩

lemma morita [Module.Finite S P] [Module.Projective S P]
    (hi : Function.Injective θ) (hs : Function.Surjective θ)
    (hfp : ∑ i, f i (p i) = 1) : Nonempty (ModuleCat.{u} R ≌ ModuleCat.{u} S) := by
  have h1 := faithful θ f p hfp
  have h2 := full θ f p hs hfp
  have h3 := essSurj θ hi hs
  have : (T θ).IsEquivalence := { }
  exact ⟨(T θ).asEquivalence.symm⟩

end Morita

section Backward

variable {R S : Type u} [Ring R] [Ring S]

lemma fg_ext {A B : FGModuleCat.{u} R} {f g : A ⟶ B}
    (h : ∀ x, f.hom.hom x = g.hom.hom x) : f = g := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  exact LinearMap.ext h

lemma biprods : HasBinaryBiproducts (FGModuleCat.{u} R) := by
  constructor
  intro X Y
  have : Module.Finite R X.obj := X.property
  have : Module.Finite R Y.obj := Y.property
  let Z : FGModuleCat.{u} R := FGModuleCat.of R (X.obj × Y.obj)
  let b : BinaryBicone X Y :=
    { pt := Z
      fst := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.fst R X.obj Y.obj))
      snd := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.snd R X.obj Y.obj))
      inl := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.inl R X.obj Y.obj))
      inr := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.inr R X.obj Y.obj))
      inl_fst := fg_ext fun _ => rfl
      inl_snd := fg_ext fun _ => rfl
      inr_fst := fg_ext fun _ => rfl
      inr_snd := fg_ext fun _ => rfl }
  refine hasBinaryBiproduct_of_total b (fg_ext fun x => ?_)
  have key : ∀ y : X.obj × Y.obj, ((y.1, 0) : X.obj × Y.obj) + (0, y.2) = y := fun y =>
    Prod.ext (add_zero _) (zero_add _)
  exact key x

lemma surj_of_epi {A B : FGModuleCat.{u} R} (f : A ⟶ B) [Epi f] :
    Function.Surjective f.hom.hom := by
  have : Module.Finite R B.obj := B.property
  let Q : FGModuleCat.{u} R := FGModuleCat.of R (B.obj ⧸ LinearMap.range f.hom.hom)
  let a : B ⟶ Q := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.range f.hom.hom).mkQ)
  let z : B ⟶ Q := ObjectProperty.homMk (ModuleCat.ofHom 0)
  have e : f ≫ a = f ≫ z := fg_ext fun x =>
    (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
  have e' : a = z := (cancel_epi f).1 e
  intro y
  have : a.hom.hom y = z.hom.hom y := by rw [e']
  exact (Submodule.Quotient.mk_eq_zero (LinearMap.range f.hom.hom)).1 this

lemma epi_of_surj {A B : FGModuleCat.{u} R} (f : A ⟶ B)
    (h : Function.Surjective f.hom.hom) : Epi f := by
  constructor
  intro Z a b e
  apply fg_ext
  intro y
  obtain ⟨x, rfl⟩ := h y
  exact congrArg (fun m => m.hom.hom x) e

lemma backward (F : FGModuleCat.{u} R ≌ FGModuleCat.{u} S) :
    Nonempty (ModuleCat.{u} R ≌ ModuleCat.{u} S) := by
  have := biprods (R := R)
  have := biprods (R := S)
  have : F.functor.Additive := by
    have : PreservesBinaryBiproducts F.functor :=
      preservesBinaryBiproducts_of_preservesBinaryProducts F.functor
    exact CategoryTheory.Functor.additive_of_preservesBinaryBiproducts F.functor
  let RR : FGModuleCat.{u} R := FGModuleCat.of R R
  let SS : FGModuleCat.{u} S := FGModuleCat.of S S
  let P := (F.functor.obj RR).obj
  have Pfin : Module.Finite S P := (F.functor.obj RR).property
  have Pproj : Module.Projective S P := by
    obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' S P
    let Q : FGModuleCat.{u} S := FGModuleCat.of S (ULift.{u} (Fin n) → S)
    let e : (ULift.{u} (Fin n) → S) ≃ₗ[S] (Fin n → S) :=
      LinearEquiv.funCongrLeft S S Equiv.ulift.symm
    let π' : Q ⟶ F.functor.obj RR :=
      ObjectProperty.homMk (ModuleCat.ofHom (π ∘ₗ e.toLinearMap))
    have : Epi π' := epi_of_surj π' (hπ.comp e.surjective)
    let w : F.inverse.obj Q ⟶ RR := F.inverse.map π' ≫ F.unitInv.app RR
    have : Epi w := epi_comp _ _
    obtain ⟨z, hz⟩ := surj_of_epi w (1 : R)
    let h : RR ⟶ F.inverse.obj Q :=
      ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ z))
    have hw : h ≫ w = 𝟙 RR := by
      apply fg_ext
      intro (x : R)
      change w.hom.hom (x • z) = x
      rw [map_smul, hz]
      exact mul_one x
    have hFw : F.functor.map w = F.counit.app Q ≫ π' := by
      simp only [w, CategoryTheory.Functor.map_comp]
      rw [← F.counit_app_functor]
      exact F.counit.naturality π'
    have hsec : (F.functor.map h ≫ F.counit.app Q) ≫ π' = 𝟙 (F.functor.obj RR) := by
      rw [Category.assoc, ← hFw, ← CategoryTheory.Functor.map_comp, hw,
        CategoryTheory.Functor.map_id]
    refine Module.Projective.of_split (M := ULift.{u} (Fin n) → S)
      (F.functor.map h ≫ F.counit.app Q).hom.hom π'.hom.hom ?_
    apply LinearMap.ext
    intro x
    exact congrArg (fun m => m.hom.hom x) hsec
  have gen : ∃ (n : ℕ) (f : Fin n → (P →ₗ[S] S)) (p : Fin n → P), ∑ i, f i (p i) = 1 := by
    have : Module.Finite R (F.inverse.obj SS).obj := (F.inverse.obj SS).property
    obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R (F.inverse.obj SS).obj
    let X : FGModuleCat.{u} R := FGModuleCat.of R (Fin n → R)
    let π' : X ⟶ F.inverse.obj SS := ObjectProperty.homMk (ModuleCat.ofHom π)
    have : Epi π' := epi_of_surj π' hπ
    let ι : Fin n → (RR ⟶ X) := fun i =>
      ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.single R (fun _ : Fin n => R) i))
    let pr : Fin n → (X ⟶ RR) := fun i =>
      ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.proj (R := R) (φ := fun _ : Fin n => R) i))
    have htot : ∑ i, pr i ≫ ι i = 𝟙 X := by
      apply fg_ext
      intro (x : Fin n → R)
      let ev : (X ⟶ X) →+ (Fin n → R) :=
        AddMonoidHom.mk' (fun m => m.hom.hom x) (fun _ _ => rfl)
      change ev (∑ i, pr i ≫ ι i) = x
      rw [map_sum]
      change ∑ i, Pi.single i (x i) = x
      exact Finset.univ_sum_single x
    have hF : ∑ i, F.functor.map (pr i) ≫ F.functor.map (ι i) = 𝟙 (F.functor.obj X) := by
      simp only [← CategoryTheory.Functor.map_comp]
      rw [← CategoryTheory.Functor.map_sum, htot, CategoryTheory.Functor.map_id]
    let w : F.functor.obj X ⟶ SS := F.functor.map π' ≫ F.counit.app SS
    have : Epi w := epi_comp _ _
    obtain ⟨z, hz⟩ := surj_of_epi w (1 : S)
    refine ⟨n, fun i => (F.functor.map (ι i) ≫ w).hom.hom,
      fun i => (F.functor.map (pr i)).hom.hom z, ?_⟩
    let ev : (F.functor.obj X ⟶ F.functor.obj X) →+ (F.functor.obj X).obj :=
      AddMonoidHom.mk' (fun m => m.hom.hom z) (fun _ _ => rfl)
    have h1 : ∑ i, (F.functor.map (ι i)).hom.hom ((F.functor.map (pr i)).hom.hom z) = z := by
      have := congrArg ev hF
      rw [map_sum] at this
      exact this
    have h2 := congrArg w.hom.hom h1
    rw [map_sum, hz] at h2
    exact h2
  obtain ⟨n, f, p, hfp⟩ := gen
  let ρ : R → (RR ⟶ RR) := fun r =>
    ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton R R r))
  let θ0 : R → Module.End S P := fun r => (F.functor.map (ρ r)).hom.hom
  have ρ1 : ρ 1 = 𝟙 RR := fg_ext fun (x : R) => by
    change x * 1 = x
    exact mul_one x
  have ρ0 : ρ 0 = 0 := fg_ext fun (x : R) => by
    change x * 0 = 0
    exact mul_zero x
  have ρmul : ∀ a b, ρ (a * b) = ρ a ≫ ρ b := fun a b => fg_ext fun (x : R) => by
    change x * (a * b) = (x * a) * b
    exact (mul_assoc _ _ _).symm
  have ρadd : ∀ a b, ρ (a + b) = ρ a + ρ b := fun a b => fg_ext fun (x : R) => by
    change x * (a + b) = x * a + x * b
    exact mul_add _ _ _
  let θ : R →+* (Module.End S P)ᵐᵒᵖ :=
    { toFun := fun r => MulOpposite.op (θ0 r)
      map_one' := by
        apply MulOpposite.unop_injective
        change (F.functor.map (ρ 1)).hom.hom = LinearMap.id
        rw [ρ1, CategoryTheory.Functor.map_id]
        rfl
      map_mul' := fun a b => by
        apply MulOpposite.unop_injective
        change (F.functor.map (ρ (a * b))).hom.hom = θ0 b ∘ₗ θ0 a
        rw [ρmul, CategoryTheory.Functor.map_comp]
        rfl
      map_zero' := by
        apply MulOpposite.unop_injective
        change (F.functor.map (ρ 0)).hom.hom = 0
        rw [ρ0, CategoryTheory.Functor.map_zero]
        rfl
      map_add' := fun a b => by
        apply MulOpposite.unop_injective
        change (F.functor.map (ρ (a + b))).hom.hom = θ0 a + θ0 b
        rw [ρadd, CategoryTheory.Functor.map_add]
        rfl }
  have θi : Function.Injective θ := by
    intro a b hab
    have h0 : θ0 a = θ0 b := congrArg MulOpposite.unop hab
    have h1 : F.functor.map (ρ a) = F.functor.map (ρ b) :=
      fg_ext fun x => LinearMap.congr_fun h0 x
    have h2 := F.functor.map_injective h1
    have h3 : (1 : R) * a = 1 * b := congrArg (fun m => m.hom.hom (1 : R)) h2
    simpa using h3
  have θs : Function.Surjective θ := by
    intro e'
    let e : P →ₗ[S] P := e'.unop
    let e1 : F.functor.obj RR ⟶ F.functor.obj RR := ObjectProperty.homMk (ModuleCat.ofHom e)
    let m := F.functor.preimage e1
    let m1 : R →ₗ[R] R := m.hom.hom
    refine ⟨m1 1, ?_⟩
    have hm : ρ (m1 1) = m := fg_ext fun (x : R) => by
      change x • m1 1 = m1 x
      rw [← map_smul, smul_eq_mul, mul_one]
    have hFm : F.functor.map (ρ (m1 1)) = e1 := by
      rw [hm]
      exact F.functor.map_preimage e1
    apply MulOpposite.unop_injective
    change (F.functor.map (ρ (m1 1))).hom.hom = e
    rw [hFm]
    rfl
  exact morita θ f p θi θs hfp

end Backward

end OMAHelp

theorem OMA.solution : type_of% @OMA.S_mo_495702.main := by
  intro R S _ _
  constructor
  · rintro ⟨F⟩
    exact OMAHelp.forward F
  · rintro ⟨F⟩
    exact OMAHelp.backward F
