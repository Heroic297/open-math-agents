import OMAStatements.S_mo_111620
import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_111620

universe u w v₁ u₁

lemma oma_coker_zero {C : Type u₁} [Category.{v₁} C] {F G : C ⥤ AddCommGrpCat.{w}}
    (f : F ⟶ G) (T : C) (x : G.obj T) :
    (cokernel.π f).app T x = 0 ↔ ∃ y, f.app T y = x := by
  have h : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f)
  have h' := h.map ((evaluation C AddCommGrpCat.{w}).obj T)
  rw [ShortComplex.ab_exact_iff] at h'
  constructor
  · intro hx
    exact h' x hx
  · rintro ⟨y, rfl⟩
    exact ConcreteCategory.congr_hom (congr_app (cokernel.condition f) T) y

lemma oma_coker_surj {C : Type u₁} [Category.{v₁} C] {F G : C ⥤ AddCommGrpCat.{w}}
    (f : F ⟶ G) (T : C) : Function.Surjective ((cokernel.π f).app T) := by
  have : Epi ((cokernel.π f).app T) := inferInstance
  exact (AddCommGrpCat.epi_iff_surjective _).1 this

noncomputable def omaIncl {k : Type u} [Field k] (p : ℕ) [Fact p.Prime]
    (F : (SchemeOver k)ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) : primaryPresheaf p F ⟶ F where
  app T := AddCommGrpCat.ofHom (AddCommGroup.primaryComponent (F.obj T) p).subtype
  naturality := by
    intros
    rfl

lemma omaLands {k : Type u} [Field k] (p : ℕ) [Fact p.Prime]
    {F F' : (SchemeOver k)ᵒᵖ ⥤ AddCommGrpCat.{u + 1}} (η : F ⟶ F') :
    LandsInPrimary p (omaIncl p F ≫ η) := by
  intro T x
  obtain ⟨a, n, hn⟩ := x
  refine ⟨n, ?_⟩
  change p ^ n • η.app T a = 0
  rw [← map_nsmul, hn, map_zero]

noncomputable def omaMap {k : Type u} [Field k] (p : ℕ) [Fact p.Prime]
    {F F' : (SchemeOver k)ᵒᵖ ⥤ AddCommGrpCat.{u + 1}} (η : F ⟶ F') :
    primaryPresheaf p F ⟶ primaryPresheaf p F' :=
  factorThroughPrimary (omaLands p η)

theorem OMA.solution : type_of% @OMA.S_mo_111620.main := by
  intro p _ k _ _ _ A G i _ _ _ hi quotientA
  let J := Scheme.fppfTopology.over (Spec (CommRingCat.of k))
  let f := points.map i
  let g := factorThroughPrimary hi
  let π := cokernel.π f
  have w : g ≫ omaMap p π = 0 := by
    ext T x
    apply Subtype.ext
    change π.app T (f.app T x) = 0
    exact (oma_coker_zero f T _).2 ⟨x, rfl⟩
  let ψ : cokernel g ⟶ primaryPresheaf p (cokernel f) := cokernel.desc g (omaMap p π) w
  have hψ : ∀ T a, ψ.app T ((cokernel.π g).app T a) = (omaMap p π).app T a := by
    intro T a
    exact ConcreteCategory.congr_hom (congr_app (cokernel.π_desc g (omaMap p π) w) T) a
  have hiso : IsIso ψ := by
    have : ∀ T, IsIso (ψ.app T) := by
      intro T
      rw [ConcreteCategory.isIso_iff_bijective]
      constructor
      · have key : ∀ z, ψ.app T z = 0 → z = 0 := by
          intro z hz
          obtain ⟨a, rfl⟩ := oma_coker_surj g T z
          have hz0 : (omaMap p π).app T a = 0 := (hψ T a).symm.trans hz
          have hz' : π.app T a.1 = 0 := congrArg Subtype.val hz0
          obtain ⟨y, hy⟩ := (oma_coker_zero f T _).1 hz'
          refine (oma_coker_zero g T a).2 ⟨y, ?_⟩
          apply Subtype.ext
          exact hy
        intro z₁ z₂ h
        have := key (z₁ - z₂) (by rw [map_sub, h, sub_self])
        exact sub_eq_zero.1 this
      · intro z
        obtain ⟨c, n, hn⟩ := z
        obtain ⟨x, hx⟩ := oma_coker_surj f T c
        have h0 : π.app T (p ^ n • x) = 0 := by
          rw [map_nsmul]
          change p ^ n • (cokernel.π f).app T x = 0
          rw [hx]
          exact hn
        obtain ⟨y, hy⟩ := (oma_coker_zero f T _).1 h0
        obtain ⟨m, hm⟩ := hi T y
        have hx0 : p ^ (m + n) • x = 0 := by
          rw [pow_add, mul_nsmul']
          change p ^ m • f.app T y = 0 at hm
          rw [hy] at hm
          exact hm
        refine ⟨(cokernel.π g).app T ⟨x, m + n, hx0⟩, ?_⟩
        refine (hψ T _).trans ?_
        apply Subtype.ext
        exact hx
    exact NatIso.isIso_of_isIso_app ψ
  let F := cokernel f
  let η : F ⟶ ((fppfSheafify k).obj F).obj := toSheafify J F
  have hη := (J.W_iff_isLocallyBijective (toSheafify J F)).1 (J.W_toSheafify F)
  have hinj : Presheaf.IsLocallyInjective J η := hη.1
  have hsurj : Presheaf.IsLocallySurjective J η := hη.2
  have h1 : Presheaf.IsLocallyInjective J (omaMap p η) := by
    constructor
    intro X x y h
    have h' : η.app X x.1 = η.app X y.1 := congrArg Subtype.val h
    refine J.superset_covering ?_ (Presheaf.equalizerSieve_mem J η x.1 y.1 h')
    intro V a ha
    apply Subtype.ext
    exact ha
  have h2 : Presheaf.IsLocallySurjective J (omaMap p η) := by
    constructor
    intro U s
    obtain ⟨c, n, hn⟩ := s
    refine J.transitive (Presheaf.imageSieve_mem J η c) _ ?_
    intro V a ha
    obtain ⟨t, ht⟩ := ha
    have h0 : η.app (op V) (p ^ n • t) = η.app (op V) 0 := by
      rw [map_nsmul, map_zero, ht, ← map_nsmul, hn, map_zero]
    refine J.superset_covering ?_ (Presheaf.equalizerSieve_mem J η _ _ h0)
    intro W b hb
    have hb' : F.map b.op (p ^ n • t) = F.map b.op 0 := hb
    rw [map_nsmul, map_zero] at hb'
    refine ⟨⟨F.map b.op t, n, hb'⟩, ?_⟩
    apply Subtype.ext
    change η.app (op W) (F.map b.op t)
      = ((fppfSheafify k).obj F).obj.map (b ≫ a).op c
    rw [NatTrans.naturality_apply η b.op t, ht, op_comp, Functor.map_comp]
    rfl
  have h3 : IsIso ((fppfSheafify k).map (omaMap p η)) :=
    (J.W_iff _).1 ((J.W_iff_isLocallyBijective _).2 ⟨h1, h2⟩)
  have h4 : IsIso ((fppfSheafify k).map ψ) := inferInstance
  exact ⟨asIso ((fppfSheafify k).map ψ) ≪≫ asIso ((fppfSheafify k).map (omaMap p η))⟩
