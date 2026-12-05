import OMAStatements.S_mo_191476
import Mathlib

open CategoryTheory

universe u1 v1 w1

lemma OMA.mo191476_nat {C : Type u1} [Groupoid.{v1} C] (G H : C ⥤ GrpCat.{w1})
    {b x y : C} (σ : H.obj b ⟶ G.obj b)
    (hσ : ∀ ℓ : b ⟶ b, H.map ℓ ≫ σ = σ ≫ G.map ℓ)
    (tx : b ⟶ x) (ty : b ⟶ y) (f : x ⟶ y) :
    H.map f ≫ (H.map (inv ty) ≫ σ ≫ G.map ty)
      = (H.map (inv tx) ≫ σ ≫ G.map tx) ≫ G.map f := by
  have h1 : f ≫ inv ty = inv tx ≫ (tx ≫ f ≫ inv ty) := by
    simp
  have h2 : (tx ≫ f ≫ inv ty) ≫ ty = tx ≫ f := by
    simp
  calc H.map f ≫ (H.map (inv ty) ≫ σ ≫ G.map ty)
      = H.map (f ≫ inv ty) ≫ σ ≫ G.map ty := by
        rw [H.map_comp, Category.assoc]
    _ = H.map (inv tx) ≫ (H.map (tx ≫ f ≫ inv ty) ≫ σ) ≫ G.map ty := by
        rw [h1, H.map_comp, ← h1]
        simp only [Category.assoc]
    _ = H.map (inv tx) ≫ σ ≫ G.map ((tx ≫ f ≫ inv ty) ≫ ty) := by
        rw [hσ, G.map_comp (tx ≫ f ≫ inv ty) ty]
        simp only [Category.assoc]
    _ = (H.map (inv tx) ≫ σ ≫ G.map tx) ≫ G.map f := by
        rw [h2, G.map_comp]
        simp only [Category.assoc]

theorem OMA.solution : type_of% @OMA.S_mo_191476.main := by
  intro C _ A _ G H i p _ _ _
  constructor
  · rintro ⟨s, hs⟩ x
    refine ⟨s.app x, ?_, ?_⟩
    · have := congrArg (fun t => NatTrans.app t x) hs
      simpa using this
    · intro ℓ
      exact s.naturality ℓ
  · intro h
    choose σ hσ1 hσ2 using h
    let r : Setoid C :=
      ⟨fun x y => Nonempty (x ⟶ y),
        ⟨fun x => ⟨𝟙 x⟩, fun ⟨f⟩ => ⟨inv f⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩⟩⟩
    have ht : ∀ x : C, Nonempty ((Quotient.mk r x).out ⟶ x) := fun x =>
      Quotient.mk_out (s := r) x
    let t : ∀ x : C, (Quotient.mk r x).out ⟶ x := fun x => Classical.choice (ht x)
    have key : ∀ (x y : C) (f : x ⟶ y) (q q' : Quotient r) (_ : q = q')
        (tx : q.out ⟶ x) (ty : q'.out ⟶ y),
        H.map f ≫ (H.map (inv ty) ≫ σ q'.out ≫ G.map ty)
          = (H.map (inv tx) ≫ σ q.out ≫ G.map tx) ≫ G.map f := by
      intro x y f q q' e tx ty
      subst e
      exact OMA.mo191476_nat G H (σ q.out) (hσ2 q.out) tx ty f
    let s : H ⟶ G :=
      { app := fun x => H.map (inv (t x)) ≫ σ (Quotient.mk r x).out ≫ G.map (t x)
        naturality := fun x y f =>
          key x y f (Quotient.mk r x) (Quotient.mk r y)
            (Quotient.sound (s := r) ⟨f⟩) (t x) (t y) }
    refine ⟨s, ?_⟩
    apply NatTrans.ext
    funext x
    change (H.map (inv (t x)) ≫ σ (Quotient.mk r x).out ≫ G.map (t x)) ≫ p.app x
      = 𝟙 (H.obj x)
    rw [Category.assoc, Category.assoc, p.naturality, ← Category.assoc (σ _), hσ1,
      Category.id_comp, ← H.map_comp, IsIso.inv_hom_id, H.map_id]
