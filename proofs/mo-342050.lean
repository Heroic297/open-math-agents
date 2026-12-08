import OMAStatements.S_mo_342050
import Mathlib

open OMA.S_mo_342050

theorem OMA.homExt342050 {C : SmallCat} {M : MonadOn C} {A B : CoEMObj M}
    (a b : CoEMHom A B) (h : a.hom = b.hom) : a = b := by
  cases a
  cases b
  cases h
  rfl

theorem OMA.strExt342050 {C : SmallCat} {M : MonadOn C} {A : EMAlg M}
    (a b : CoEMStr M A) (h : a.coalg = b.coalg) : a = b := by
  cases a
  cases b
  cases h
  rfl

def OMA.canStr342050 {C : SmallCat} (M : MonadOn C) (X : C.Obj) :
    CoEMStr M (freeAlg M X) where
  coalg := M.map (M.eta X)
  alg_comm := (M.mu_nat (M.eta X)).symm
  counit := M.mu_map_eta X
  coassoc := by
    show C.comp (M.map (M.eta X)) (M.map (M.map (M.eta X)))
      = C.comp (M.map (M.eta X)) (M.map (M.eta (M.T X)))
    rw [← M.map_comp, ← M.map_comp, M.eta_nat (M.eta X)]

def OMA.canLift342050 {C : SmallCat} (M : MonadOn C) : ComparisonLift M where
  str := OMA.canStr342050 M
  map := fun {X Y} f =>
    { hom := M.map f
      alg_comm := (M.mu_nat f).symm
      coalg_comm := by
        show C.comp (M.map (M.eta X)) (M.map (M.map f))
          = C.comp (M.map f) (M.map (M.eta Y))
        rw [← M.map_comp, ← M.map_comp, M.eta_nat f] }
  map_id := fun X => M.map_id X
  map_comp := fun f g => M.map_comp f g
  forget_map := fun _ => rfl
  unit_compat := fun _ => rfl

theorem OMA.unique342050 {C : SmallCat} (M : MonadOn C) (L : ComparisonLift M) :
    L = OMA.canLift342050 M := by
  obtain ⟨s, m, h1, h2, fm, uc⟩ := L
  have hs : s = OMA.canStr342050 M := by
    funext X
    apply OMA.strExt342050
    exact (uc X).trans (fm (M.eta X))
  subst hs
  have hm : @m = @(OMA.canLift342050 M).map := by
    funext X Y f
    apply OMA.homExt342050
    exact fm f
  subst hm
  rfl

def OMA.El342050 : Bool → Type
  | true => Unit
  | false => Bool

def OMA.cat342050 : SmallCat where
  Obj := Bool
  Hom := fun X Y => OMA.El342050 X → OMA.El342050 Y
  id := fun _ x => x
  comp := fun f g x => g (f x)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

def OMA.monad342050 : MonadOn OMA.cat342050 where
  T := fun _ => true
  map := fun _ x => x
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  eta := fun _ _ => ()
  eta_nat := fun _ => rfl
  mu := fun _ x => x
  mu_nat := fun _ => rfl
  mu_eta := fun _ => rfl
  mu_map_eta := fun _ => rfl
  mu_assoc := fun _ => rfl

theorem OMA.notFaithful342050 (L : ComparisonLift OMA.monad342050) :
    ¬ L.IsFaithful := by
  intro hL
  let f : OMA.cat342050.Hom false false := fun (x : Bool) => x
  let g : OMA.cat342050.Hom false false := fun (x : Bool) => Bool.not x
  have e : L.map f = L.map g :=
    OMA.homExt342050 _ _ ((L.forget_map f).trans (L.forget_map g).symm)
  have h : f = g := hL f g e
  have h0 : (fun x : Bool => x) = (fun x : Bool => Bool.not x) := h
  have h' : true = false := congrFun h0 true
  exact Bool.noConfusion h'

theorem OMA.solution : type_of% @OMA.S_mo_342050.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C M
    exact ⟨OMA.canLift342050 M, trivial, fun L _ => OMA.unique342050 M L⟩
  · intro C M L
    constructor
    · intro hL X Y f g h
      exact hL f g (OMA.homExt342050 _ _
        ((L.forget_map f).trans (h.trans (L.forget_map g).symm)))
    · intro h X Y f g e
      exact h f g ((L.forget_map f).symm.trans
        ((congrArg CoEMHom.hom e).trans (L.forget_map g)))
  · intro C L
    constructor
    · refine ⟨{ toFun := fun X =>
                  ⟨⟨X, C.id X, C.id_comp _, rfl⟩,
                   ⟨C.id X, rfl, C.id_comp _, rfl⟩⟩
                invFun := fun A => A.toAlg.carrier
                left_inv := fun _ => rfl
                right_inv := ?_ }⟩
      intro A
      obtain ⟨⟨c, a, u, as⟩, ⟨k, k1, k2, k3⟩⟩ := A
      have ha : a = C.id c := (C.id_comp a).symm.trans u
      subst ha
      have hk : k = C.id c := (C.comp_id k).symm.trans k2
      subst hk
      rfl
    · intro X Y
      have hX : ∀ Z : C.Obj, (L.str Z).coalg = C.id Z := fun Z =>
        (C.comp_id _).symm.trans (L.str Z).counit
      refine ⟨{ toFun := fun f => ⟨f, ?_, ?_⟩
                invFun := fun h => h.hom
                left_inv := fun _ => rfl
                right_inv := fun h => OMA.homExt342050 _ _ rfl }⟩
      · show C.comp (C.id X) f = C.comp f (C.id Y)
        rw [C.id_comp, C.comp_id]
      · exact (congrArg (fun k => C.comp k f) (hX X)).trans
          ((C.id_comp f).trans ((C.comp_id f).symm.trans
            (congrArg (fun k => C.comp f k) (hX Y)).symm))
  · exact ⟨OMA.cat342050, OMA.monad342050, OMA.notFaithful342050⟩
