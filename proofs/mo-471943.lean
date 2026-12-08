import OMAStatements.S_mo_471943
import Mathlib

open OMA.S_mo_471943

lemma oma_cancel (C : SmallCat) {X Y Z : C.Obj} (h : X = Y) (h' : Y = X) (f : C.Hom X Z) :
    C.comp (eqToHom C h) (C.comp (eqToHom C h') f) = f := by
  subst h
  show C.comp (C.id X) (C.comp (C.id X) f) = f
  rw [C.id_comp, C.id_comp]

lemma oma_ext {I E B : SmallCat} {u : Functor I B} {p : Functor E B} {x y : PbObj u p}
    (f g : PbHom x y) (h1 : f.fst = g.fst) (h2 : f.snd = g.snd) : f = g := by
  cases f
  cases g
  cases h1
  cases h2
  rfl

lemma oma_fib (I E B : SmallCat) (u : Functor I B) (p : Functor E B)
    (hp : IsFibration p) : IsFibration (pbFst u p) := by
  intro x b1 f
  change I.Hom b1 x.i at f
  obtain ⟨e1, he, g, hg, hc⟩ := hp x.e (u.obj b1) (B.comp (u.map f) (eqToHom B x.eq))
  have compat : B.comp (u.map f) (eqToHom B x.eq) = B.comp (eqToHom B he.symm) (p.map g) := by
    rw [← hg, oma_cancel]
  let w : PbObj u p := ⟨b1, e1, he.symm⟩
  let g' : PbHom w x := ⟨f, g, compat⟩
  refine ⟨w, rfl, g', ?_, ?_⟩
  · show I.comp (I.id b1) f = f
    exact I.id_comp f
  · intro z h k hk
    change PbObj u p at z
    change PbHom z x at h
    change I.Hom z.i b1 at k
    change I.comp k f = h.fst at hk
    let k' : B.Hom (p.obj z.e) (p.obj e1) :=
      B.comp (eqToHom B z.eq.symm) (B.comp (u.map k) (eqToHom B he.symm))
    have hk' : B.comp k' (p.map g) = p.map h.snd := by
      have h1 : B.comp k' (p.map g)
          = B.comp (eqToHom B z.eq.symm) (B.comp (u.map h.fst) (eqToHom B x.eq)) := by
        show B.comp (B.comp (eqToHom B z.eq.symm) (B.comp (u.map k) (eqToHom B he.symm)))
          (p.map g) = _
        rw [B.assoc, B.assoc, ← compat, ← hk, u.map_comp, B.assoc]
      rw [h1, h.compat, oma_cancel]
    obtain ⟨m, ⟨hm1, hm2⟩, huniq⟩ := hc z.e h.snd k' hk'
    have mcompat : B.comp (u.map k) (eqToHom B he.symm) = B.comp (eqToHom B z.eq) (p.map m) := by
      rw [hm2]
      exact (oma_cancel B z.eq z.eq.symm _).symm
    let m' : PbHom z w := ⟨k, m, mcompat⟩
    refine ⟨m', ⟨?_, rfl⟩, ?_⟩
    · show pbComp m' g' = h
      exact oma_ext _ _ hk hm1
    · rintro n ⟨hn1, hn2⟩
      change PbHom z w at n
      change pbComp n g' = h at hn1
      change n.fst = k at hn2
      apply oma_ext n m' hn2
      show n.snd = m
      apply huniq
      refine ⟨congrArg PbHom.snd hn1, ?_⟩
      have hn3 : B.comp (u.map n.fst) (eqToHom B he.symm)
          = B.comp (eqToHom B z.eq) (p.map n.snd) := n.compat
      show p.map n.snd = B.comp (eqToHom B z.eq.symm) (B.comp (u.map k) (eqToHom B he.symm))
      rw [← hn2, hn3, oma_cancel]

theorem OMA.solution : type_of% @OMA.S_mo_471943.main := by
  refine ⟨oma_fib, ?_, ?_, ?_⟩
  · intro X I E B u p V F hobj hmap
    let H0 : Functor X (pbCat u p) :=
      { obj := fun x => (⟨V.obj x, F.obj x, hobj x⟩ : PbObj u p)
        map := fun {x y} f => (⟨V.map f, F.map f, hmap f⟩ :
          PbHom (⟨V.obj x, F.obj x, hobj x⟩ : PbObj u p) ⟨V.obj y, F.obj y, hobj y⟩)
        map_id := fun x => oma_ext _ _ (V.map_id x) (F.map_id x)
        map_comp := fun f g => oma_ext _ _ (V.map_comp f g) (F.map_comp f g) }
    refine ⟨H0, ⟨rfl, rfl⟩, ?_⟩
    rintro H ⟨h1, h2⟩
    subst h1
    subst h2
    rfl
  · intro X I E B u p H1 H2
    refine ⟨{
      toFun := fun α =>
        ⟨(⟨fun x => (α.app x).fst, fun f => congrArg PbHom.fst (α.naturality f)⟩,
          ⟨fun x => (α.app x).snd, fun f => congrArg PbHom.snd (α.naturality f)⟩),
          fun x => (α.app x).compat⟩
      invFun := fun q =>
        ⟨fun x => (⟨q.1.1.app x, q.1.2.app x, q.2 x⟩ : PbHom (H1.obj x) (H2.obj x)),
          fun f => oma_ext _ _ (q.1.1.naturality f) (q.1.2.naturality f)⟩
      left_inv := ?_
      right_inv := ?_ }⟩
    · intro α
      cases α
      rfl
    · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab⟩
      rfl
  · let B : SmallCat :=
      { Obj := Bool
        Hom := fun _ _ => Unit
        id := fun _ => ()
        comp := fun _ _ => ()
        id_comp := fun _ => rfl
        comp_id := fun _ => rfl
        assoc := fun _ _ _ => rfl }
    let E : SmallCat :=
      { Obj := Unit
        Hom := fun _ _ => Unit
        id := fun _ => ()
        comp := fun _ _ => ()
        id_comp := fun _ => rfl
        comp_id := fun _ => rfl
        assoc := fun _ _ _ => rfl }
    let p : Functor E B :=
      { obj := fun _ => true
        map := fun _ => ()
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    refine ⟨E, B, p, ?_⟩
    intro h
    obtain ⟨e1, he, _⟩ := h () false ()
    change true = false at he
    exact Bool.noConfusion he
