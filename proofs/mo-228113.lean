import OMAStatements.S_mo_228113
import Mathlib

open OMA.S_mo_228113

namespace Aux228113

theorem key {X S : Type} [Semigroup S] (t e : S) (r : X → X → Prop) (f : X → S)
    (hf : Function.Injective f) (hD : ∀ s, s * t = e ↔ ∃ x, f x = s)
    (hr : ∀ x y, r x y ↔ f x * f y = e) :
    ∀ {n : Nat} (p : F MemAt n) (v : Fin n → X),
      Holds (mi r) p v ↔ Holds (si t e) (tr p) (fun i => f (v i)) := by
  intro n p
  induction p with
  | a q =>
    intro v
    cases q with
    | eq i j =>
      show v i = v j ↔ f (v i) = f (v j)
      exact hf.eq_iff.symm
    | mem i j =>
      show r (v i) (v j) ↔ f (v i) * f (v j) = e
      exact hr _ _
  | bot =>
    intro v
    exact Iff.rfl
  | imp p q ihp ihq =>
    intro v
    show (Holds (mi r) p v → Holds (mi r) q v) ↔
      (Holds (si t e) (tr p) (fun i => f (v i)) → Holds (si t e) (tr q) (fun i => f (v i)))
    exact imp_congr (ihp v) (ihq v)
  | @all m p ih =>
    intro v
    have hc : ∀ x : X, (fun i => f ((Fin.cons x v : Fin (m+1) → X) i))
        = (Fin.cons (f x) (fun i => f (v i)) : Fin (m+1) → S) := by
      intro x
      funext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j
        simp
    show (∀ x : X, Holds (mi r) p (Fin.cons x v)) ↔
      (∀ s : S, s * t = e → Holds (si t e) (tr p) (Fin.cons s (fun i => f (v i))))
    constructor
    · intro h s hs
      obtain ⟨x, rfl⟩ := (hD s).1 hs
      rw [← hc]
      exact (ih _).1 (h x)
    · intro h x
      apply (ih _).2
      rw [hc]
      exact h _ ((hD _).2 ⟨x, rfl⟩)

theorem key0 {X S : Type} [Semigroup S] (t e : S) (r : X → X → Prop) (f : X → S)
    (hf : Function.Injective f) (hD : ∀ s, s * t = e ↔ ∃ x, f x = s)
    (hr : ∀ x y, r x y ↔ f x * f y = e) (p : F MemAt 0) :
    Holds (mi r) p Fin.elim0 ↔ Holds (si t e) (tr p) Fin.elim0 := by
  have h := key t e r f hf hD hr p Fin.elim0
  have h0 : (fun i : Fin 0 => f (Fin.elim0 i)) = (Fin.elim0 : Fin 0 → S) := by
    funext i
    exact i.elim0
  rw [h0] at h
  exact h

inductive E (X : Type) where
  | gen (x : X)
  | t
  | e
  | z

open Classical in
noncomputable def mulE {X : Type} (r : X → X → Prop) : E X → E X → E X
  | .gen x, .gen y => if r x y then .e else .z
  | .gen _, .t => .e
  | _, _ => .z

theorem mulE_left {X : Type} (r : X → X → Prop) (a b c : E X) :
    mulE r (mulE r a b) c = .z := by
  have h : mulE r a b = .e ∨ mulE r a b = .z := by
    cases a <;> cases b <;> simp [mulE]
    exact Classical.em _
  rcases h with h | h <;> rw [h] <;> cases c <;> rfl

theorem mulE_right {X : Type} (r : X → X → Prop) (a b c : E X) :
    mulE r a (mulE r b c) = .z := by
  have h : mulE r b c = .e ∨ mulE r b c = .z := by
    cases b <;> cases c <;> simp [mulE]
    exact Classical.em _
  rcases h with h | h <;> rw [h] <;> cases a <;> rfl

@[simp] noncomputable def semi {X : Type} (r : X → X → Prop) : Semigroup (E X) where
  mul := mulE r
  mul_assoc a b c := (mulE_left r a b c).trans (mulE_right r a b c).symm

end Aux228113

open Aux228113

theorem OMA.solution : type_of% @OMA.S_mo_228113.main := by
  intro T
  constructor
  · rintro ⟨X, ⟨x0⟩, r, h⟩
    letI : Semigroup (E X) := semi r
    have hD : ∀ s : E X, s * E.t = E.e ↔ ∃ x, E.gen x = s := by
      intro s
      show mulE r s E.t = E.e ↔ ∃ x, E.gen x = s
      cases s <;> simp [mulE]
    have hr : ∀ x y : X, r x y ↔ (E.gen x : E X) * E.gen y = E.e := by
      intro x y
      show r x y ↔ mulE r (E.gen x) (E.gen y) = E.e
      by_cases hxy : r x y <;> simp [mulE, hxy]
    have hf : Function.Injective (E.gen : X → E X) := by
      intro a b hab
      exact E.gen.inj hab
    refine ⟨E X, semi r, E.t, E.e, ⟨E.gen x0, (hD _).2 ⟨x0, rfl⟩⟩, ?_⟩
    intro p hp
    exact (key0 E.t E.e r E.gen hf hD hr p).1 (h p hp)
  · rintro ⟨S, iS, t, e, ⟨x0, hx0⟩, h⟩
    refine ⟨{s : S // s * t = e}, ⟨⟨x0, hx0⟩⟩, fun a b => a.1 * b.1 = e, ?_⟩
    intro p hp
    refine (key0 t e (fun a b : {s : S // s * t = e} => a.1 * b.1 = e) Subtype.val
      Subtype.val_injective ?_ (fun _ _ => Iff.rfl) p).2 (h p hp)
    intro s
    constructor
    · intro hs
      exact ⟨⟨s, hs⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact x.2
