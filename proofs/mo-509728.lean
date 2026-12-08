import OMAStatements.S_mo_509728
import Mathlib

open OMA.S_mo_509728

theorem omaSound (H : HeytingAlg) (val : Nat → H.Carrier) {a b : Formula}
    (h : Entails a b) : H.le (eval H val a) (eval H val b) := by
  induction h with
  | refl a => exact H.le_refl _
  | trans _ _ ih1 ih2 => exact H.le_trans ih1 ih2
  | bot_elim a => exact H.bot_le _
  | top_intro a => exact H.le_top _
  | and_elim_l a b => exact H.inf_le_left _ _
  | and_elim_r a b => exact H.inf_le_right _ _
  | and_intro _ _ ih1 ih2 => exact H.le_inf ih1 ih2
  | or_intro_l a b => exact H.le_sup_left _ _
  | or_intro_r a b => exact H.le_sup_right _ _
  | or_elim _ _ ih1 ih2 => exact H.sup_le ih1 ih2
  | imp_intro _ ih => exact H.le_himp_iff.mpr ih
  | imp_elim _ ih => exact H.le_himp_iff.mp ih

theorem omaValid {φ : Formula} (h : Provable φ) : ValidHeyting φ := by
  intro H val
  exact H.le_antisymm (H.le_top _) (omaSound H val h)

def omaSetoid : Setoid Formula where
  r a b := Entails a b ∧ Entails b a
  iseqv :=
    ⟨fun a => ⟨Entails.refl a, Entails.refl a⟩,
     fun h => ⟨h.2, h.1⟩,
     fun h k => ⟨Entails.trans h.1 k.1, Entails.trans k.2 h.2⟩⟩

theorem omaAndMono {a a' b b' : Formula} (h : Entails a a') (k : Entails b b') :
    Entails (Formula.and a b) (Formula.and a' b') :=
  Entails.and_intro (Entails.trans (Entails.and_elim_l a b) h)
    (Entails.trans (Entails.and_elim_r a b) k)

theorem omaOrMono {a a' b b' : Formula} (h : Entails a a') (k : Entails b b') :
    Entails (Formula.or a b) (Formula.or a' b') :=
  Entails.or_elim (Entails.trans h (Entails.or_intro_l a' b'))
    (Entails.trans k (Entails.or_intro_r a' b'))

theorem omaImpMono {a a' b b' : Formula} (h : Entails a' a) (k : Entails b b') :
    Entails (Formula.imp a b) (Formula.imp a' b') :=
  Entails.imp_intro
    (Entails.trans
      (Entails.and_intro (Entails.and_elim_l _ _)
        (Entails.trans (Entails.and_elim_r _ _) h))
      (Entails.trans (Entails.imp_elim (Entails.refl (Formula.imp a b))) k))

def omaAnd : Quotient omaSetoid → Quotient omaSetoid → Quotient omaSetoid :=
  Quotient.lift₂ (fun a b => Quotient.mk omaSetoid (Formula.and a b))
    (fun _ _ _ _ h k => Quotient.sound (s := omaSetoid)
      ⟨omaAndMono h.1 k.1, omaAndMono h.2 k.2⟩)

def omaOr : Quotient omaSetoid → Quotient omaSetoid → Quotient omaSetoid :=
  Quotient.lift₂ (fun a b => Quotient.mk omaSetoid (Formula.or a b))
    (fun _ _ _ _ h k => Quotient.sound (s := omaSetoid)
      ⟨omaOrMono h.1 k.1, omaOrMono h.2 k.2⟩)

def omaImp : Quotient omaSetoid → Quotient omaSetoid → Quotient omaSetoid :=
  Quotient.lift₂ (fun a b => Quotient.mk omaSetoid (Formula.imp a b))
    (fun _ _ _ _ h k => Quotient.sound (s := omaSetoid)
      ⟨omaImpMono h.2 k.1, omaImpMono h.1 k.2⟩)

def omaLe : Quotient omaSetoid → Quotient omaSetoid → Prop :=
  Quotient.lift₂ (fun a b => Entails a b)
    (fun _ _ _ _ h k => propext
      ⟨fun e => Entails.trans h.2 (Entails.trans e k.1),
       fun e => Entails.trans h.1 (Entails.trans e k.2)⟩)

def omaLind : HeytingAlg where
  Carrier := Quotient omaSetoid
  le := omaLe
  bot := Quotient.mk omaSetoid Formula.bot
  top := Quotient.mk omaSetoid Formula.top
  inf := omaAnd
  sup := omaOr
  himp := omaImp
  le_refl := by
    intro x
    induction x using Quotient.inductionOn with
    | h a => exact Entails.refl a
  le_trans := by
    intro x y z
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b =>
        induction z using Quotient.inductionOn with
        | h c => exact fun h k => Entails.trans h k
  le_antisymm := by
    intro x y
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b => exact fun h k => Quotient.sound (s := omaSetoid) ⟨h, k⟩
  bot_le := by
    intro x
    induction x using Quotient.inductionOn with
    | h a => exact Entails.bot_elim a
  le_top := by
    intro x
    induction x using Quotient.inductionOn with
    | h a => exact Entails.top_intro a
  inf_le_left := by
    intro x y
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b => exact Entails.and_elim_l a b
  inf_le_right := by
    intro x y
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b => exact Entails.and_elim_r a b
  le_inf := by
    intro z x y
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b =>
        induction z using Quotient.inductionOn with
        | h c => exact fun h k => Entails.and_intro h k
  le_sup_left := by
    intro x y
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b => exact Entails.or_intro_l a b
  le_sup_right := by
    intro x y
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b => exact Entails.or_intro_r a b
  sup_le := by
    intro x y z
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b =>
        induction z using Quotient.inductionOn with
        | h c => exact fun h k => Entails.or_elim h k
  le_himp_iff := by
    intro x y z
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b =>
        induction z using Quotient.inductionOn with
        | h c => exact ⟨fun h => Entails.imp_elim h, fun h => Entails.imp_intro h⟩

theorem omaEval (φ : Formula) :
    eval omaLind (fun n => Quotient.mk omaSetoid (Formula.var n)) φ
      = Quotient.mk omaSetoid φ := by
  induction φ with
  | var n => rfl
  | bot => rfl
  | top => rfl
  | and a b iha ihb =>
    simp only [eval]
    rw [iha, ihb]
    rfl
  | or a b iha ihb =>
    simp only [eval]
    rw [iha, ihb]
    rfl
  | imp a b iha ihb =>
    simp only [eval]
    rw [iha, ihb]
    rfl

def omaThree : HeytingAlg where
  Carrier := Fin 3
  le a b := a ≤ b
  bot := 0
  top := 2
  inf a b := min a b
  sup a b := max a b
  himp a b := if a ≤ b then 2 else b
  le_refl := by decide
  le_trans := fun h k => _root_.le_trans h k
  le_antisymm := fun h k => _root_.le_antisymm h k
  bot_le := by decide
  le_top := by decide
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := fun h k => _root_.le_min h k
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := fun h k => _root_.max_le h k
  le_himp_iff := by
    intro x y z
    revert x y z
    decide

theorem OMA.solution : type_of% @OMA.S_mo_509728.main := by
  refine ⟨fun φ => ⟨omaValid, ?_⟩, ?_⟩
  · intro h
    have h1 := h omaLind (fun n => Quotient.mk omaSetoid (Formula.var n))
    rw [omaEval] at h1
    have h2 := Quotient.exact (s := omaSetoid) h1
    exact h2.2
  · intro h
    have h1 := omaValid h omaThree (fun _ => (1 : Fin 3))
    have h2 : ¬ (max (1 : Fin 3) (if (1 : Fin 3) ≤ 0 then 2 else 0) = (2 : Fin 3)) := by
      decide
    exact h2 h1
