import OMAStatements.S_mo_171573
import Mathlib

open OMA.S_mo_171573

universe u

namespace Sol171573

variable {k : Type u} [Field k]

def sh (W : Submodule k (ℤ → k))
    (h : ∀ (g : ℤ → k), g ∈ W → ∀ a : ℤ, (fun n => g (n+a)) ∈ W) (a : ℤ) : W →ₗ[k] W where
  toFun g := ⟨fun n => g.1 (n+a), h g.1 g.2 a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma key (W : Submodule k (ℤ → k)) [FiniteDimensional k W]
    (h : ∀ (g : ℤ → k), g ∈ W → ∀ a : ℤ, (fun n => g (n+a)) ∈ W)
    (v : W) (l : W →ₗ[k] k) : RepFun k (fun n => l (sh W h n v)) := by
  refine ⟨W, inferInstance, inferInstance, inferInstance, sh W h, v, l, ?_, ?_, fun n => rfl⟩
  · apply LinearMap.ext
    intro g
    apply Subtype.ext
    funext n
    show g.1 (n + 0) = g.1 n
    rw [add_zero]
  · intro a b
    apply LinearMap.ext
    intro g
    apply Subtype.ext
    funext n
    show g.1 (n + (a + b)) = g.1 (n + a + b)
    rw [add_assoc]

lemma rep_of_shift (f : ℤ → k) (hf : ShiftFinite k f) : RepFun k f := by
  obtain ⟨W, hW, hfW, h⟩ := hf
  have := key W h ⟨f, hfW⟩ ((LinearMap.proj 0).comp W.subtype)
  have e : (fun n => ((LinearMap.proj 0).comp W.subtype) (sh W h n ⟨f, hfW⟩)) = f := by
    funext n
    show f (0 + n) = f n
    rw [zero_add]
  rw [e] at this
  exact this

lemma shift_of_rep (f : ℤ → k) (hf : RepFun k f) : ShiftFinite k f := by
  obtain ⟨V, i1, i2, i3, r, v, l, _, hadd, hfv⟩ := hf
  let φ : (V →ₗ[k] k) →ₗ[k] (ℤ → k) :=
    { toFun := fun m n => m (r n v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨LinearMap.range φ, inferInstance, ⟨l, ?_⟩, ?_⟩
  · funext n
    exact (hfv n).symm
  · rintro g ⟨m, rfl⟩ a
    refine ⟨m.comp (r a), ?_⟩
    funext n
    show m (r a (r n v)) = m (r (n + a) v)
    rw [add_comm n a, hadd]
    rfl

lemma sf_add (f g : ℤ → k) (hf : ShiftFinite k f) (hg : ShiftFinite k g) :
    ShiftFinite k (f + g) := by
  obtain ⟨W, hW, hfW, h⟩ := hf
  obtain ⟨U, hU, hgU, h'⟩ := hg
  refine ⟨W ⊔ U, inferInstance, Submodule.add_mem_sup hfW hgU, ?_⟩
  intro x hx a
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.add_mem_sup (h y hy a) (h' z hz a)

lemma sf_mul (f g : ℤ → k) (hf : ShiftFinite k f) (hg : ShiftFinite k g) :
    ShiftFinite k (f * g) := by
  obtain ⟨W, hW, hfW, h⟩ := hf
  obtain ⟨U, hU, hgU, h'⟩ := hg
  have fin : FiniteDimensional k (W * U : Submodule k (ℤ → k)) :=
    Module.Finite.iff_fg.mpr
      (Submodule.FG.mul (Module.Finite.iff_fg.mp hW) (Module.Finite.iff_fg.mp hU))
  refine ⟨W * U, fin, Submodule.mul_mem_mul hfW hgU, ?_⟩
  intro x hx a
  refine Submodule.mul_induction_on (C := fun x => (fun n => x (n + a)) ∈ W * U) hx ?_ ?_
  · intro y hy z hz
    exact Submodule.mul_mem_mul (h y hy a) (h' z hz a)
  · intro y z hy hz
    exact add_mem hy hz

lemma sf_const (c : k) : ShiftFinite k (algebraMap k (ℤ → k) c) := by
  refine ⟨Submodule.span k {(1 : ℤ → k)}, inferInstance, ?_, ?_⟩
  · rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · intro g hg a
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hg
    exact Submodule.mem_span_singleton.mpr ⟨t, rfl⟩

lemma sf_neg (f : ℤ → k) (hf : ShiftFinite k f) : ShiftFinite k (fun n => f (-n)) := by
  obtain ⟨W, hW, hfW, h⟩ := hf
  let R : (ℤ → k) →ₗ[k] (ℤ → k) :=
    { toFun := fun g n => g (-n)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨W.map R, inferInstance, ⟨f, hfW, rfl⟩, ?_⟩
  rintro g ⟨x, hx, rfl⟩ a
  refine ⟨fun n => x (n + -a), h x hx (-a), ?_⟩
  funext n
  show x (-n + -a) = x (-(n + a))
  rw [neg_add]

end Sol171573

open Sol171573 in
theorem OMA.solution : type_of% @OMA.S_mo_171573.main := by
  intro k _
  have iff : ∀ f, RepFun k f ↔ ShiftFinite k f :=
    fun f => ⟨shift_of_rep f, rep_of_shift f⟩
  refine ⟨iff, ?_, ?_, ?_⟩
  · let A : Subalgebra k (ℤ → k) :=
      { carrier := {f | ShiftFinite k f}
        mul_mem' := fun hf hg => sf_mul _ _ hf hg
        add_mem' := fun hf hg => sf_add _ _ hf hg
        algebraMap_mem' := fun c => sf_const c }
    exact ⟨A, fun f => (iff f).symm⟩
  · intro f hf
    exact (iff _).mpr (sf_neg f ((iff f).mp hf))
  · intro f hf
    obtain ⟨W, hW, hfW, h⟩ := (iff f).mp hf
    let B := Module.finBasis k W
    refine ⟨Module.finrank k W, fun i => (B i).1,
      fun i b => B.coord i (sh W h b ⟨f, hfW⟩), ?_, ?_⟩
    · intro i
      exact ⟨rep_of_shift _ ⟨W, hW, (B i).2, h⟩, key W h ⟨f, hfW⟩ (B.coord i)⟩
    · intro a b
      have e := B.sum_repr (sh W h b ⟨f, hfW⟩)
      have e' := congrArg (fun x : W => x.1 a) e
      simp only [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, SetLike.val_smul,
        Pi.smul_apply, smul_eq_mul] at e'
      change _ = f (a + b) at e'
      rw [← e']
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_comm]
      rfl
