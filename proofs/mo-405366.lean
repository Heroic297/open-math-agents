import OMAStatements.S_mo_405366
import Mathlib

open OMA.S_mo_405366

namespace CE405366

def Good (m : Matrix (Fin 4) (Fin 4) ℚ) : Prop :=
  m 1 1 = m 0 0 ∧ m 3 3 = m 2 2 ∧ m 0 2 = 0 ∧ m 1 0 = 0 ∧ m 1 2 = 0 ∧ m 1 3 = 0 ∧
  m 2 0 = 0 ∧ m 2 1 = 0 ∧ m 3 0 = 0 ∧ m 3 1 = 0 ∧ m 3 2 = 0

def S : Subalgebra ℚ (Matrix (Fin 4) (Fin 4) ℚ) where
  carrier := {m | Good m}
  mul_mem' := by
    intro m n hm hn
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hm
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hn
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11,
        b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]
  one_mem' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.one_apply]
  add_mem' := by
    intro m n hm hn
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hm
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hn
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.add_apply, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11,
        b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]
  zero_mem' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  algebraMap_mem' := by
    intro r
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.algebraMap_matrix_apply]

abbrev A : Type := ↥S

lemma good (a : A) : Good a.1 := a.2

lemma mul00 (m n : A) : (m * n).1 0 0 = m.1 0 0 * n.1 0 0 := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := good n
  simp [Matrix.mul_apply, Fin.sum_univ_four, b4, b7, b9, (good m).2.2.1]

lemma mul22 (m n : A) : (m * n).1 2 2 = m.1 2 2 * n.1 2 2 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := good m
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := good n
  simp [Matrix.mul_apply, Fin.sum_univ_four, a7, a8, b11, b3]

lemma mul01 (m n : A) : (m * n).1 0 1 = m.1 0 0 * n.1 0 1 + m.1 0 1 * n.1 0 0 := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := good n
  simp [Matrix.mul_apply, Fin.sum_univ_four, b1, b8, b10, (good m).2.2.1]

lemma mul23 (m n : A) : (m * n).1 2 3 = m.1 2 2 * n.1 2 3 + m.1 2 3 * n.1 2 2 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := good m
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := good n
  simp [Matrix.mul_apply, Fin.sum_univ_four, a7, a8, b2, b6]

def φ1 : A →+* ℚ where
  toFun a := a.1 0 0
  map_one' := by simp
  map_mul' := mul00
  map_zero' := by simp
  map_add' := by intros; simp

def φ2 : A →+* ℚ where
  toFun a := a.1 2 2
  map_one' := by simp
  map_mul' := mul22
  map_zero' := by simp
  map_add' := by intros; simp

def ψ1 : A →+* TrivSqZeroExt ℚ ℚ where
  toFun a := TrivSqZeroExt.inl (a.1 0 0) + TrivSqZeroExt.inr (a.1 0 1)
  map_one' := by
    apply TrivSqZeroExt.ext <;> simp [Matrix.one_apply]
  map_mul' m n := by
    apply TrivSqZeroExt.ext
    · simpa using mul00 m n
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, zero_add, add_zero, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      rw [mul01]
  map_zero' := by
    apply TrivSqZeroExt.ext <;> simp
  map_add' m n := by
    apply TrivSqZeroExt.ext <;> simp

def ψ2 : A →+* TrivSqZeroExt ℚ ℚ where
  toFun a := TrivSqZeroExt.inl (a.1 2 2) + TrivSqZeroExt.inr (a.1 2 3)
  map_one' := by
    apply TrivSqZeroExt.ext <;> simp [Matrix.one_apply]
  map_mul' m n := by
    apply TrivSqZeroExt.ext
    · simpa using mul22 m n
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, zero_add, add_zero, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      rw [mul23]
  map_zero' := by
    apply TrivSqZeroExt.ext <;> simp
  map_add' m n := by
    apply TrivSqZeroExt.ext <;> simp

lemma phi_alg (φ : A →+* ℚ) (q : ℚ) : φ (algebraMap ℚ A q) = q := by
  have := RingHom.congr_fun (Subsingleton.elim (φ.comp (algebraMap ℚ A)) (RingHom.id ℚ)) q
  simpa using this

def V (_φ : A →+* ℚ) : Type := ℚ

instance (φ : A →+* ℚ) : AddCommGroup (V φ) := inferInstanceAs (AddCommGroup ℚ)
instance (φ : A →+* ℚ) : Module ℚ (V φ) := inferInstanceAs (Module ℚ ℚ)
instance (φ : A →+* ℚ) : Module.Finite ℚ (V φ) := inferInstanceAs (Module.Finite ℚ ℚ)
instance (φ : A →+* ℚ) : Module A (V φ) := (Module.compHom ℚ φ : Module A ℚ)
instance (φ : A →+* ℚ) : Nontrivial (V φ) := inferInstanceAs (Nontrivial ℚ)

instance (φ : A →+* ℚ) : IsScalarTower ℚ A (V φ) := by
  refine ⟨fun k a v => ?_⟩
  have h : φ (k • a) = k * φ a := by
    rw [Algebra.smul_def, map_mul, phi_alg]
  change φ (k • a) * (show ℚ from v) = k * (φ a * (show ℚ from v))
  rw [h, mul_assoc]

lemma indec (φ : A →+* ℚ) : IsIndecomposable A (V φ) := by
  refine ⟨inferInstance, fun P Q _ hinf => ?_⟩
  have key : ∀ R : Submodule A (V φ), R ≠ ⊥ → ∀ y : V φ, y ∈ R := by
    intro R hR y
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff R).1 hR
    have hx0' : (show ℚ from x) ≠ 0 := hx0
    have h : (algebraMap ℚ A ((show ℚ from y) / (show ℚ from x))) • x = y := by
      change φ (algebraMap ℚ A ((show ℚ from y) / (show ℚ from x))) * (show ℚ from x)
        = (show ℚ from y)
      rw [phi_alg]
      exact div_mul_cancel₀ _ hx0'
    rw [← h]
    exact R.smul_mem _ hx
  by_contra hc
  rw [not_or] at hc
  obtain ⟨z, hz⟩ := exists_ne (0 : V φ)
  have : z ∈ P ⊓ Q := ⟨key P hc.1 z, key Q hc.2 z⟩
  rw [hinf] at this
  exact hz ((Submodule.mem_bot A).1 this)

lemma selfext (φ : A →+* ℚ) (ψ : A →+* TrivSqZeroExt ℚ ℚ)
    (hf : ∀ a, (ψ a).fst = φ a) (t : A) (ht : φ t = 0) (ht' : (ψ t).snd = 1) :
    HasNonSplitExt A (V φ) (V φ) := by
  letI : Module A (TrivSqZeroExt ℚ ℚ) := Module.compHom (TrivSqZeroExt ℚ ℚ) ψ
  have hsm : ∀ (a : A) (e : TrivSqZeroExt ℚ ℚ), a • e = ψ a * e := fun _ _ => rfl
  have hinr : ∀ (a : A) (w : ℚ),
      (TrivSqZeroExt.inr (φ a * w) : TrivSqZeroExt ℚ ℚ) = ψ a * TrivSqZeroExt.inr w := by
    intro a w
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_inr, mul_zero]
    · rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.fst_inr, hf]
      simp
  let i : V φ →ₗ[A] TrivSqZeroExt ℚ ℚ :=
    { toFun := fun v => TrivSqZeroExt.inr (show ℚ from v)
      map_add' := fun x y => by
        apply TrivSqZeroExt.ext
        · change (0 : ℚ) = 0 + 0
          simp
        · rfl
      map_smul' := fun a v => hinr a v }
  let p : TrivSqZeroExt ℚ ℚ →ₗ[A] V φ :=
    { toFun := fun e => e.fst
      map_add' := fun x y => by
        change (x + y).fst = x.fst + y.fst
        simp
      map_smul' := fun a e => by
        change (ψ a * e).fst = φ a * e.fst
        rw [TrivSqZeroExt.fst_mul, hf] }
  refine ⟨TrivSqZeroExt ℚ ℚ, inferInstance, this, i, p, ?_, ?_, ?_, ?_⟩
  · intro x y h
    exact TrivSqZeroExt.inr_injective h
  · intro v
    exact ⟨TrivSqZeroExt.inl (show ℚ from v), rfl⟩
  · ext e
    constructor
    · rintro ⟨v, rfl⟩
      rw [LinearMap.mem_ker]
      rfl
    · intro he
      rw [LinearMap.mem_ker] at he
      have he' : e.fst = 0 := he
      refine ⟨e.snd, ?_⟩
      change TrivSqZeroExt.inr e.snd = e
      apply TrivSqZeroExt.ext
      · simp [he']
      · simp
  · rintro ⟨s, hs⟩
    let one : V φ := (1 : ℚ)
    have h1 : (s one).fst = 1 := LinearMap.congr_fun hs one
    have h0 : t • one = 0 := by
      change φ t * (1 : ℚ) = (0 : ℚ)
      rw [ht, zero_mul]
    have h2 : t • s one = 0 := by
      rw [← map_smul, h0, map_zero]
    rw [hsm] at h2
    have h3 := congrArg TrivSqZeroExt.snd h2
    rw [TrivSqZeroExt.snd_mul, hf, ht, h1, ht'] at h3
    simp at h3

def e1 : A := ⟨!![1,0,0,0; 0,1,0,0; 0,0,0,0; 0,0,0,0], by
  change Good _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp⟩

def α : A := ⟨!![0,1,0,0; 0,0,0,0; 0,0,0,0; 0,0,0,0], by
  change Good _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp⟩

def β : A := ⟨!![0,0,0,0; 0,0,0,0; 0,0,0,1; 0,0,0,0], by
  change Good _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp⟩

def γ : A := ⟨!![0,0,0,1; 0,0,0,0; 0,0,0,0; 0,0,0,0], by
  change Good _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp⟩

lemma key_mul (r : A) (hr : r.1 0 0 = 0) : e1 * (r * e1) = r * e1 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := good r
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e1, Matrix.mul_apply, Fin.sum_univ_four, hr, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10,
      a11]

lemma conn : IsConnectedAlgebra A := by
  refine ⟨⟨0, 1, fun h => ?_⟩, fun m hm hc => ?_⟩
  · have := congrArg φ1 h
    simp at this
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := good m
    have h00 : m.1 0 0 * m.1 0 0 = m.1 0 0 := by
      rw [← mul00, hm]
    have h01 : m.1 0 0 * m.1 0 1 + m.1 0 1 * m.1 0 0 = m.1 0 1 := by
      rw [← mul01, hm]
    have h23 : m.1 2 2 * m.1 2 3 + m.1 2 3 * m.1 2 2 = m.1 2 3 := by
      rw [← mul23, hm]
    have hg : m.1 0 0 = m.1 2 2 := by
      have := congrArg (fun x : A => x.1 0 3) (hc γ)
      simpa [γ, Matrix.mul_apply, Fin.sum_univ_four, a2] using this
    have h03 : m.1 0 0 * m.1 0 3 + m.1 0 3 * m.1 2 2 = m.1 0 3 := by
      have := congrArg (fun x : A => x.1 0 3) hm
      simpa [Matrix.mul_apply, Fin.sum_univ_four, a2, a3, a6] using this
    rw [← hg] at h23 h03
    have h0 : m.1 0 0 = 0 ∨ m.1 0 0 = 1 := by
      have : m.1 0 0 * (m.1 0 0 - 1) = 0 := by linear_combination h00
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.1 h)
    have hx : m.1 0 1 = 0 ∧ m.1 2 3 = 0 ∧ m.1 0 3 = 0 := by
      rcases h0 with h | h
      · rw [h] at h01 h23 h03
        refine ⟨?_, ?_, ?_⟩ <;> linarith
      · rw [h] at h01 h23 h03
        refine ⟨?_, ?_, ?_⟩ <;> linarith
    obtain ⟨x1, x2, x3⟩ := hx
    rcases h0 with h | h
    · left
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [← hg, h, x1, x2, x3, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]
    · right
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.one_apply, ← hg, h, x1, x2, x3, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]

lemma nosplit : ¬ HasNonSplitExt A (V φ1) (V φ2) := by
  rintro ⟨E, _, _, i, p, _, hp, hex, hns⟩
  apply hns
  let one : V φ1 := (1 : ℚ)
  obtain ⟨x, hx⟩ := hp one
  obtain ⟨y, hy⟩ : ∃ y : E, y = e1 • x := ⟨_, rfl⟩
  have hpy : p y = one := by
    rw [hy, map_smul, hx]
    change φ1 e1 * (1 : ℚ) = (1 : ℚ)
    have h : φ1 e1 = 1 := rfl
    rw [h, one_mul]
  have hr : ∀ r : A, φ1 r = 0 → r • y = 0 := by
    intro r hr
    have h1 : p ((r * e1) • x) = 0 := by
      rw [map_smul, hx]
      change φ1 (r * e1) * (1 : ℚ) = (0 : ℚ)
      rw [map_mul, hr, zero_mul, zero_mul]
    have h2 : (r * e1) • x ∈ LinearMap.range i := by
      rw [hex, LinearMap.mem_ker]
      exact h1
    obtain ⟨n, hn⟩ := h2
    have h3 : e1 • n = 0 := by
      change φ2 e1 * (show ℚ from n) = (0 : ℚ)
      have h : φ2 e1 = 0 := rfl
      rw [h, zero_mul]
    rw [hy, ← mul_smul, ← key_mul r hr, mul_smul, ← hn, ← map_smul, h3, map_zero]
  have hay : ∀ a : A, a • y = algebraMap ℚ A (φ1 a) • y := by
    intro a
    have := hr (a - algebraMap ℚ A (φ1 a)) (by rw [map_sub, phi_alg, sub_self])
    rwa [sub_smul, sub_eq_zero] at this
  have hlin : ∀ (a : A) (w : ℚ),
      algebraMap ℚ A (φ1 a * w) • y = a • (algebraMap ℚ A w • y) := by
    intro a w
    have e : a * algebraMap ℚ A w = algebraMap ℚ A w * a := (Algebra.commutes w a).symm
    rw [← mul_smul a, e, mul_smul, hay a, ← mul_smul, ← map_mul, mul_comm w]
  let s : V φ1 →ₗ[A] E :=
    { toFun := fun v => algebraMap ℚ A (show ℚ from v) • y
      map_add' := fun u v => by
        change algebraMap ℚ A ((show ℚ from u) + (show ℚ from v)) • y = _
        rw [map_add, add_smul]
      map_smul' := fun a v => hlin a v }
  refine ⟨s, ?_⟩
  apply LinearMap.ext
  intro v
  change p (algebraMap ℚ A (show ℚ from v) • y) = v
  rw [map_smul, hpy]
  change φ1 (algebraMap ℚ A (show ℚ from v)) * (1 : ℚ) = (show ℚ from v)
  rw [phi_alg, mul_one]

lemma fst1 (a : A) : (ψ1 a).fst = φ1 a := by
  change a.1 0 0 + 0 = a.1 0 0
  exact add_zero _

lemma fst2 (a : A) : (ψ2 a).fst = φ2 a := by
  change a.1 2 2 + 0 = a.1 2 2
  exact add_zero _

lemma phiα : φ1 α = 0 := rfl

lemma phiβ : φ2 β = 0 := rfl

lemma sndα : (ψ1 α).snd = 1 := by
  change (0 : ℚ) + 1 = 1
  exact zero_add _

lemma sndβ : (ψ2 β).snd = 1 := by
  change (0 : ℚ) + 1 = 1
  exact zero_add _

end CE405366

open CE405366 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405366.main) := by
  intro h
  have s1 : HasNonSplitExt A (V φ1) (V φ1) := selfext φ1 ψ1 fst1 α phiα sndα
  have s2 : HasNonSplitExt A (V φ2) (V φ2) := selfext φ2 ψ2 fst2 β phiβ sndβ
  exact nosplit (h ℚ A conn (V φ1) (V φ2) (indec φ1) (indec φ2) s1 s2)
