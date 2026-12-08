import OMAStatements.S_mo_360355
import Mathlib

open OMA.S_mo_360355 Set

lemma cov_of_subsingleton {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [Subsingleton A] [Subsingleton B] (f : A → B) : IsCoveringMap f := by
  intro y
  refine ⟨inferInstance, Set.univ, trivial, isOpen_univ, isOpen_univ, ?_⟩
  let H : (↥(f ⁻¹' Set.univ)) ≃ₜ (↥(Set.univ : Set B)) × (↥(f ⁻¹' {y})) :=
    { toFun := fun z => (⟨f z.1, trivial⟩, ⟨z.1, Subsingleton.elim (f z.1) y⟩)
      invFun := fun w => ⟨w.2.1, trivial⟩
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  exact ⟨H, fun _ => rfl⟩

lemma sq_ne_zero_vec (v : Coordinates 1) (hv : v ≠ 0) : (fun i => v i ^ 2) ≠ 0 := by
  intro h
  apply hv
  funext i
  have hi : v i ^ 2 = 0 := congrFun h i
  exact (pow_eq_zero_iff two_ne_zero).mp hi

noncomputable def sqMap (p : ProjectiveSpace 1) : ProjectiveSpace 1 :=
  Projectivization.mk ℂ (fun i => p.rep i ^ 2) (sq_ne_zero_vec p.rep p.rep_nonzero)

lemma sqMap_mk (v : Coordinates 1) (hv : v ≠ 0) :
    sqMap (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (fun i => v i ^ 2) (sq_ne_zero_vec v hv) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  unfold sqMap
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨(a : ℂ) ^ 2, ?_⟩
  funext i
  rw [← ha]
  simp [Units.smul_def, mul_pow]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360355.main) := by
  intro h
  let e : Coordinates 1 := ![1, 0]
  have he : e ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [e] at this
  let p : ProjectiveSpace 1 := Projectivization.mk ℂ e he
  have hfp : sqMap p = p := by
    show sqMap (Projectivization.mk ℂ e he) = Projectivization.mk ℂ e he
    rw [sqMap_mk, Projectivization.mk_eq_mk_iff']
    refine ⟨1, ?_⟩
    funext i
    fin_cases i <;> simp [e]
  have hf : IsEndomorphismOfDegree sqMap 2 := by
    refine ⟨fun i => MvPolynomial.X i ^ 2, ?_, ?_⟩
    · intro i
      exact (MvPolynomial.isHomogeneous_X ℂ i).pow 2
    · intro v hv
      have heq : (fun i => MvPolynomial.eval v ((MvPolynomial.X i : CoordinatePolynomial 1) ^ 2))
          = (fun i => v i ^ 2) := by
        funext i
        simp
      have hw : (fun i => MvPolynomial.eval v ((MvPolynomial.X i : CoordinatePolynomial 1) ^ 2))
          ≠ 0 := by
        rw [heq]
        exact sq_ne_zero_vec v hv
      refine ⟨hw, ?_⟩
      rw [sqMap_mk v hv, Projectivization.mk_eq_mk_iff']
      refine ⟨1, ?_⟩
      rw [one_smul, heq]
  have halg : IsProjectiveAlgebraic ({p} : Set (ProjectiveSpace 1)) := by
    refine ⟨{MvPolynomial.X 1}, ?_, ?_⟩
    · intro q hq
      rw [mem_singleton_iff] at hq
      subst hq
      exact ⟨1, MvPolynomial.isHomogeneous_X ℂ _⟩
    · intro v hv
      simp only [mem_singleton_iff, forall_eq, MvPolynomial.eval_X]
      show Projectivization.mk ℂ v hv = Projectivization.mk ℂ e he ↔ v 1 = 0
      rw [Projectivization.mk_eq_mk_iff']
      constructor
      · rintro ⟨a, ha⟩
        rw [← ha]
        simp [e]
      · intro h1
        refine ⟨v 0, ?_⟩
        funext i
        fin_cases i
        · simp [e]
        · simp [e, h1]
  have hX : IsIrreducibleAlgebraic ({p} : Set (ProjectiveSpace 1)) := by
    refine ⟨halg, singleton_nonempty p, ?_⟩
    intro A B _ _ hAB
    rcases hAB (mem_singleton p) with hA | hB
    · exact Or.inl (singleton_subset_iff.mpr hA)
    · exact Or.inr (singleton_subset_iff.mpr hB)
  have hinv : sqMap '' ({p} : Set (ProjectiveSpace 1)) = {p} := by
    rw [image_singleton, hfp]
  have hempty : IsProjectiveAlgebraic (∅ : Set (ProjectiveSpace 1)) := by
    refine ⟨{1}, ?_, ?_⟩
    · intro q hq
      rw [mem_singleton_iff] at hq
      subst hq
      exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
    · intro v hv
      simp
  haveI : Subsingleton ({p} : Set (ProjectiveSpace 1)) :=
    Set.subsingleton_singleton.coe_sort
  have hleast : IsLeast
      (CoveringDeletions
        (fun x : ({p} : Set (ProjectiveSpace 1)) =>
          (⟨sqMap x, by simpa only [hinv] using mem_image_of_mem sqMap x.property⟩ :
            ({p} : Set (ProjectiveSpace 1))))) ∅ := by
    refine ⟨⟨empty_subset _, hempty, ?_⟩, fun W _ => empty_subset W⟩
    exact cov_of_subsingleton _
  have key := @h 1 2 le_rfl le_rfl sqMap hf {p} hX hinv ∅ hleast
  have h1 : algebraicDimension (∅ : Set (ProjectiveSpace 1)) = ⊥ := by
    unfold algebraicDimension
    haveI : IsEmpty {Y : Set (ProjectiveSpace 1) // Y ⊆ ∅ ∧ IsIrreducibleAlgebraic Y} := by
      refine ⟨fun Y => ?_⟩
      obtain ⟨y, hy⟩ := Y.2.2.2.1
      exact Y.2.1 hy
    exact Order.krullDim_eq_bot
  have h2 : (0 : WithBot ℕ∞) ≤ algebraicDimension ({p} : Set (ProjectiveSpace 1)) := by
    unfold algebraicDimension
    haveI : Nonempty {Y : Set (ProjectiveSpace 1) // Y ⊆ {p} ∧ IsIrreducibleAlgebraic Y} :=
      ⟨⟨{p}, Subset.rfl, hX⟩⟩
    exact Order.krullDim_nonneg
  rw [h1, WithBot.bot_add] at key
  rw [← key] at h2
  simp at h2
