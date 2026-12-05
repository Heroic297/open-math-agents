import OMAStatements.S_arxiv_2202_13259
import Mathlib

open scoped Matrix
open OMA.S_arxiv_2202_13259

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_13259.main := by
  intro V W _ _ _ _ _ _ k hV hW
  obtain ⟨U, hU1, hU2⟩ := hV
  obtain ⟨X, hX1, hX2⟩ := hW
  have hkey : ∀ (i j : Fin k),
      (Matrix.kronecker (U i) (X i))ᴴ * Matrix.kronecker (U j) (X j)
        = Matrix.kronecker ((U i)ᴴ * U j) ((X i)ᴴ * X j) := by
    intro i j
    first
      | simp only [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]
      | simp [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]
  have hk : ∀ (A : Matrix V V ℂ) (B : Matrix W W ℂ) (p q : V) (r s : W),
      Matrix.kronecker A B (p, r) (q, s) = A p q * B r s := by
    intro A B p q r s
    first
      | rfl
      | simp [Matrix.kronecker, Matrix.kroneckerMap_apply]
  have hU : ∀ i, (U i)ᴴ * U i = 1 := by
    intro i
    have h := hU1 i
    first
      | exact Matrix.mem_unitaryGroup_iff'.mp h
      | exact Matrix.mul_eq_one_comm.mp (Matrix.mem_unitaryGroup_iff.mp h)
      | simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using h
      | simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.mul_eq_one_comm] using h
  have hX : ∀ i, (X i)ᴴ * X i = 1 := by
    intro i
    have h := hX1 i
    first
      | exact Matrix.mem_unitaryGroup_iff'.mp h
      | exact Matrix.mul_eq_one_comm.mp (Matrix.mem_unitaryGroup_iff.mp h)
      | simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using h
      | simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.mul_eq_one_comm] using h
  have hK : ∀ i, (Matrix.kronecker (U i) (X i))ᴴ * Matrix.kronecker (U i) (X i) = 1 := by
    intro i
    rw [hkey i i, hU i, hX i]
    first
      | exact Matrix.one_kronecker_one
      | (ext ⟨a1, a2⟩ ⟨b1, b2⟩; simp [Matrix.kronecker, Matrix.one_apply])
  refine ⟨fun i => Matrix.kronecker (U i) (X i), ?_, ?_⟩
  · intro i
    show Matrix.kronecker (U i) (X i) ∈ Matrix.unitaryGroup (V × W) ℂ
    have hK' := hK i
    first
      | exact Matrix.mem_unitaryGroup_iff.mpr (Matrix.mul_eq_one_comm.mp hK')
      | exact Matrix.mem_unitaryGroup_iff'.mpr hK'
      | simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.mul_eq_one_comm] using hK'
  · intro i j hij x y
    obtain ⟨a1, a2⟩ := x
    obtain ⟨b1, b2⟩ := y
    have h1 := hU2 i j hij a1 b1
    have h2 := hX2 i j hij a2 b2
    show ‖((Matrix.kronecker (U i) (X i))ᴴ * Matrix.kronecker (U j) (X j)) (a1, a2) (b1, b2)‖
        = 1 / Real.sqrt (Fintype.card (V × W) : ℝ)
    rw [hkey i j, hk, norm_mul, h1, h2, Fintype.card_prod, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg (Fintype.card V))]
    all_goals first
      | rw [one_div_mul_one_div]
      | field_simp
      | ring

theorem OMA.disproof_unused_placeholder : True := trivial
