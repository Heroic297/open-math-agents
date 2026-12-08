import OMAStatements.S_arxiv_2610_37520
import Mathlib

open OMA.S_arxiv_2610_37520

lemma oma_Pi_neg (s : ℝ) (hs : 27 / 20 < s) :
    -8 * s ^ 6 + 24 * s ^ 5 - 24 * s ^ 4 + 17 * s ^ 3 - 11 * s ^ 2 - 6 * s - 2 < 0 := by
  have h1 : 0 ≤ s ^ 4 * (s - 3 / 2) ^ 2 := by positivity
  have h2 : -6 * s ^ 4 + 17 * s ^ 3 - 11 * s ^ 2 - 6 * s - 2 < 0 := by
    rcases le_or_gt s 2 with h | h
    · have h3 : 0 ≤ s ^ 2 * (s - 17 / 12) ^ 2 := by positivity
      have h4 : 0 ≤ (2 - s) * (s - 27 / 20) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith [h3, h4]
    · have h3 : 0 ≤ s ^ 2 * ((s - 1) * (6 * s - 11)) :=
        mul_nonneg (sq_nonneg s) (mul_nonneg (by linarith) (by linarith))
      nlinarith [h3]
  nlinarith [h1, h2]

lemma oma_p_pos (s : ℝ) (hs : 27 / 20 ≤ s) : 0 < s ^ 3 - s ^ 2 + 2 * s + 2 := by
  have h : 0 ≤ s ^ 2 * (s - 1) := mul_nonneg (sq_nonneg s) (by linarith)
  nlinarith [h]

lemma oma_hasDeriv (s : ℝ) (hs : 27 / 20 ≤ s) :
    HasDerivAt β
      (((6 * s ^ 2 - 8 * s + 2) * (s * (s ^ 3 - s ^ 2 + 2 * s + 2) ^ 2)
        - (2 * s ^ 3 - 4 * s ^ 2 + 2 * s + 1) *
          ((s ^ 3 - s ^ 2 + 2 * s + 2) ^ 2
            + s * (2 * (s ^ 3 - s ^ 2 + 2 * s + 2) * (3 * s ^ 2 - 2 * s + 2))))
        / (s * (s ^ 3 - s ^ 2 + 2 * s + 2) ^ 2) ^ 2) s := by
  have hp := oma_p_pos s hs
  have hs0 : 0 < s := by linarith
  have hb : HasDerivAt (fun x : ℝ => 2 * x ^ 3 - 4 * x ^ 2 + 2 * x + 1)
      (6 * s ^ 2 - 8 * s + 2) s := by
    have h := ((((hasDerivAt_pow 3 s).const_mul 2).sub
      ((hasDerivAt_pow 2 s).const_mul 4)).add ((hasDerivAt_id s).const_mul 2)).add_const 1
    refine h.congr_deriv ?_
    norm_num
    ring
  have hP : HasDerivAt (fun x : ℝ => x ^ 3 - x ^ 2 + 2 * x + 2)
      (3 * s ^ 2 - 2 * s + 2) s := by
    have h := (((hasDerivAt_pow 3 s).sub (hasDerivAt_pow 2 s)).add
      ((hasDerivAt_id s).const_mul 2)).add_const 2
    refine h.congr_deriv ?_
    norm_num
  have hd : HasDerivAt (fun x : ℝ => x * (x ^ 3 - x ^ 2 + 2 * x + 2) ^ 2)
      ((s ^ 3 - s ^ 2 + 2 * s + 2) ^ 2
        + s * (2 * (s ^ 3 - s ^ 2 + 2 * s + 2) * (3 * s ^ 2 - 2 * s + 2))) s := by
    have h := (hasDerivAt_id s).mul (hP.pow 2)
    refine h.congr_deriv ?_
    simp
  have hne : s * (s ^ 3 - s ^ 2 + 2 * s + 2) ^ 2 ≠ 0 :=
    ne_of_gt (mul_pos hs0 (pow_pos hp 2))
  exact hb.div hd hne

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_37520.main := by
  refine ⟨?_, ?_, ?_⟩
  · apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · intro x hx
      exact (oma_hasDeriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : 27 / 20 < x := hx
      rw [(oma_hasDeriv x hx'.le).deriv]
      have hp := oma_p_pos x hx'.le
      have hx0 : 0 < x := by linarith
      apply div_neg_of_neg_of_pos
      · have h := mul_neg_of_pos_of_neg hp (oma_Pi_neg x hx')
        refine lt_of_eq_of_lt ?_ h
        ring
      · exact pow_pos (mul_pos hx0 (pow_pos hp 2)) 2
  · unfold β
    norm_num
  · norm_num
