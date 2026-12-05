import OMAStatements.S_mo_158546
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_158546.main := by
  intro Γ Q A B _ _ _ _ _ _ _ _ _ _ q hq a b ha ι hi fixed equiv V I hI
  have hsurj : Function.Surjective q := hq.surjective
  have one_b : ∀ d : Q → B, OMA.S_mo_158546.IsCocycle b d → d 1 = 1 := by
    intro d hd
    have h := hd.2 1 1
    rw [mul_one, map_one, MulAut.one_apply] at h
    exact left_eq_mul.mp h
  have ker1 : ∀ d : Q → B, OMA.S_mo_158546.IsCocycle b d → ∀ n ∈ q.ker, ι (d (q n)) = 1 := by
    intro d hd n hn
    rw [MonoidHom.mem_ker] at hn
    rw [hn, one_b d hd, map_one]
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hι : Continuous ι := continuous_of_discreteTopology
      exact hι.comp (hd.1.comp hq.continuous)
    · intro x y
      show ι (d (q (x * y))) = ι (d (q x)) * a x (ι (d (q y)))
      rw [map_mul q, hd.2, map_mul ι, equiv]
    · intro v
      refine ⟨1, fun n hn => ?_⟩
      show ι (d (q n)) = 1 * (a n 1)⁻¹
      rw [ker1 d hd n (hI v hn), map_one, inv_one, mul_one]
  · intro d e hd he
    constructor
    · rintro ⟨t, ht⟩
      have htfix : ∀ n ∈ q.ker, a n t = t := by
        intro n hn
        have h := ht n
        rw [ker1 d hd n hn, ker1 e he n hn, mul_one] at h
        exact (inv_mul_eq_one.mp h.symm).symm
      obtain ⟨u, hu⟩ := (fixed t).mpr htfix
      refine ⟨u, fun y => ?_⟩
      obtain ⟨x, rfl⟩ := hsurj y
      apply hi
      rw [map_mul, map_mul, map_inv, ← equiv, hu]
      exact ht x
    · rintro ⟨u, hu⟩
      refine ⟨ι u, fun x => ?_⟩
      rw [hu (q x), map_mul, map_mul, map_inv, ← equiv]
  · intro c hc
    constructor
    · rintro ⟨d, hd, t, ht⟩
      refine ⟨t, fun n hn => ?_⟩
      have h := ht n
      rw [ker1 d hd n hn] at h
      have h2 : t⁻¹ * c n * a n t = 1 := h.symm
      have h3 : t⁻¹ * c n = (a n t)⁻¹ := eq_inv_of_mul_eq_one_left h2
      rw [← h3, mul_inv_cancel_left]
    · rintro ⟨t, ht⟩
      obtain ⟨c', hc'⟩ : ∃ c' : Γ → A, ∀ x, c' x = t⁻¹ * c x * a x t :=
        ⟨_, fun _ => rfl⟩
      have coc : ∀ x y, c' (x * y) = c' x * a x (c' y) := by
        intro x y
        have hat : a (x * y) t = a x (a y t) := by
          rw [map_mul, MulAut.mul_apply]
        rw [hc', hc', hc', hc.2, hat, map_mul (a x), map_mul (a x), map_inv (a x)]
        simp [mul_assoc]
      have triv : ∀ n ∈ q.ker, c' n = 1 := by
        intro n hn
        rw [hc', ht n hn]
        simp [mul_assoc]
      have right : ∀ x, ∀ n ∈ q.ker, c' (x * n) = c' x := by
        intro x n hn
        rw [coc, triv n hn, map_one, mul_one]
      have inv : ∀ x, ∀ n ∈ q.ker, a n (c' x) = c' x := by
        intro x n hn
        have h1 : c' (n * x) = a n (c' x) := by
          rw [coc, triv n hn, one_mul]
        have hm : x⁻¹ * n * x ∈ q.ker := by
          rw [MonoidHom.mem_ker] at hn ⊢
          simp [hn]
        have h2 : n * x = x * (x⁻¹ * n * x) := by
          simp [mul_assoc]
        rw [← h1, h2, right x _ hm]
      have ex : ∀ x, ∃ u : B, ι u = c' x := fun x => (fixed _).mpr (inv x)
      have exQ : ∀ y : Q, ∃ u : B, ∀ x, q x = y → ι u = c' x := by
        intro y
        obtain ⟨x0, hx0⟩ := hsurj y
        obtain ⟨u, hu⟩ := ex x0
        refine ⟨u, fun x hx => ?_⟩
        have hm : x0⁻¹ * x ∈ q.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hx0, hx, inv_mul_cancel]
        have := right x0 _ hm
        rw [mul_inv_cancel_left] at this
        rw [hu, this]
      choose d hd using exQ
      have hdq : ∀ x, ι (d (q x)) = c' x := fun x => hd (q x) x rfl
      have cont' : Continuous c' := by
        have : c' = fun x => t⁻¹ * c x * a x t := funext hc'
        rw [this]
        exact (continuous_const.mul hc.1).mul (ha t)
      have contd : Continuous d := by
        rw [hq.continuous_iff]
        rw [continuous_discrete_rng]
        intro u
        have : (d ∘ q) ⁻¹' {u} = c' ⁻¹' {ι u} := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply]
          rw [← hdq x]
          exact hi.eq_iff.symm
        rw [this]
        exact (isOpen_discrete _).preimage cont'
      refine ⟨d, ⟨contd, ?_⟩, t, fun x => ?_⟩
      · intro y z
        obtain ⟨x, rfl⟩ := hsurj y
        obtain ⟨w, rfl⟩ := hsurj z
        apply hi
        rw [← map_mul q, map_mul ι, ← equiv, hdq, hdq, hdq, coc]
      · rw [hdq, hc']
