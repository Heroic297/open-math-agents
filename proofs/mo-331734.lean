import OMAStatements.S_mo_331734
import Mathlib

open PowerSeries

lemma coeff_inv_X_add_C_pow {k : Type*} [Field k] (a : k) (ha : a ≠ 0) (d m : ℕ) :
    coeff m (((X + C a) ^ (d+1))⁻¹ : PowerSeries k)
      = a⁻¹ ^ (d+1) * ((-a⁻¹) ^ m * (Nat.choose (d+m) d : k)) := by
  have h := congrArg (rescale (-a⁻¹))
    (PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one (S := k) d)
  rw [map_mul, map_pow, map_sub, map_one, rescale_X] at h
  have h1 : (X + C a : PowerSeries k) = C a * (1 - C (-a⁻¹) * X) := by
    have hc : (C a : PowerSeries k) * C a⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ ha, map_one]
    rw [map_neg]
    linear_combination (-(X : PowerSeries k)) * hc
  have h2 : (C (a⁻¹ ^ (d+1)) : PowerSeries k) * C a ^ (d+1) = 1 := by
    rw [← map_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ ha, one_pow, map_one]
  have h3 : (((X + C a) ^ (d+1))⁻¹ : PowerSeries k)
      = C (a⁻¹ ^ (d+1)) * rescale (-a⁻¹) (mk fun n => (Nat.choose (d+n) d : k)) := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one]
    · rw [h1, mul_pow]
      calc _ = (C (a⁻¹ ^ (d+1)) * C a ^ (d+1)) *
            (rescale (-a⁻¹) (mk fun n => (Nat.choose (d+n) d : k))
              * (1 - C (-a⁻¹) * X) ^ (d+1)) := by ring
        _ = 1 := by rw [h2, h, one_mul]
    · simp [ha]
  rw [h3, coeff_C_mul, coeff_rescale, coeff_mk]

lemma choose_cast_zero_iff {k : Type*} [Field k] (p : ℕ) (hp : p.Prime) [CharP k p]
    (N r : ℕ) (h : r ≤ N) (h1 : r < p) (h2 : N - r < p) :
    (Nat.choose N r : k) = 0 ↔ p ≤ N := by
  rw [CharP.cast_eq_zero_iff k p]
  have hf := Nat.choose_mul_factorial_mul_factorial h
  constructor
  · intro hd
    rw [← hp.dvd_factorial, ← hf]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  · intro hN
    have hd : p ∣ Nat.choose N r * r.factorial * (N - r).factorial := by
      rw [hf, hp.dvd_factorial]; exact hN
    rcases (hp.dvd_mul).1 hd with h3 | h3
    · rcases (hp.dvd_mul).1 h3 with h4 | h4
      · exact h4
      · rw [hp.dvd_factorial] at h4; omega
    · rw [hp.dvd_factorial] at h3; omega

lemma two_res {k : Type*} [Field k] (p : ℕ) (hp : p.Prime) [CharP k p]
    (a : k) (ha : a ≠ 0) (d m : ℕ) (hd : d < p) (hm : m < p) :
    coeff m (((X + C a) ^ (d+1))⁻¹ : PowerSeries k) = 0 ↔ p ≤ d + m := by
  rw [coeff_inv_X_add_C_pow a ha d m]
  have u : a⁻¹ ≠ 0 := _root_.inv_ne_zero ha
  have v : a⁻¹ ^ (d+1) ≠ 0 := pow_ne_zero _ u
  have w : (-a⁻¹) ^ m ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 u)
  rw [mul_eq_zero, mul_eq_zero, or_iff_right v, or_iff_right w]
  exact choose_cast_zero_iff p hp (d+m) d (by omega) hd (by omega)

lemma three_res {k : Type*} [Field k] (a b c : k) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : coeff 1 (((X + C a) ^ 2)⁻¹ * (((X + C b) ^ 2)⁻¹ * ((X + C c) ^ 4)⁻¹) : PowerSeries k) = 0) :
    2 * a⁻¹ + 2 * b⁻¹ + 4 * c⁻¹ = 0 := by
  have A := coeff_inv_X_add_C_pow a ha 1
  have B := coeff_inv_X_add_C_pow b hb 1
  have D := coeff_inv_X_add_C_pow c hc 3
  simp only [show (1:ℕ)+1 = 2 from rfl, show (3:ℕ)+1 = 4 from rfl] at A B D
  have c1 : Nat.choose 2 1 = 2 := by decide
  have c2 : Nat.choose 4 3 = 4 := by decide
  have c3 : Nat.choose 1 1 = 1 := by decide
  have c4 : Nat.choose 3 3 = 1 := by decide
  have key : coeff 1 (((X + C a) ^ 2)⁻¹ * (((X + C b) ^ 2)⁻¹ * ((X + C c) ^ 4)⁻¹) : PowerSeries k)
      = -(a⁻¹ ^ 2 * b⁻¹ ^ 2 * c⁻¹ ^ 4) * (2 * a⁻¹ + 2 * b⁻¹ + 4 * c⁻¹) := by
    rw [coeff_one_mul, coeff_one_mul, map_mul]
    simp only [← coeff_zero_eq_constantCoeff_apply]
    rw [A 0, A 1, B 0, B 1, D 0, D 1]
    simp only [Nat.add_zero, show (1:ℕ)+1 = 2 from rfl, show (3:ℕ)+1 = 4 from rfl, c1, c2, c3, c4,
      Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one]
    ring
  rw [key] at h
  rcases mul_eq_zero.1 h with h' | h'
  · exfalso
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (_root_.inv_ne_zero ha))
      (pow_ne_zero _ (_root_.inv_ne_zero hb))) (pow_ne_zero _ (_root_.inv_ne_zero hc))) h'
  · exact h'

open OMA.S_mo_331734 in
theorem OMA.solution : type_of% @OMA.S_mo_331734.main := by
  intro p hp k _ _ _
  constructor
  · intro e he
    obtain ⟨d0, h0⟩ : ∃ d, e 0 = d + 1 := ⟨e 0 - 1, by have := (he 0).1; omega⟩
    obtain ⟨d1, h1⟩ : ∃ d, e 1 = d + 1 := ⟨e 1 - 1, by have := (he 1).1; omega⟩
    have b0 := he 0
    have b1 := he 1
    have hd0 : d0 < p := by omega
    have hd1 : d1 < p := by omega
    have key : ∀ P : Fin 2 → k, Function.Injective P →
        ((res e P 0 = 0 ↔ p ≤ d1 + d0) ∧ (res e P 1 = 0 ↔ p ≤ d0 + d1)) := by
      intro P hP
      have n01 : P 0 - P 1 ≠ 0 := sub_ne_zero.2 (fun h => absurd (hP h) (by decide))
      have n10 : P 1 - P 0 ≠ 0 := sub_ne_zero.2 (fun h => absurd (hP h) (by decide))
      have s0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      have s1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      constructor
      · unfold res
        rw [s0, Finset.prod_singleton, h0, h1, Nat.add_sub_cancel]
        exact two_res p hp _ n01 d1 d0 hd1 hd0
      · unfold res
        rw [s1, Finset.prod_singleton, h0, h1, Nat.add_sub_cancel]
        exact two_res p hp _ n10 d0 d1 hd0 hd1
    constructor
    · rintro ⟨P, hP, hr⟩
      have := (key P hP).1.1 (hr 0)
      omega
    · intro h
      have hinj : Function.Injective (![0, 1] : Fin 2 → k) := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
      refine ⟨![0, 1], hinj, ?_⟩
      intro j
      fin_cases j
      · exact (key _ hinj).1.2 (by omega)
      · exact (key _ hinj).2.2 (by omega)
  · intro hp5
    subst hp5
    refine ⟨by omega, ?_⟩
    rintro ⟨P, hP, hr⟩
    have h5 : (5 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 5
    have ne : ∀ i j : Fin 4, i ≠ j → P i - P j ≠ 0 := fun i j hij =>
      sub_ne_zero.2 (fun h => hij (hP h))
    have s0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
    have s1 : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
    have s2 : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
    have e0 : (![2, 2, 2, 4] : Fin 4 → ℕ) 0 = 2 := rfl
    have e1 : (![2, 2, 2, 4] : Fin 4 → ℕ) 1 = 2 := rfl
    have e2 : (![2, 2, 2, 4] : Fin 4 → ℕ) 2 = 2 := rfl
    have e3 : (![2, 2, 2, 4] : Fin 4 → ℕ) 3 = 4 := rfl
    have r0 := hr 0
    have r1 := hr 1
    have r2 := hr 2
    unfold res at r0 r1 r2
    rw [s0, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton, e0, e1, e2, e3] at r0
    rw [s1, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton, e0, e1, e2, e3] at r1
    rw [s2, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton, e0, e1, e2, e3] at r2
    have q0 := three_res _ _ _ (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 0 3 (by decide)) r0
    have q1 := three_res _ _ _ (ne 1 0 (by decide)) (ne 1 2 (by decide)) (ne 1 3 (by decide)) r1
    have q2 := three_res _ _ _ (ne 2 0 (by decide)) (ne 2 1 (by decide)) (ne 2 3 (by decide)) r2
    obtain ⟨x, hx⟩ : ∃ x, x = P 0 - P 3 := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = P 1 - P 3 := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z, z = P 2 - P 3 := ⟨_, rfl⟩
    have x0 : x ≠ 0 := by rw [hx]; exact ne 0 3 (by decide)
    have y0 : y ≠ 0 := by rw [hy]; exact ne 1 3 (by decide)
    have z0 : z ≠ 0 := by rw [hz]; exact ne 2 3 (by decide)
    have xy : x - y ≠ 0 := by
      have : x - y = P 0 - P 1 := by rw [hx, hy]; ring
      rw [this]; exact ne 0 1 (by decide)
    have xz : x - z ≠ 0 := by
      have : x - z = P 0 - P 2 := by rw [hx, hz]; ring
      rw [this]; exact ne 0 2 (by decide)
    have d01 : P 0 - P 1 = x - y := by rw [hx, hy]; ring
    have d02 : P 0 - P 2 = x - z := by rw [hx, hz]; ring
    have d12 : P 1 - P 2 = y - z := by rw [hy, hz]; ring
    have d10 : P 1 - P 0 = -(x - y) := by rw [hx, hy]; ring
    have d20 : P 2 - P 0 = -(x - z) := by rw [hx, hz]; ring
    have d21 : P 2 - P 1 = -(y - z) := by rw [hy, hz]; ring
    rw [d01, d02, ← hx] at q0
    rw [d10, d12, ← hy, inv_neg] at q1
    rw [d20, d21, ← hz, inv_neg, inv_neg] at q2
    have h4 : (4 : k) ≠ 0 := by
      intro h
      exact one_ne_zero (α := k) (by linear_combination h5 - h)
    have hs : x⁻¹ + y⁻¹ + z⁻¹ = 0 := by
      have : (4 : k) * (x⁻¹ + y⁻¹ + z⁻¹) = 0 := by linear_combination q0 + q1 + q2
      exact (mul_eq_zero.1 this).resolve_left h4
    have cx : x * x⁻¹ = 1 := mul_inv_cancel₀ x0
    have cy : y * y⁻¹ = 1 := mul_inv_cancel₀ y0
    have cz : z * z⁻¹ = 1 := mul_inv_cancel₀ z0
    have cxy : (x - y) * (x - y)⁻¹ = 1 := mul_inv_cancel₀ xy
    have cxz : (x - z) * (x - z)⁻¹ = 1 := mul_inv_cancel₀ xz
    have hS : x * y + x * z + y * z = 0 := by
      linear_combination (x * y * z) * hs - y * z * cx - x * z * cy - x * y * cz
    have hQ : 2 * x * (x - z) + 2 * x * (x - y) + 4 * (x - y) * (x - z) = 0 := by
      linear_combination (x * (x - y) * (x - z)) * q0 - 2 * x * (x - z) * cxy
        - 2 * x * (x - y) * cxz - 4 * (x - y) * (x - z) * cx
    have h8 : 8 * x ^ 2 = 0 := by
      linear_combination hQ + 6 * hS + (-2 * y * z) * h5
    have hx2 : x ^ 2 = 0 := by
      linear_combination 2 * h8 - 3 * x ^ 2 * h5
    exact pow_ne_zero 2 x0 hx2
