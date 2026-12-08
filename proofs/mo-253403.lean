import OMAStatements.S_mo_253403
import Mathlib

theorem oma_key (U : Type) [Field U] [IsAlgClosed U] [CharZero U]
    (p : ℕ) (hp : p.Prime) (σ : U →+* U) (h1 : σ ^ p = 1) (hne : σ ≠ 1)
    (hi : p = 2 → ∀ i : U, i ^ 2 = -1 → σ i = i) : False := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hp1 : 1 < p := hp.one_lt
  have happ : ∀ (k : ℕ) (u : U), (σ ^ (k + 1)) u = σ ((σ ^ k) u) := by
    intro k u
    rw [pow_succ']
    rfl
  have h0 : ∀ u : U, (σ ^ 0) u = u := by
    intro u
    rw [pow_zero]
    rfl
  have hP : ∀ u : U, (σ ^ p) u = u := by
    intro u
    rw [h1]
    rfl
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot U p
  have hζp : ζ ^ p = 1 := hζ.pow_eq_one
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp.ne_zero
  have hσζ : σ ζ = ζ := by
    have h2 : (σ ζ) ^ p = 1 := by rw [← map_pow, hζp, map_one]
    obtain ⟨a, ha, hae⟩ := hζ.eq_pow_of_pow_eq_one h2
    have hit : ∀ k, (σ ^ k) ζ = ζ ^ (a ^ k) := by
      intro k
      induction k with
      | zero => rw [h0, pow_zero, pow_one]
      | succ k ih =>
        rw [happ, ih, map_pow, ← hae, ← pow_mul, ← pow_succ']
    have h3 : ζ ^ (a ^ p % p) = ζ ^ 1 := by
      have e : ζ ^ (a ^ p % p) = ζ ^ (a ^ p) := by
        conv_rhs => rw [← Nat.mod_add_div (a ^ p) p]
        rw [pow_add, pow_mul, hζp, one_pow, mul_one]
      rw [e, ← hit, hP, pow_one]
    have h4 : a ^ p % p = 1 := hζ.pow_inj (Nat.mod_lt _ hp.pos) hp1 h3
    have h5 : ((a ^ p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [← ZMod.natCast_mod (a ^ p) p, h4]
    rw [Nat.cast_pow, ZMod.pow_card] at h5
    have h7 := congrArg ZMod.val h5
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hp1] at h7
    rw [← hae, h7, pow_one]
  obtain ⟨w, hw⟩ : ∃ w : U, w = ζ ^ (p - 1) := ⟨_, rfl⟩
  have hζw : ζ * w = 1 := by
    rw [hw, ← pow_succ', Nat.sub_add_cancel hp.one_le, hζp]
  have hwp : w ^ p = 1 := by
    rw [hw, ← pow_mul, mul_comm, pow_mul, hζp, one_pow]
  have hσw : σ w = w := by rw [hw, map_pow, hσζ]
  have hord : orderOf σ = p := orderOf_eq_prime h1 hne
  have hex : ∃ y : U, ∑ k ∈ Finset.range p, w ^ k * (σ ^ k) y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective
        (fun k : Fin p => ((σ ^ (k : ℕ) : U →+* U) : U →* U)) := by
      intro a b hab
      have hab' : σ ^ (a : ℕ) = σ ^ (b : ℕ) := by
        apply RingHom.ext
        intro u
        exact DFunLike.congr_fun hab u
      apply Fin.ext
      exact pow_injOn_Iio_orderOf (x := σ)
        (by rw [Set.mem_Iio, hord]; exact a.isLt)
        (by rw [Set.mem_Iio, hord]; exact b.isLt) hab'
    have hli := (linearIndependent_monoidHom U U).comp _ hinj
    rw [Fintype.linearIndependent_iff] at hli
    have := hli (fun k : Fin p => w ^ (k : ℕ)) (by
      funext y
      rw [Finset.sum_apply, Pi.zero_apply]
      rw [← hcon y, ← Fin.sum_univ_eq_sum_range (fun k => w ^ k * (σ ^ k) y) p]
      rfl) ⟨0, hp.pos⟩
    simp at this
  obtain ⟨y, hy⟩ := hex
  obtain ⟨x, hx⟩ : ∃ x : U, x = ∑ k ∈ Finset.range p, w ^ k * (σ ^ k) y := ⟨_, rfl⟩
  have hx0 : x ≠ 0 := by rw [hx]; exact hy
  have hσx : σ x = ζ * x := by
    have hshift : ∑ k ∈ Finset.range p, w ^ (k + 1) * (σ ^ (k + 1)) y = x := by
      have A := Finset.sum_range_succ' (fun k => w ^ k * (σ ^ k) y) p
      have B := Finset.sum_range_succ (fun k => w ^ k * (σ ^ k) y) p
      rw [A] at B
      rw [hwp, hP, pow_zero, h0] at B
      rw [hx]
      exact add_right_cancel B
    conv_rhs => rw [← hshift]
    rw [hx, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, map_pow, hσw, ← happ, pow_succ' w k]
    linear_combination (-(w ^ k * (σ ^ (k + 1)) y)) * hζw
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq x hp.pos
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hb
    exact hx0 hb.symm
  obtain ⟨η, hη⟩ : ∃ η : U, η = σ b / b := ⟨_, rfl⟩
  have hσb : σ b = η * b := by rw [hη, div_mul_cancel₀ _ hb0]
  have hηp : η ^ p = ζ := by
    rw [hη, div_pow, ← map_pow, hb, hσx, mul_div_cancel_right₀ _ hx0]
  have hη0 : η ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hηp
    exact hζ0 hηp.symm
  have h6 : (σ η / η) ^ p = 1 := by
    rw [div_pow, ← map_pow, hηp, hσζ, div_self hζ0]
  obtain ⟨j, _, hj⟩ := hζ.eq_pow_of_pow_eq_one h6
  have hση : σ η = ζ ^ j * η := by rw [hj, div_mul_cancel₀ _ hη0]
  have hσc : σ (ζ ^ j) = ζ ^ j := by rw [map_pow, hσζ]
  have hit : ∀ k, (σ ^ k) b = (ζ ^ j) ^ (∑ m ∈ Finset.range k, m) * η ^ k * b := by
    intro k
    induction k with
    | zero =>
      rw [h0, Finset.sum_range_zero, pow_zero, pow_zero, one_mul, one_mul]
    | succ k ih =>
      have e1 : σ ((ζ ^ j) ^ (∑ m ∈ Finset.range k, m))
          = (ζ ^ j) ^ (∑ m ∈ Finset.range k, m) := by
        rw [map_pow σ (ζ ^ j), hσc]
      have e2 : σ (η ^ k) = (ζ ^ j) ^ k * η ^ k := by
        rw [map_pow σ η, hση, mul_pow]
      rw [happ, ih, map_mul, map_mul, e1, e2, hσb, Finset.sum_range_succ,
        pow_add (ζ ^ j), pow_succ η k]
      ring
  have hfin := hit p
  rw [hP, hηp] at hfin
  have hS : (ζ ^ j) ^ (∑ m ∈ Finset.range p, m) = 1 := by
    rcases hp.eq_two_or_odd' with h2 | hodd
    · have hζ2 : ζ = -1 := by
        have hz : IsPrimitiveRoot ζ 2 := h2 ▸ hζ
        exact hz.eq_neg_one_of_two_right
      have hη2 : η ^ 2 = -1 := by
        rw [← hζ2, ← hηp]
        exact congrArg (fun n => η ^ n) h2.symm
      have hfix := hi h2 η hη2
      rw [hση] at hfix
      have hc : ζ ^ j = 1 := mul_right_cancel₀ hη0 (by rw [hfix, one_mul])
      rw [hc, one_pow]
    · have hmul := Finset.sum_range_id_mul_two p
      have hdvd : p ∣ (∑ m ∈ Finset.range p, m) * 2 := by
        rw [hmul]
        exact dvd_mul_right _ _
      have hdvd' : p ∣ ∑ m ∈ Finset.range p, m := by
        rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
        · exact h
        · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
          rw [this] at hodd
          exact absurd hodd (by decide)
      obtain ⟨t, ht⟩ := hdvd'
      have hcp : (ζ ^ j) ^ p = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hζp, one_pow]
      rw [ht, pow_mul, hcp, one_pow]
  rw [hS, one_mul] at hfin
  have : ζ = 1 := mul_right_cancel₀ hb0 (by rw [one_mul]; exact hfin.symm)
  exact hζ.ne_one hp1 this

theorem OMA.solution : type_of% @OMA.S_mo_253403.main := by
  intro U _ _ _ G _ _ _ _
  let f : G →* (U →+* U) :=
    { toFun := fun g => MulSemiringAction.toRingHom G U g
      map_one' := by
        apply RingHom.ext
        intro u
        show (1 : G) • u = u
        rw [one_smul]
      map_mul' := by
        intro a b
        apply RingHom.ext
        intro u
        show (a * b) • u = a • (b • u)
        rw [mul_smul] }
  have finj : Function.Injective f := by
    intro a b hab
    apply eq_of_smul_eq_smul (α := U)
    intro u
    exact DFunLike.congr_fun hab u
  have fmul : ∀ (a b : G) (u : U), f (a * b) u = f a (f b u) := by
    intro a b u
    rw [map_mul]
    rfl
  have A : ∀ (g : G) (p : ℕ), p.Prime → orderOf g = p →
      (p = 2 → ∀ i : U, i ^ 2 = -1 → f g i = i) → False := by
    intro g p hp hg hi
    apply oma_key U p hp (f g) _ _ hi
    · rw [← map_pow, ← hg, pow_orderOf_eq_one, map_one]
    · intro h
      have : g = 1 := finj (by rw [h, map_one])
      rw [this, orderOf_one] at hg
      exact hp.ne_one hg.symm
  obtain ⟨i0, hi0⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : U) (n := 2) (by norm_num)
  have sq : ∀ g : G, f g i0 = i0 ∨ f g i0 = -i0 := by
    intro g
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, hi0, map_neg, map_one]
  have B : ∀ g : G, orderOf g = 2 → f g i0 = -i0 := by
    intro g hg
    rcases sq g with h | h
    · exfalso
      apply A g 2 Nat.prime_two hg
      intro _ i hii
      have : i ^ 2 = i0 ^ 2 := by rw [hii, hi0]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with e | e
      · rw [e, h]
      · rw [e, map_neg, h]
    · exact h
  have ne : i0 ≠ -i0 := by
    intro h
    have h2 : (2 : U) * i0 = 0 := by linear_combination h
    have h3 : i0 = 0 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [h3] at hi0
    norm_num at hi0
  have C : ∀ g : G, g ^ 2 = 1 := by
    intro g
    have hn : orderOf g ≠ 0 := (orderOf_pos g).ne'
    have hprime : ∀ {d : ℕ}, d.Prime → d ∣ orderOf g → d = 2 := by
      intro d hd hdvd
      by_contra hd2
      exact A (g ^ (orderOf g / d)) d hd (orderOf_pow_orderOf_div hn hdvd)
        (fun h => absurd h hd2)
    have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hn hprime
    have h4 : ¬ 4 ∣ orderOf g := by
      intro h4
      have hh := orderOf_pow_orderOf_div hn h4
      obtain ⟨h, hhdef⟩ : ∃ h : G, h = g ^ (orderOf g / 4) := ⟨_, rfl⟩
      rw [← hhdef] at hh
      have hh4 : h ^ 4 = 1 := by rw [← hh, pow_orderOf_eq_one]
      have hh2 : h ^ 2 ≠ 1 := by
        intro e
        have := orderOf_dvd_of_pow_eq_one e
        rw [hh] at this
        norm_num at this
      have ho : orderOf (h ^ 2) = 2 :=
        orderOf_eq_prime (by rw [← pow_mul]; exact hh4) hh2
      have h5 := B _ ho
      rw [pow_two, fmul] at h5
      rcases sq h with e | e
      · rw [e, e] at h5
        exact ne h5
      · rw [e, map_neg, e, neg_neg] at h5
        exact ne h5
    have hlen : (orderOf g).primeFactorsList.length ≤ 1 := by
      by_contra hc
      apply h4
      rw [hpow]
      exact pow_dvd_pow 2 (show 2 ≤ (orderOf g).primeFactorsList.length by omega)
    apply orderOf_dvd_iff_pow_eq_one.mp
    have h8 : 2 ^ (orderOf g).primeFactorsList.length ∣ 2 ^ 1 := pow_dvd_pow 2 hlen
    rw [← hpow, pow_one] at h8
    exact h8
  have D : ∀ g h : G, g ≠ 1 → h ≠ 1 → g = h := by
    intro g h hg hh
    by_contra hgh
    have og : orderOf g = 2 := orderOf_eq_prime (C g) hg
    have oh : orderOf h = 2 := orderOf_eq_prime (C h) hh
    have hne1 : g * h ≠ 1 := by
      intro e
      apply hgh
      have e2 : h * h = 1 := by rw [← pow_two]; exact C h
      exact mul_right_cancel (e.trans e2.symm)
    have ogh : orderOf (g * h) = 2 := orderOf_eq_prime (C _) hne1
    have h5 := B _ ogh
    rw [fmul, B h oh, map_neg, B g og, neg_neg] at h5
    exact ne h5
  haveI := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  by_contra hc
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp (not_le.mp hc)
  by_cases ha : a = 1
  · exact hbc (D b c (fun e => hab (ha.trans e.symm)) (fun e => hac (ha.trans e.symm)))
  · by_cases hb : b = 1
    · exact hac (D a c ha (fun e => hbc (hb.trans e.symm)))
    · exact hab (D a b ha hb)
