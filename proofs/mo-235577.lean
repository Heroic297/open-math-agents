import OMAStatements.S_mo_235577
import Mathlib

open OMA.S_mo_235577

theorem oma_socle_finite {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {N : Type} [AddCommGroup N] [Module R N] (P : Submodule R N) (hP : P.FG)
    (h : ∀ f : IsLocalRing.ResidueField R →ₗ[R] N, f 1 ∈ P) :
    Module.Finite R (IsLocalRing.ResidueField R →ₗ[R] N) := by
  have : IsNoetherian R P := isNoetherian_of_fg_of_noetherian P hP
  let φ : (IsLocalRing.ResidueField R →ₗ[R] N) →ₗ[R] P :=
    { toFun := fun f => ⟨f 1, h f⟩
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  refine Module.Finite.of_injective φ ?_
  intro f g hfg
  have h1 : f 1 = g 1 := congrArg Subtype.val hfg
  apply LinearMap.ext
  intro y
  obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective y
  have hy : y = a • (1 : IsLocalRing.ResidueField R) := by
    rw [Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq, ha]
  rw [hy, map_smul, map_smul, h1]

theorem oma_dvr (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    ¬ IsSerreSubcategory R (WeaklyFinite R) := by
  intro hSerre
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hm : IsLocalRing.maximalIdeal R = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero
  have hϖm : ϖ ∈ IsLocalRing.maximalIdeal R := by
    rw [hm]; exact Ideal.mem_span_singleton_self ϖ
  have hprime : ∀ p : Ideal R, p.IsPrime → ∀ r ∈ p, r ≠ 0 →
      p = IsLocalRing.maximalIdeal R := by
    intro p hp r hr hr0
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0 hϖ
    have h1 : ϖ ^ n ∈ p := by
      rw [hu] at hr
      exact (Ideal.unit_mul_mem_iff_mem p u.isUnit).mp hr
    have h2 : ϖ ∈ p := hp.mem_of_pow_mem n h1
    apply le_antisymm (IsLocalRing.le_maximalIdeal hp.ne_top)
    rw [hm, Ideal.span_le, Set.singleton_subset_iff]
    exact h2
  have hass : ∀ (M : Type) [AddCommGroup M] [Module R M], (associatedPrimes R M).Finite := by
    intro M _ _
    apply Set.Finite.subset (Set.toFinite ({⊥, IsLocalRing.maximalIdeal R} : Set (Ideal R)))
    intro p hp
    have hpp : p.IsPrime := hp.isPrime
    by_cases h : p = ⊥
    · exact Or.inl h
    · obtain ⟨r, hr, hr0⟩ := (Submodule.ne_bot_iff p).mp h
      exact Or.inr (hprime p hpp r hr hr0)
  let S : Set (RMod R) := {M |
    (Module.Finite R (IsLocalRing.ResidueField R →ₗ[R] M.carrier) ∧
      ∀ x : M.carrier, ∃ n : ℕ, ϖ ^ n • x = 0) ∨ Nonempty (M.carrier ≃ₗ[R] R)}
  have hS : WeaklyFiniteClass R S := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro M (⟨h, _⟩ | ⟨⟨e⟩⟩)
      · exact h
      · refine oma_socle_finite ⊥ Submodule.fg_bot (fun f => ?_)
        rw [Submodule.mem_bot]
        have h1 : ϖ • (1 : IsLocalRing.ResidueField R) = 0 := by
          rw [Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq,
            IsLocalRing.residue_eq_zero_iff]
          exact hϖm
        have h2 : ϖ • f 1 = 0 := by rw [← map_smul, h1, map_zero]
        have h3 : ϖ * e (f 1) = 0 := by
          rw [← smul_eq_mul, ← map_smul, h2, map_zero]
        have h4 : e (f 1) = 0 := (mul_eq_zero.mp h3).resolve_left hϖ0
        exact e.map_eq_zero_iff.mp h4
    · rintro M hM hnt r hr hreg
      rcases hM with ⟨_, htor⟩ | ⟨⟨e⟩⟩
      · exfalso
        obtain ⟨x, hx⟩ := exists_ne (0 : M.carrier)
        obtain ⟨n, hn⟩ := htor x
        rw [hm, Ideal.mem_span_singleton'] at hr
        obtain ⟨c, hc⟩ := hr
        have h1 : r ^ n • x = 0 := by
          rw [← hc, mul_pow, mul_smul, hn, smul_zero]
        have h2 : ∀ k : ℕ, ∀ y : M.carrier, r ^ k • y = 0 → y = 0 := by
          intro k
          induction k with
          | zero => intro y hy; simpa using hy
          | succ k ih =>
            intro y hy
            rw [pow_succ, mul_smul] at hy
            exact hreg y (ih _ hy)
        exact hx (h2 n x h1)
      · intro rM
        have hr0 : r ≠ 0 := by
          intro h
          obtain ⟨x, hx⟩ := exists_ne (0 : M.carrier)
          exact hx (hreg x (by rw [h, zero_smul]))
        have hfin : Module.Finite R M.carrier := Module.Finite.equiv e.symm
        have hnt' : Nontrivial (M.carrier ⧸ rM) := by
          refine nontrivial_of_ne (Submodule.Quotient.mk (e.symm 1)) 0 (fun h => ?_)
          rw [Submodule.Quotient.mk_eq_zero] at h
          obtain ⟨z, hz⟩ := h
          have h1 : r * e z = 1 := by
            have := congrArg e hz
            simpa using this
          have hu : IsUnit r := isUnit_iff_exists_inv.mpr ⟨e z, h1⟩
          exact (IsLocalRing.mem_maximalIdeal r).mp hr hu
        have htor : ∀ x : M.carrier ⧸ rM, ∃ n : ℕ, ϖ ^ n • x = 0 := by
          intro x
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective rM x
          obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0 hϖ
          refine ⟨n, ?_⟩
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
          refine ⟨(↑u⁻¹ : R) • y, ?_⟩
          show r • ((↑u⁻¹ : R) • y) = ϖ ^ n • y
          rw [smul_smul]
          congr 1
          rw [hu, mul_comm (u : R), mul_assoc, Units.mul_inv, mul_one]
        refine ⟨Or.inl ⟨?_, htor⟩, hnt', ?_⟩
        · exact oma_socle_finite (N := M.carrier ⧸ rM) ⊤ (IsNoetherian.noetherian _)
            (fun f => Submodule.mem_top)
        · have h0 : krullDimMod R (M.carrier ⧸ rM) = 0 := by
            have hmem : IsLocalRing.closedPoint R ∈ Module.support R (M.carrier ⧸ rM) := by
              rw [Module.mem_support_iff_of_finite]
              refine IsLocalRing.le_maximalIdeal (fun h => ?_)
              have h1 : (1 : R) ∈ Module.annihilator R (M.carrier ⧸ rM) := by
                rw [h]; exact Submodule.mem_top
              obtain ⟨a, b, hab⟩ := hnt'
              rw [Module.mem_annihilator] at h1
              have ha := h1 a
              have hb := h1 b
              rw [one_smul] at ha hb
              exact hab (ha.trans hb.symm)
            have huniq : ∀ p ∈ Module.support R (M.carrier ⧸ rM),
                p = IsLocalRing.closedPoint R := by
              intro p hp
              rw [Module.mem_support_iff_of_finite] at hp
              have hrp : r ∈ p.asIdeal := by
                apply hp
                rw [Module.mem_annihilator]
                intro x
                obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective rM x
                rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
                exact ⟨y, rfl⟩
              apply PrimeSpectrum.ext
              exact hprime p.asIdeal p.isPrime r hrp hr0
            have : Unique (Module.support R (M.carrier ⧸ rM)) :=
              { default := ⟨_, hmem⟩
                uniq := fun p => Subtype.ext (huniq p.1 p.2) }
            exact Order.krullDim_eq_zero_of_unique
          have h1 : krullDimMod R M.carrier = 1 := by
            have hsupp : Module.support R M.carrier = Set.univ := by
              rw [Set.eq_univ_iff_forall]
              intro p
              rw [Module.mem_support_iff_of_finite]
              intro a ha
              rw [Module.mem_annihilator] at ha
              have h2 := congrArg e (ha (e.symm 1))
              have h3 : a = 0 := by simpa using h2
              rw [h3]
              exact zero_mem _
            unfold krullDimMod
            rw [hsupp, Order.krullDim_eq_of_orderIso (OrderIso.Set.univ)]
            exact IsPrincipalIdealRing.ringKrullDim_eq_one R
              (IsDiscreteValuationRing.not_isField R)
          rw [h0, h1, zero_add]
    · intro M _
      exact hass M.carrier
    · rintro M (⟨_, htor⟩ | ⟨⟨e⟩⟩)
      · have htop : ∀ x : M.carrier, x ∈ mTorsion R M.carrier := by
          intro x
          obtain ⟨n, hn⟩ := htor x
          refine ⟨n, fun a ha => ?_⟩
          rw [hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at ha
          obtain ⟨c, hc⟩ := ha
          rw [← hc, mul_smul, hn, smul_zero]
        have hz : ∀ x : M.carrier ⧸ mTorsion R M.carrier, x = 0 := by
          intro x
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
          rw [Submodule.Quotient.mk_eq_zero]
          exact htop y
        refine Or.inl ⟨?_, fun x => ⟨0, ?_⟩⟩
        · refine oma_socle_finite (N := M.carrier ⧸ mTorsion R M.carrier) ⊥ Submodule.fg_bot
            (fun f => ?_)
          rw [Submodule.mem_bot]
          exact hz _
        · exact hz _
      · have hbot : mTorsion R M.carrier = ⊥ := by
          rw [Submodule.eq_bot_iff]
          rintro x ⟨n, hn⟩
          have h1 : ϖ ^ n • x = 0 := hn _ (Ideal.pow_mem_pow hϖm n)
          have h2 : ϖ ^ n * e x = 0 := by
            rw [← smul_eq_mul, ← map_smul, h1, map_zero]
          have h3 : e x = 0 := (mul_eq_zero.mp h2).resolve_left (pow_ne_zero n hϖ0)
          exact e.map_eq_zero_iff.mp h3
        exact Or.inr ⟨(Submodule.quotEquivOfEqBot _ hbot).trans e⟩
  let K := FractionRing R
  let f : R →ₗ[R] K := Algebra.linearMap R K
  let Q := K ⧸ LinearMap.range f
  have hinj : Function.Injective f := IsFractionRing.injective R K
  have hϖK : algebraMap R K ϖ ≠ 0 := by
    intro h
    exact hϖ0 (IsFractionRing.injective R K (by rw [h, map_zero]))
  have hR : RMod.mk R ∈ WeaklyFinite R :=
    ⟨S, hS, Or.inr ⟨LinearEquiv.refl R R⟩⟩
  have hQ : RMod.mk Q ∈ WeaklyFinite R := by
    refine ⟨S, hS, Or.inl ⟨?_, ?_⟩⟩
    · show Module.Finite R (IsLocalRing.ResidueField R →ₗ[R] Q)
      refine oma_socle_finite (N := Q)
        (Submodule.span R {Submodule.Quotient.mk (algebraMap R K ϖ)⁻¹})
        (Submodule.fg_span_singleton _) (fun g => ?_)
      have h1 : ϖ • (1 : IsLocalRing.ResidueField R) = 0 := by
        rw [Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq,
          IsLocalRing.residue_eq_zero_iff]
        exact hϖm
      have h2 : ϖ • g 1 = 0 := by rw [← map_smul, h1, map_zero]
      obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective (LinearMap.range f) (g 1)
      rw [← hq, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h2
      obtain ⟨c, hc⟩ := h2
      change algebraMap R K c = ϖ • q at hc
      rw [Algebra.smul_def] at hc
      have h4 : algebraMap R K c * (algebraMap R K ϖ)⁻¹ = q := by
        rw [hc, mul_comm, inv_mul_cancel_left₀ hϖK]
      have h3 : q = c • (algebraMap R K ϖ)⁻¹ :=
        h4.symm.trans (Algebra.smul_def c (algebraMap R K ϖ)⁻¹).symm
      rw [← hq, h3, Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · show ∀ x : Q, ∃ n : ℕ, ϖ ^ n • x = 0
      intro x
      obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range f) x
      obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) q
      have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
      refine ⟨n, ?_⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      refine ⟨a * (↑u⁻¹ : R), ?_⟩
      change algebraMap R K (a * (↑u⁻¹ : R)) = ϖ ^ n • q
      have hbK : algebraMap R K b ≠ 0 := by
        intro h
        exact hb0 (IsFractionRing.injective R K (by rw [h, map_zero]))
      have key : a * (↑u⁻¹ : R) * b = ϖ ^ n * a := by
        rw [hu]
        calc a * (↑u⁻¹ : R) * ((u : R) * ϖ ^ n)
            = a * ((↑u⁻¹ : R) * (u : R)) * ϖ ^ n := by ring
          _ = ϖ ^ n * a := by rw [Units.inv_mul]; ring
      have key' := congrArg (algebraMap R K) key
      rw [map_mul _ _ b, map_mul _ (ϖ ^ n) a] at key'
      rw [Algebra.smul_def, ← hab, ← mul_div_assoc, eq_div_iff hbK]
      exact key'
  have hK : RMod.mk K ∈ WeaklyFinite R :=
    (hSerre (RMod.mk R) (RMod.mk K) (RMod.mk Q) f (LinearMap.range f).mkQ hinj
      (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _)).mpr ⟨hR, hQ⟩
  obtain ⟨T, hT, hKT⟩ := hK
  have hreg : ∀ x : K, ϖ • x = 0 → x = 0 := by
    intro x hx
    rw [Algebra.smul_def] at hx
    exact (mul_eq_zero.mp hx).resolve_left hϖK
  have hntK : Nontrivial K := inferInstance
  obtain ⟨_, hnt, _⟩ := hT.2.1 (RMod.mk K) hKT hntK ϖ hϖm hreg
  have htop : ∀ y : K, y ∈ LinearMap.range (LinearMap.lsmul R K ϖ) := by
    intro y
    refine ⟨(algebraMap R K ϖ)⁻¹ * y, ?_⟩
    rw [LinearMap.lsmul_apply, Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hϖK, one_mul]
  have hz : ∀ x : K ⧸ LinearMap.range (LinearMap.lsmul R K ϖ), x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.Quotient.mk_eq_zero]
    exact htop y
  obtain ⟨a, b, hab⟩ := hnt
  exact hab ((hz a).trans (hz b).symm)

theorem OMA.solution : type_of% @OMA.S_mo_235577.main := by
  exact ⟨ℤ_[2], inferInstance, inferInstance, inferInstance, inferInstance, oma_dvr ℤ_[2]⟩
