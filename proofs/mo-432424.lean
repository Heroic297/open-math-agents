import OMAStatements.S_mo_432424
import Mathlib

open OMA.S_mo_432424

namespace Aux432424

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V]

lemma ex_form (p : Submodule D V) (x : V) (hx : x ∉ p) :
    ∃ f : V →ₗ[D] D, f x = 1 ∧ ∀ y ∈ p, f y = 0 := by
  have hx' : p.mkQ x ≠ 0 := by
    simpa [Submodule.Quotient.mk_eq_zero] using hx
  have hker : LinearMap.ker (LinearMap.toSpanSingleton D (V ⧸ p) (p.mkQ x)) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    rw [LinearMap.toSpanSingleton_apply] at hc
    exact (smul_eq_zero.1 hc).resolve_right hx'
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  refine ⟨g.comp p.mkQ, ?_, ?_⟩
  · have := LinearMap.congr_fun hg (1 : D)
    simpa [LinearMap.toSpanSingleton_apply] using this
  · intro y hy
    have : p.mkQ y = 0 := by
      simpa [Submodule.Quotient.mk_eq_zero] using hy
    rw [LinearMap.comp_apply, this, map_zero]

lemma ex_not_mem (h3 : 3 ≤ Module.rank D V) (a b : V) :
    ∃ z : V, z ∉ Submodule.span D ({a, b} : Set V) := by
  by_contra hc
  have htop : Submodule.span D ({a, b} : Set V) = ⊤ :=
    eq_top_iff.2 (fun z _ => by
      by_contra hz
      exact hc ⟨z, hz⟩)
  have h1 := rank_span_le (R := D) ({a, b} : Set V)
  rw [htop, rank_top] at h1
  have h2 : Cardinal.mk ({a, b} : Set V) ≤ 1 + 1 :=
    Cardinal.mk_insert_le.trans (by simp)
  have h4 := h3.trans (h1.trans h2)
  rw [one_add_one_eq_two] at h4
  have h6 : (3 : ℕ) ≤ 2 := by exact_mod_cast h4
  omega

lemma exch {x y : V} (hx : x ≠ 0) (h : y ∉ Submodule.span D ({x} : Set V)) :
    x ∉ Submodule.span D ({y} : Set V) := by
  intro hm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
  have hc0 : c ≠ 0 := fun e => hx (by rw [← hc, e, zero_smul])
  apply h
  exact Submodule.mem_span_singleton.2 ⟨c⁻¹, by rw [← hc, inv_smul_smul₀ hc0]⟩

lemma exch2 {x y : V} {s : Set V} (h : x ∈ Submodule.span D (insert y s))
    (hx : x ∉ Submodule.span D s) : y ∈ Submodule.span D (insert x s) := by
  obtain ⟨a, z, hz, e⟩ := Submodule.mem_span_insert.1 h
  have ha : a ≠ 0 := by
    intro h0
    apply hx
    rw [e, h0, zero_smul, zero_add]
    exact hz
  refine Submodule.mem_span_insert.2
    ⟨a⁻¹, -(a⁻¹ • z), neg_mem (Submodule.smul_mem _ _ hz), ?_⟩
  rw [e, smul_add, inv_smul_smul₀ ha]
  abel

def T (f : V →ₗ[D] D) (v : V) (h : f v = 0) : LinearMap.GeneralLinearGroup D V where
  val := LinearMap.id + f.smulRight v
  inv := LinearMap.id - f.smulRight v
  val_inv := by
    refine LinearMap.ext fun x => ?_
    show (x - f x • v) + f (x - f x • v) • v = x
    simp [map_sub, map_smul, h]
  inv_val := by
    refine LinearMap.ext fun x => ?_
    show (x + f x • v) - f (x + f x • v) • v = x
    simp [map_add, map_smul, h]

lemma T_app (f : V →ₗ[D] D) (v : V) (h : f v = 0) (x : V) :
    (T f v h).val x = x + f x • v := rfl

lemma T_inv_app (f : V →ₗ[D] D) (v : V) (h : f v = 0) (x : V) :
    (T f v h)⁻¹.val x = x - f x • v := rfl

lemma app_mul (a b : LinearMap.GeneralLinearGroup D V) (x : V) :
    (a * b).val x = a.val (b.val x) := rfl

lemma inv_app (g : LinearMap.GeneralLinearGroup D V) (x : V) :
    g⁻¹.val (g.val x) = x := by
  rw [← app_mul, inv_mul_cancel]
  rfl

lemma app_inv (g : LinearMap.GeneralLinearGroup D V) (x : V) :
    g.val (g⁻¹.val x) = x := by
  rw [← app_mul, mul_inv_cancel]
  rfl

lemma gl_ext {a b : LinearMap.GeneralLinearGroup D V} (h : ∀ x, a.val x = b.val x) : a = b :=
  Units.ext (LinearMap.ext h)

lemma T_mem (f : V →ₗ[D] D) (v : V) (h : f v = 0) : T f v h ∈ SL D V := by
  by_cases hv : v = 0
  · have : T f v h = 1 := by
      refine gl_ext fun x => ?_
      rw [T_app, hv, smul_zero, add_zero]
      rfl
    rw [this]
    exact one_mem _
  · exact Subgroup.subset_closure ⟨f, v, hv, h, fun x => rfl⟩

lemma conj_T (g : LinearMap.GeneralLinearGroup D V) (f : V →ₗ[D] D) (v : V) (h : f v = 0)
    (f' : V →ₗ[D] D) (v' : V) (h' : f' v' = 0)
    (hf : ∀ x, f' x = f (g⁻¹.val x)) (hv : g.val v = v') :
    g * T f v h * g⁻¹ = T f' v' h' := by
  refine gl_ext fun x => ?_
  rw [app_mul, app_mul, T_app, T_app, map_add, map_smul, app_inv, hv, hf]

lemma move1 (w u : V) (hw : w ≠ 0) (hu : u ∉ Submodule.span D ({w} : Set V)) :
    ∃ g ∈ SL D V, g.val w = u := by
  have hw' := exch hw hu
  obtain ⟨a, ha1, ha0⟩ := ex_form _ _ hw'
  obtain ⟨b, hb1, hb0⟩ := ex_form _ _ hu
  have hau : a u = 0 := ha0 u (Submodule.mem_span_singleton_self u)
  have hbw : b w = 0 := hb0 w (Submodule.mem_span_singleton_self w)
  have h : (a + b) (u - w) = 0 := by
    simp [map_sub, ha1, hb1, hau, hbw]
  refine ⟨T (a + b) (u - w) h, T_mem _ _ _, ?_⟩
  rw [T_app]
  simp [ha1, hbw]

lemma move (h3 : 3 ≤ Module.rank D V) (w u : V) (hw : w ≠ 0) (hu : u ≠ 0) :
    ∃ g ∈ SL D V, g.val w = u := by
  by_cases h : u ∈ Submodule.span D ({w} : Set V)
  · obtain ⟨z, hz⟩ := ex_not_mem h3 w w
    have hzw : z ∉ Submodule.span D ({w} : Set V) := by
      simpa using hz
    have hz0 : z ≠ 0 := fun e => hzw (by rw [e]; exact zero_mem _)
    have hzu : z ∉ Submodule.span D ({u} : Set V) := fun hm =>
      hzw ((Submodule.span_singleton_le_iff_mem _ _).2 h hm)
    have huz : u ∉ Submodule.span D ({z} : Set V) := exch hu hzu
    obtain ⟨g1, hg1, e1⟩ := move1 w z hw hzw
    obtain ⟨g2, hg2, e2⟩ := move1 z u hz0 huz
    exact ⟨g2 * g1, mul_mem hg2 hg1, by rw [app_mul, e1, e2]⟩
  · exact move1 w u hw h

lemma key (h3 : 3 ≤ Module.rank D V) (K : Subgroup (LinearMap.GeneralLinearGroup D V))
    (hK : ∀ g ∈ SL D V, ∀ k ∈ K, g * k * g⁻¹ ∈ K)
    (n : LinearMap.GeneralLinearGroup D V) (hn : n ∈ K)
    (v : V) (hv : n.val v ∉ Submodule.span D ({v} : Set V)) :
    SL D V ≤ K := by
  obtain ⟨w, hwdef⟩ : ∃ w, n.val v = w := ⟨_, rfl⟩
  rw [hwdef] at hv
  have hv0 : v ≠ 0 := by
    intro e
    apply hv
    rw [← hwdef, e, map_zero]
    exact zero_mem _
  have hw0 : w ≠ 0 := fun e => hv (by rw [e]; exact zero_mem _)
  have hvw : v ∉ Submodule.span D ({w} : Set V) := exch hv0 hv
  obtain ⟨z, hz⟩ := ex_not_mem h3 v w
  obtain ⟨f, hfz, hf0⟩ := ex_form _ _ hz
  have hfv : f v = 0 := hf0 v (Submodule.subset_span (by simp))
  have hfw : f w = 0 := hf0 w (Submodule.subset_span (by simp))
  obtain ⟨g, hg⟩ : ∃ g : V →ₗ[D] D, ∀ x, g x = f (n⁻¹.val x) :=
    ⟨f.comp n⁻¹.val, fun _ => rfl⟩
  have hgw : g w = 0 := by
    rw [hg, ← hwdef, inv_app, hfv]
  obtain ⟨s, hs⟩ : ∃ s, s = T f v hfv := ⟨_, rfl⟩
  have hsS : s ∈ SL D V := hs ▸ T_mem _ _ _
  obtain ⟨h, hh⟩ : ∃ h, h = n * s * n⁻¹ * s⁻¹ := ⟨_, rfl⟩
  have hhK : h ∈ K := by
    have : n * (s * n⁻¹ * s⁻¹) ∈ K := mul_mem hn (hK s hsS _ (inv_mem hn))
    simpa [hh, mul_assoc] using this
  have hh' : h = T g w hgw * s⁻¹ := by
    rw [hh, hs, conj_T n f v hfv g w hgw hg hwdef]
  have happ : ∀ x, h.val x = (x - f x • v) + g (x - f x • v) • w := by
    intro x
    rw [hh', app_mul, hs, T_inv_app, T_app]
  have hhw : h.val w = w := by
    rw [happ]
    simp [hfw, hgw]
  have hhiw : h⁻¹.val w = w := by
    have := inv_app h w
    rwa [hhw] at this
  obtain ⟨k0, hk1, hk0⟩ := ex_form _ _ hvw
  obtain ⟨k, hk⟩ : ∃ k : V →ₗ[D] D, k = -k0 := ⟨_, rfl⟩
  have hkw : k w = 0 := by
    simp [hk, hk0 w (Submodule.mem_span_singleton_self w)]
  have hkv : k v = -1 := by
    simp [hk, hk1]
  obtain ⟨φ, hφ⟩ : ∃ φ : V →ₗ[D] D, ∀ x, φ x = k (h⁻¹.val x) - k x :=
    ⟨k.comp h⁻¹.val - k, fun _ => rfl⟩
  have hφw : φ w = 0 := by
    rw [hφ, hhiw, sub_self]
  have hqK : T φ w hφw ∈ K := by
    have hrS : T k w hkw ∈ SL D V := T_mem _ _ _
    have hm : h * (T k w hkw * h⁻¹ * (T k w hkw)⁻¹) ∈ K :=
      mul_mem hhK (hK _ hrS _ (inv_mem hhK))
    obtain ⟨k', hk'⟩ : ∃ k' : V →ₗ[D] D, ∀ x, k' x = k (h⁻¹.val x) :=
      ⟨k.comp h⁻¹.val, fun _ => rfl⟩
    have hk'w : k' w = 0 := by
      rw [hk', hhiw, hkw]
    have e1 : h * T k w hkw * h⁻¹ = T k' w hk'w := conj_T h k w hkw k' w hk'w hk' hhw
    have e2 : h * (T k w hkw * h⁻¹ * (T k w hkw)⁻¹) = T φ w hφw := by
      have : h * (T k w hkw * h⁻¹ * (T k w hkw)⁻¹)
          = (h * T k w hkw * h⁻¹) * (T k w hkw)⁻¹ := by
        simp only [mul_assoc]
      rw [this, e1]
      refine gl_ext fun x => ?_
      rw [app_mul, T_inv_app, T_app, T_app]
      have : k' (x - k x • w) = k' x := by
        rw [map_sub, map_smul, hk'w, smul_zero, sub_zero]
      rw [this, hφ, hk', sub_smul]
      abel
    rwa [e2] at hm
  have hφ0 : φ ≠ 0 := by
    intro e
    have h1 : φ (h.val z) = 0 := by rw [e]; rfl
    rw [hφ, inv_app, happ, hfz, one_smul, map_add, map_sub, map_smul, hkw, smul_zero,
      add_zero, hkv] at h1
    have h2 : k z - (k z - -1) = (-1 : D) := by abel
    rw [h2] at h1
    exact one_ne_zero (neg_eq_zero.1 h1)
  -- all forms vanishing on w
  let P : (V →ₗ[D] D) → Prop := fun ψ => ∃ hψ : ψ w = 0, T ψ w hψ ∈ K
  have Padd : ∀ a b, P a → P b → P (a + b) := by
    rintro a b ⟨ha, haK⟩ ⟨hb, hbK⟩
    have hab : (a + b) w = 0 := by simp [ha, hb]
    refine ⟨hab, ?_⟩
    have e : T a w ha * T b w hb = T (a + b) w hab := by
      refine gl_ext fun x => ?_
      rw [app_mul, T_app, T_app, T_app, map_add a, map_smul a, ha, smul_zero, add_zero,
        LinearMap.add_apply, add_smul]
      abel
    exact e ▸ mul_mem haK hbK
  have Pneg : ∀ a, P a → P (-a) := by
    rintro a ⟨ha, haK⟩
    have hna : (-a) w = 0 := by simp [ha]
    refine ⟨hna, ?_⟩
    have e : (T a w ha)⁻¹ = T (-a) w hna := by
      refine gl_ext fun x => ?_
      rw [T_inv_app, T_app, LinearMap.neg_apply, neg_smul, sub_eq_add_neg]
    exact e ▸ inv_mem haK
  have step : ∀ a, P a → ∀ u, a u ≠ 0 → ∀ χ : V →ₗ[D] D, χ w = 0 → χ u = 0 → P χ := by
    intro a hPa u hau χ hχw hχu
    have hPa' := hPa
    obtain ⟨haw, haK⟩ := hPa'
    obtain ⟨χ', hχ'⟩ : ∃ χ' : V →ₗ[D] D, ∀ x, χ' x = χ x * (a u)⁻¹ :=
      ⟨χ.smulRight (a u)⁻¹, fun _ => rfl⟩
    have hχ'u : χ' u = 0 := by rw [hχ', hχu, zero_mul]
    have hχ'w : χ' w = 0 := by rw [hχ', hχw, zero_mul]
    have hgw' : (T χ' u hχ'u).val w = w := by
      rw [T_app, hχ'w, zero_smul, add_zero]
    have hb : (a - χ) w = 0 := by simp [haw, hχw]
    have hform : ∀ x, (a - χ) x = a ((T χ' u hχ'u)⁻¹.val x) := by
      intro x
      rw [T_inv_app, map_sub, map_smul, smul_eq_mul, hχ', mul_assoc, inv_mul_cancel₀ hau,
        mul_one, LinearMap.sub_apply]
    have hPb : P (a - χ) := by
      refine ⟨hb, ?_⟩
      rw [← conj_T (T χ' u hχ'u) a w haw (a - χ) w hb hform hgw']
      exact hK _ (T_mem _ _ _) _ haK
    have := Padd _ _ hPa (Pneg _ hPb)
    have e : a + -(a - χ) = χ := by abel
    rwa [e] at this
  have Pall : ∀ ψ : V →ₗ[D] D, ψ w = 0 → P ψ := by
    intro ψ hψ
    have hPφ : P φ := ⟨hφw, hqK⟩
    obtain ⟨u, hu⟩ : ∃ u, φ u ≠ 0 := by
      by_contra hc
      apply hφ0
      refine LinearMap.ext fun x => ?_
      by_contra hx
      exact hc ⟨x, hx⟩
    have huw : u ∉ Submodule.span D ({w} : Set V) := by
      intro hm
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
      apply hu
      rw [← hc, map_smul, hφw, smul_zero]
    obtain ⟨y, hy⟩ := ex_not_mem h3 w u
    obtain ⟨α, hαy, hα0⟩ := ex_form _ _ hy
    have hPα : P α := step φ hPφ u hu α (hα0 w (Submodule.subset_span (by simp)))
      (hα0 u (Submodule.subset_span (by simp)))
    have huyw : u ∉ Submodule.span D ({y, w} : Set V) := by
      intro hm
      have := exch2 (D := D) (x := u) (y := y) (s := ({w} : Set V)) hm huw
      rw [Set.pair_comm] at this
      exact hy this
    obtain ⟨β, hβu, hβ0⟩ := ex_form _ _ huyw
    have hβw : β w = 0 := hβ0 w (Submodule.subset_span (by simp))
    have hβy : β y = 0 := hβ0 y (Submodule.subset_span (by simp))
    obtain ⟨γ, hγ⟩ : ∃ γ : V →ₗ[D] D, ∀ x, γ x = β x * ψ u :=
      ⟨β.smulRight (ψ u), fun _ => rfl⟩
    have h1 : P γ := step α hPα y (by rw [hαy]; exact one_ne_zero) γ
      (by rw [hγ, hβw, zero_mul]) (by rw [hγ, hβy, zero_mul])
    have h2 : P (ψ - γ) := step φ hPφ u hu (ψ - γ)
      (by rw [LinearMap.sub_apply, hγ, hβw, zero_mul, hψ, sub_zero])
      (by rw [LinearMap.sub_apply, hγ, hβu, one_mul, sub_self])
    have := Padd _ _ h2 h1
    rwa [sub_add_cancel] at this
  refine (Subgroup.closure_le K).2 ?_
  rintro t ⟨f', u, hu0, hf'u, ht⟩
  obtain ⟨m, hm, hmw⟩ := move h3 w u hw0 hu0
  obtain ⟨ψ, hψ⟩ : ∃ ψ : V →ₗ[D] D, ∀ x, ψ x = f' (m.val x) :=
    ⟨f'.comp m.val, fun _ => rfl⟩
  have hψw : ψ w = 0 := by rw [hψ, hmw, hf'u]
  obtain ⟨_, hψK⟩ := Pall ψ hψw
  have e : m * T ψ w hψw * m⁻¹ = T f' u hf'u :=
    conj_T m ψ w hψw f' u hf'u (fun x => by rw [hψ, app_inv]) hmw
  have et : t = T f' u hf'u := gl_ext fun x => ht x
  show t ∈ K
  rw [et, ← e]
  exact hK m hm _ hψK

lemma scalar_comm (h3 : 3 ≤ Module.rank D V) (n : LinearMap.GeneralLinearGroup D V)
    (H : ∀ v, n.val v ∈ Submodule.span D ({v} : Set V))
    (g : LinearMap.GeneralLinearGroup D V) : g * n = n * g := by
  have H' : ∀ v, ∃ c : D, c • v = n.val v := fun v => Submodule.mem_span_singleton.1 (H v)
  have ind : ∀ x y : V, x ≠ 0 → y ∉ Submodule.span D ({x} : Set V) →
      ∀ c : D, n.val x = c • x → n.val y = c • y := by
    intro x y hx hy c hc
    obtain ⟨d, hd⟩ := H' y
    obtain ⟨e, he⟩ := H' (x + y)
    rw [map_add, hc, ← hd, smul_add] at he
    have h1 : (c - e) • x = (e - d) • y := by
      rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add, add_comm (e • y)]
      exact he.symm
    have hed : e - d = 0 := by
      by_contra hne
      apply hy
      have : y = ((e - d)⁻¹ * (c - e)) • x := by
        rw [mul_smul, h1, inv_smul_smul₀ hne]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
    rw [hed, zero_smul] at h1
    have hce : c - e = 0 := (smul_eq_zero.1 h1).resolve_right hx
    have hcd : c = d := (sub_eq_zero.1 hce).trans (sub_eq_zero.1 hed)
    rw [hcd]
    exact hd.symm
  obtain ⟨x, hx⟩ := ex_not_mem h3 (0 : V) 0
  have hx0 : x ≠ 0 := fun e => hx (by rw [e]; exact zero_mem _)
  obtain ⟨z, hz⟩ := ex_not_mem h3 x x
  have hzx : z ∉ Submodule.span D ({x} : Set V) := by
    simpa using hz
  have hz0 : z ≠ 0 := fun e => hzx (by rw [e]; exact zero_mem _)
  obtain ⟨c, hc⟩ := H' x
  have hall : ∀ y, n.val y = c • y := by
    intro y
    by_cases hy : y ∈ Submodule.span D ({x} : Set V)
    · by_cases hy0 : y = 0
      · rw [hy0, map_zero, smul_zero]
      have hzy : z ∉ Submodule.span D ({y} : Set V) := fun hm =>
        hzx ((Submodule.span_singleton_le_iff_mem _ _).2 hy hm)
      have hyz : y ∉ Submodule.span D ({z} : Set V) := exch hy0 hzy
      exact ind z y hz0 hyz c (ind x z hx0 hzx c hc.symm)
    · exact ind x y hx0 hy c hc.symm
  have central : ∀ a : D, a * c = c * a := by
    intro a
    have h1 := hall (a • x)
    rw [map_smul, hall x, smul_smul, smul_smul] at h1
    have h2 : (a * c - c * a) • x = 0 := by
      rw [sub_smul, h1, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hx0)
  refine gl_ext fun y => ?_
  rw [app_mul, app_mul, hall, hall, map_smul]

lemma noncomm (h3 : 3 ≤ Module.rank D V) :
    ∃ s : SL D V, s ∉ Subgroup.center (SL D V) := by
  obtain ⟨v, hv⟩ := ex_not_mem h3 (0 : V) 0
  have hv0 : v ≠ 0 := fun e => hv (by rw [e]; exact zero_mem _)
  obtain ⟨w, hw⟩ := ex_not_mem h3 v v
  have hwv : w ∉ Submodule.span D ({v} : Set V) := by
    simpa using hw
  obtain ⟨u, hu⟩ := ex_not_mem h3 v w
  have hu0 : u ≠ 0 := fun e => hu (by rw [e]; exact zero_mem _)
  have hwuv : w ∉ Submodule.span D ({u, v} : Set V) := by
    intro hm
    have := exch2 (D := D) (x := w) (y := u) (s := ({v} : Set V)) hm hwv
    rw [Set.pair_comm] at this
    exact hu this
  have hvuw : v ∉ Submodule.span D ({u, w} : Set V) := by
    intro hm
    have := exch2 (D := D) (x := v) (y := u) (s := ({w} : Set V)) hm (exch hv0 hwv)
    exact hu this
  obtain ⟨a, haw, ha0⟩ := ex_form _ _ hwuv
  obtain ⟨b, hbv, hb0⟩ := ex_form _ _ hvuw
  have hav : a v = 0 := ha0 v (Submodule.subset_span (by simp))
  have hbu : b u = 0 := hb0 u (Submodule.subset_span (by simp))
  have hbw : b w = 0 := hb0 w (Submodule.subset_span (by simp))
  refine ⟨⟨T a v hav, T_mem _ _ _⟩, fun hc => ?_⟩
  have h1 := Subgroup.mem_center_iff.1 hc ⟨T b u hbu, T_mem _ _ _⟩
  have h2 : T b u hbu * T a v hav = T a v hav * T b u hbu := congrArg Subtype.val h1
  have h4 := congrArg (fun m : LinearMap.GeneralLinearGroup D V => m.val w) h2
  simp only [app_mul, T_app, haw, hbw, hbv, one_smul, zero_smul, add_zero, map_add,
    zero_add] at h4
  exact hu0 (by simpa using h4)

end Aux432424

open Aux432424 in
theorem OMA.solution : type_of% @OMA.S_mo_432424.main := by
  intro D V _ _ _ h3
  have hnt : Nontrivial (SL D V ⧸ Subgroup.center (SL D V)) := by
    obtain ⟨s, hs⟩ := noncomm (D := D) (V := V) h3
    refine ⟨⟨QuotientGroup.mk s, 1, fun e => hs ?_⟩⟩
    exact (QuotientGroup.eq_one_iff s).1 e
  refine { eq_bot_or_eq_top_of_normal := fun H hH => ?_ }
  obtain ⟨N, hNdef⟩ : ∃ N : Subgroup (SL D V),
      N = H.comap (QuotientGroup.mk' (Subgroup.center (SL D V))) := ⟨_, rfl⟩
  have hN : N.Normal := hNdef ▸ hH.comap _
  by_cases hle : N ≤ Subgroup.center (SL D V)
  · left
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    have ha : a ∈ N := by
      rw [hNdef]
      exact hx
    rw [Subgroup.mem_bot]
    exact (QuotientGroup.eq_one_iff a).2 (hle ha)
  · right
    obtain ⟨n, hnN, hnZ⟩ := SetLike.not_le_iff_exists.1 hle
    obtain ⟨v, hv⟩ : ∃ v : V, (n : LinearMap.GeneralLinearGroup D V).val v ∉
        Submodule.span D ({v} : Set V) := by
      by_contra hc
      apply hnZ
      rw [Subgroup.mem_center_iff]
      intro g
      apply Subtype.ext
      exact scalar_comm h3 (n : LinearMap.GeneralLinearGroup D V)
        (fun v => by
          by_contra hv
          exact hc ⟨v, hv⟩) (g : LinearMap.GeneralLinearGroup D V)
    have hSK : SL D V ≤ N.map (SL D V).subtype := by
      refine key h3 _ ?_ (n : LinearMap.GeneralLinearGroup D V) ⟨n, hnN, rfl⟩ v hv
      rintro g hg k ⟨m, hm, rfl⟩
      exact ⟨⟨g, hg⟩ * m * ⟨g, hg⟩⁻¹, hN.conj_mem m hm ⟨g, hg⟩, rfl⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    have ha : a ∈ N := by
      obtain ⟨m, hm, e⟩ := hSK a.2
      have : m = a := Subtype.ext e
      exact this ▸ hm
    rw [hNdef] at ha
    exact ha
