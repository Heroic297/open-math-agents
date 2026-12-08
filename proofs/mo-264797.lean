import OMAStatements.S_mo_264797
import Mathlib

open MeasureTheory Set Filter Topology
open OMA.S_mo_264797

lemma oma_exp_lip (a b A : ℝ) (ha : a ≤ A) (hb : b ≤ A) :
    |Real.exp a - Real.exp b| ≤ Real.exp A * |a - b| := by
  have key : ∀ a b : ℝ, b ≤ a → a ≤ A → |Real.exp a - Real.exp b| ≤ Real.exp A * |a - b| := by
    intro a b hab haA
    have h1 : Real.exp b ≤ Real.exp a := Real.exp_le_exp.2 hab
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    have h2 := Real.add_one_le_exp (b - a)
    have h3 : Real.exp b = Real.exp a * Real.exp (b - a) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 : Real.exp a - Real.exp b ≤ Real.exp a * (a - b) := by
      have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos a).le
      nlinarith
    exact h4.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 haA) (by linarith))
  rcases le_total b a with h | h
  · exact key a b h ha
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact key b a h hb

theorem OMA.solution : type_of% @OMA.S_mo_264797.main := by
  intro η hη g hg0 _hgneg hgi hg1
  have hint : ∀ F : ℝ → ℝ, Measurable F → ∀ B x : ℝ, (∀ t, 0 ≤ t → |F t| ≤ B) →
      IntegrableOn (fun y => F (x - y) * g y) (Ioc 0 x) := by
    intro F hF B x hB
    refine Integrable.bdd_mul (c := B) hgi.integrableOn ?_ ?_
    · exact (hF.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [Real.norm_eq_abs]
      exact hB _ (by linarith [hy.2])
  have hgle : ∀ s : Set ℝ, ∫ y in s, g y ≤ 1 := by
    intro s
    rw [← hg1]
    exact setIntegral_le_integral hgi (Eventually.of_forall hg0)
  have hbound : ∀ F : ℝ → ℝ, ∀ B x : ℝ, 0 ≤ B → (∀ t, 0 ≤ t → |F t| ≤ B) →
      |∫ y in Ioc 0 x, F (x - y) * g y| ≤ B := by
    intro F B x hB0 hB
    have h1 : ‖∫ y in Ioc 0 x, F (x - y) * g y‖ ≤ ∫ y in Ioc 0 x, B * g y := by
      refine norm_integral_le_of_norm_le (hgi.integrableOn.const_mul B) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 y)]
      exact mul_le_mul_of_nonneg_right (hB _ (by linarith [hy.2])) (hg0 y)
    rw [Real.norm_eq_abs, integral_const_mul] at h1
    exact h1.trans (mul_le_of_le_one_right hB0 (hgle _))
  let P : (ℝ → ℝ) → Prop := fun F => Monotone F ∧ (∀ x, 0 ≤ F x) ∧ (∀ x, F x ≤ 1)
  have habs : ∀ F, P F → ∀ t : ℝ, 0 ≤ t → |F t| ≤ 1 := by
    intro F hF t _
    rw [abs_of_nonneg (hF.2.1 t)]
    exact hF.2.2 t
  have hP : ∀ F, P F → P (step η g F) := by
    intro F hF
    refine ⟨?_, fun x => (Real.exp_pos _).le, fun x => ?_⟩
    · intro a b hab
      unfold step
      apply Real.exp_le_exp.2
      have h1 : ∫ y in Ioc 0 a, F (a - y) * g y ≤ ∫ y in Ioc 0 a, F (b - y) * g y := by
        refine setIntegral_mono_on (hint F hF.1.measurable 1 a (habs F hF)) ?_
          measurableSet_Ioc ?_
        · refine Integrable.bdd_mul (c := 1) hgi.integrableOn ?_ ?_
          · exact (hF.1.measurable.comp
              (measurable_const.sub measurable_id)).aestronglyMeasurable
          · refine Eventually.of_forall (fun y => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (hF.2.1 _)]
            exact hF.2.2 _
        · intro y _
          exact mul_le_mul_of_nonneg_right (hF.1 (by linarith)) (hg0 y)
      have h2 : ∫ y in Ioc 0 a, F (b - y) * g y ≤ ∫ y in Ioc 0 b, F (b - y) * g y := by
        refine setIntegral_mono_set (hint F hF.1.measurable 1 b (habs F hF)) ?_ ?_
        · exact Eventually.of_forall (fun y => mul_nonneg (hF.2.1 _) (hg0 y))
        · exact Eventually.of_forall (Ioc_subset_Ioc_right hab)
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hη.le
      nlinarith
    · unfold step
      rw [Real.exp_le_one_iff]
      have h1 := (le_abs_self _).trans (hbound F 1 x zero_le_one (habs F hF))
      have h3 := mul_le_mul_of_nonneg_left h1 hη.le
      nlinarith
  have hmono : ∀ F H, P F → P H → (∀ x, F x ≤ H x) → ∀ x, step η g F x ≤ step η g H x := by
    intro F H hF hH hFH x
    unfold step
    apply Real.exp_le_exp.2
    have h1 : ∫ y in Ioc 0 x, F (x - y) * g y ≤ ∫ y in Ioc 0 x, H (x - y) * g y :=
      setIntegral_mono_on (hint F hF.1.measurable 1 x (habs F hF))
        (hint H hH.1.measurable 1 x (habs H hH)) measurableSet_Ioc
        (fun y _ => mul_le_mul_of_nonneg_right (hFH _) (hg0 y))
    have h3 := mul_le_mul_of_nonneg_left h1 hη.le
    nlinarith
  let u : ℕ → ℝ → ℝ := fun k => (step η g)^[k] (fun _ => (0 : ℝ))
  have hus : ∀ k, u (k + 1) = step η g (u k) := by
    intro k
    simp only [u, Function.iterate_succ_apply']
  have huP : ∀ k, P (u k) := by
    intro k
    induction k with
    | zero => exact ⟨fun _ _ _ => le_rfl, fun _ => le_rfl, fun _ => zero_le_one⟩
    | succ k ih => rw [hus]; exact hP _ ih
  have hinc : ∀ k x, u k x ≤ u (k + 1) x := by
    intro k
    induction k with
    | zero => intro x; exact (huP 1).2.1 x
    | succ k ih =>
      intro x
      have := hmono _ _ (huP k) (huP (k + 1)) ih x
      rwa [← hus, ← hus] at this
  let F : ℝ → ℝ := fun x => ⨆ k, u k x
  have hbdd : ∀ x, BddAbove (range fun k => u k x) := by
    intro x
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (huP k).2.2 x
  have hlim : ∀ x, Tendsto (fun k => u k x) atTop (𝓝 (F x)) := fun x =>
    tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun k => hinc k x)) (hbdd x)
  have hFP : P F := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      exact ciSup_mono (hbdd b) (fun k => (huP k).1 hab)
    · intro x
      exact le_ciSup (hbdd x) 0
    · intro x
      exact ciSup_le (fun k => (huP k).2.2 x)
  have hsol : ∀ x, F x = step η g F x := by
    intro x
    have h1 : Tendsto (fun k => u (k + 1) x) atTop (𝓝 (F x)) :=
      (hlim x).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k => ∫ y in Ioc 0 x, u k (x - y) * g y) atTop
        (𝓝 (∫ y in Ioc 0 x, F (x - y) * g y)) := by
      refine tendsto_integral_of_dominated_convergence g ?_ hgi.integrableOn ?_ ?_
      · intro k
        exact (hint _ (huP k).1.measurable 1 x (habs _ (huP k))).aestronglyMeasurable
      · intro k
        refine Eventually.of_forall (fun y => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 y), abs_of_nonneg ((huP k).2.1 _)]
        exact mul_le_of_le_one_left (hg0 y) ((huP k).2.2 _)
      · exact Eventually.of_forall (fun y => (hlim (x - y)).mul_const (g y))
    have h3 : Tendsto (fun k => step η g (u k) x) atTop (𝓝 (step η g F x)) := by
      unfold step
      exact (Real.continuous_exp.tendsto _).comp ((h2.const_sub 1).const_mul (-η))
    have h4 : (fun k => u (k + 1) x) = fun k => step η g (u k) x := by
      funext k; rw [hus]
    rw [h4] at h1
    exact tendsto_nhds_unique h1 h3
  refine ⟨F, hFP.1.monotoneOn _, ?_, fun x _ => hsol x, fun x _ => hlim x, ?_⟩
  · intro x _
    refine ⟨?_, hFP.2.2 x⟩
    rw [hsol x]
    exact Real.exp_pos _
  · intro G hG ⟨C, hC⟩ hGsol x hx
    obtain ⟨B, hB1, hCB⟩ : ∃ B : ℝ, 1 ≤ B ∧ C ≤ B := ⟨max C 1, le_max_right _ _, le_max_left _ _⟩
    have hB0 : 0 ≤ B := by linarith
    have hGB : ∀ t, 0 ≤ t → |G t| ≤ B := fun t ht => (hC t ht).trans hCB
    have hFB : ∀ t, 0 ≤ t → |F t| ≤ B := fun t ht => (habs F hFP t ht).trans hB1
    have hJ : Tendsto (fun n : ℕ => ∫ y in Ioi (0:ℝ), Real.exp (-(n:ℝ) * y) * g y) atTop
        (𝓝 (∫ y in Ioi (0:ℝ), (0:ℝ))) := by
      refine tendsto_integral_of_dominated_convergence g ?_ hgi.integrableOn ?_ ?_
      · intro n
        have hc : Continuous (fun y : ℝ => Real.exp (-(n:ℝ) * y)) := by fun_prop
        exact hc.aestronglyMeasurable.mul hgi.aestronglyMeasurable.restrict
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hy' : (0:ℝ) < y := hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 y), abs_of_pos (Real.exp_pos _)]
        refine mul_le_of_le_one_left (hg0 y) ?_
        rw [Real.exp_le_one_iff]
        have : (0:ℝ) ≤ (n:ℝ) * y := mul_nonneg (Nat.cast_nonneg n) hy'.le
        linarith
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hy' : (0:ℝ) < y := hy
        have h1 : Tendsto (fun n : ℕ => (n:ℝ) * y) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_mul_const hy'
        have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).mul_const (g y)
        rw [zero_mul] at h2
        refine h2.congr (fun n => ?_)
        simp only [Function.comp_apply, neg_mul]
    rw [integral_zero] at hJ
    have hK : 0 < Real.exp (η * B) * η := mul_pos (Real.exp_pos _) hη
    have hev := hJ.eventually_lt_const (show (0:ℝ) < 1 / (2 * (Real.exp (η * B) * η)) by positivity)
    obtain ⟨n, hn⟩ := hev.exists
    obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (n:ℝ) := ⟨_, rfl⟩
    have hl0 : 0 ≤ l := by rw [hl]; exact Nat.cast_nonneg n
    rw [← hl] at hn
    obtain ⟨J, hJdef⟩ : ∃ J : ℝ, J = ∫ y in Ioi (0:ℝ), Real.exp (-l * y) * g y := ⟨_, rfl⟩
    rw [← hJdef] at hn
    have hJi : IntegrableOn (fun y => Real.exp (-l * y) * g y) (Ioi 0) := by
      refine Integrable.bdd_mul (c := 1) hgi.integrableOn ?_ ?_
      · have hc : Continuous (fun y : ℝ => Real.exp (-l * y)) := by fun_prop
        exact hc.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hy' : (0:ℝ) < y := hy
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        have : 0 ≤ l * y := mul_nonneg hl0 hy'.le
        linarith
    let T : Set ℝ := (fun t => |G t - F t| * Real.exp (-l * t)) '' Ici 0
    have hTne : T.Nonempty := ⟨_, ⟨0, self_mem_Ici, rfl⟩⟩
    have hTb : BddAbove T := by
      refine ⟨B + B, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      have ht' : (0:ℝ) ≤ t := ht
      have h1 : |G t - F t| ≤ B + B :=
        (abs_sub _ _).trans (add_le_add (hGB t ht') (hFB t ht'))
      have h2 : Real.exp (-l * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ l * t := mul_nonneg hl0 ht'
        linarith
      exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans h1
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = sSup T := ⟨_, rfl⟩
    have hle : ∀ t, 0 ≤ t → |G t - F t| * Real.exp (-l * t) ≤ S := by
      intro t ht
      rw [hS]
      exact le_csSup hTb ⟨t, ht, rfl⟩
    have hS0 : 0 ≤ S :=
      le_trans (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (hle 0 le_rfl)
    have hhalf : ∀ t, 0 ≤ t → |G t - F t| * Real.exp (-l * t) ≤ S / 2 := by
      intro t ht
      have hIG := hint G hG B t hGB
      have hIF := hint F hFP.1.measurable B t hFB
      have hdiff : |(∫ y in Ioc 0 t, G (t - y) * g y) - ∫ y in Ioc 0 t, F (t - y) * g y|
          ≤ S * Real.exp (l * t) * J := by
        rw [← integral_sub hIG hIF, ← Real.norm_eq_abs]
        have hJi' : IntegrableOn (fun y => Real.exp (-l * y) * g y) (Ioc 0 t) :=
          hJi.mono_set Ioc_subset_Ioi_self
        have h1 : ‖∫ y in Ioc 0 t, (G (t - y) * g y - F (t - y) * g y)‖
            ≤ ∫ y in Ioc 0 t, S * Real.exp (l * t) * (Real.exp (-l * y) * g y) := by
          refine norm_integral_le_of_norm_le (hJi'.const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hg0 y)]
          have h2 := hle (t - y) (by linarith [hy.2])
          have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (l * (t - y))).le
          rw [mul_assoc, ← Real.exp_add,
            show -l * (t - y) + l * (t - y) = 0 by ring, Real.exp_zero, mul_one] at h3
          have h4 : Real.exp (l * (t - y)) = Real.exp (l * t) * Real.exp (-l * y) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [h4] at h3
          have h5 := mul_le_mul_of_nonneg_right h3 (hg0 y)
          refine h5.trans (le_of_eq ?_)
          ring
        rw [integral_const_mul] at h1
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hS0 (Real.exp_pos _).le))
        rw [hJdef]
        refine setIntegral_mono_set hJi ?_ ?_
        · exact Eventually.of_forall (fun y => mul_nonneg (Real.exp_pos _).le (hg0 y))
        · exact Eventually.of_forall Ioc_subset_Ioi_self
      have hexpA : ∀ H : ℝ → ℝ, (∀ s, 0 ≤ s → |H s| ≤ B) →
          -η * (1 - ∫ y in Ioc 0 t, H (t - y) * g y) ≤ η * B := by
        intro H hH
        have h1 := (le_abs_self _).trans (hbound H B t hB0 hH)
        have h2 := mul_le_mul_of_nonneg_left h1 hη.le
        nlinarith
      have hmain : |G t - F t| ≤ Real.exp (η * B) * η * (S * Real.exp (l * t) * J) := by
        rw [hGsol t ht, hsol t]
        unfold step
        refine (oma_exp_lip _ _ (η * B) (hexpA G hGB) (hexpA F hFB)).trans ?_
        rw [mul_assoc (Real.exp (η * B))]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [show ∀ a b : ℝ, -η * (1 - a) - -η * (1 - b) = η * (a - b) by intros; ring,
          abs_mul, abs_of_pos hη]
        exact mul_le_mul_of_nonneg_left hdiff hη.le
      have h6 := mul_le_mul_of_nonneg_right hmain (Real.exp_pos (-l * t)).le
      have h7 : Real.exp (l * t) * Real.exp (-l * t) = 1 := by
        rw [← Real.exp_add, show l * t + -l * t = 0 by ring, Real.exp_zero]
      have h8 : Real.exp (η * B) * η * (S * Real.exp (l * t) * J) * Real.exp (-l * t)
          = (Real.exp (η * B) * η * J) * S := by
        linear_combination (Real.exp (η * B) * η * S * J) * h7
      rw [h8] at h6
      have h9 : Real.exp (η * B) * η * J ≤ 1 / 2 := by
        rw [lt_div_iff₀ (by positivity)] at hn
        nlinarith
      have h10 := mul_le_mul_of_nonneg_right h9 hS0
      linarith
    have hSle : S ≤ S / 2 := by
      have : sSup T ≤ S / 2 := by
        refine csSup_le hTne ?_
        rintro _ ⟨t, ht, rfl⟩
        exact hhalf t ht
      rwa [← hS] at this
    have h1 : |G x - F x| * Real.exp (-l * x) ≤ 0 := (hle x hx).trans (by linarith)
    have h2 : |G x - F x| ≤ 0 := by
      by_contra h
      have := mul_pos (not_le.1 h) (Real.exp_pos (-l * x))
      linarith
    have h3 := abs_nonpos_iff.1 h2
    linarith
