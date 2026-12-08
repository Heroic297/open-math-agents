import OMAStatements.S_mo_39156
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_39156.main := by
  intro F _ _ _ l hl hlq
  constructor
  · let f : (Fin l → F) → F → F := fun c x => ∑ i : Fin l, c i * x ^ (i : ℕ)
    let G : (Fin l → F) → Finset (F × F) :=
      fun c => Finset.univ.image (fun x => (x, f c x))
    have hG : ∀ c, (G c).card = Fintype.card F := by
      intro c
      have hinj : Function.Injective (fun x => (x, f c x)) := by
        intro a b h
        exact (Prod.mk.inj h).1
      show (Finset.univ.image (fun x => (x, f c x))).card = Fintype.card F
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    have hint : ∀ c d, c ≠ d → (G c ∩ G d).card < l := by
      intro c d hcd
      let p : F[X] := ∑ i : Fin l, C (c i - d i) * X ^ (i : ℕ)
      have hcoeff : ∀ j : Fin l, p.coeff (j : ℕ) = c j - d j := by
        intro j
        simp only [p, finset_sum_coeff, coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb
          have : (j : ℕ) ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
          simp [this]
        · simp
      have hp : p ≠ 0 := by
        intro h
        apply hcd
        funext j
        have := hcoeff j
        rw [h, coeff_zero] at this
        exact sub_eq_zero.mp this.symm
      have hdeg : p.natDegree < l := by
        rw [natDegree_lt_iff_degree_lt hp]
        exact degree_sum_fin_lt (fun i => c i - d i)
      let Z : Finset F := Finset.univ.filter (fun x => f c x = f d x)
      have hZ : Z.card ≤ p.natDegree := by
        apply card_le_degree_of_subset_roots
        intro x hx
        have hx' : x ∈ Z := hx
        have he : f c x = f d x := (Finset.mem_filter.mp hx').2
        rw [mem_roots hp]
        show p.eval x = 0
        have : p.eval x = f c x - f d x := by
          simp only [p, f, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X,
            sub_mul, Finset.sum_sub_distrib]
        rw [this, he, sub_self]
      have hsub : G c ∩ G d ⊆ Z.image (fun x => (x, f c x)) := by
        intro y hy
        rw [Finset.mem_inter] at hy
        obtain ⟨h1, h2⟩ := hy
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h1
        obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h2
        have h := hb.trans ha.symm
        obtain ⟨hab, hv⟩ := Prod.mk.inj h
        subst hab
        refine Finset.mem_image.mpr ⟨b, ?_, ha⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.symm⟩
      have := (Finset.card_le_card hsub).trans Finset.card_image_le
      omega
    have hGinj : Function.Injective G := by
      intro c d h
      by_contra hcd
      have := hint c d hcd
      rw [h, Finset.inter_self, hG] at this
      omega
    refine ⟨Finset.univ.image G, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hGinj, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin]
    · intro A hA
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hA
      exact hG c
    · intro A hA B hB hAB
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hB
      exact hint c d (fun h => hAB (by rw [h]))
  · intro 𝓕 hcard hinter
    have hdisj : (↑𝓕 : Set (Finset (F × F))).PairwiseDisjoint
        (fun A => A.powersetCard l) := by
      intro A hA B hB hAB
      show Disjoint (A.powersetCard l) (B.powersetCard l)
      rw [Finset.disjoint_left]
      intro S hSA hSB
      rw [Finset.mem_powersetCard] at hSA hSB
      have h1 := Finset.card_le_card (Finset.subset_inter hSA.1 hSB.1)
      have h2 := hinter A hA B hB hAB
      omega
    have hsub : 𝓕.biUnion (fun A => A.powersetCard l) ⊆
        (Finset.univ : Finset (F × F)).powersetCard l := by
      intro S hS
      obtain ⟨A, _, hSA⟩ := Finset.mem_biUnion.mp hS
      rw [Finset.mem_powersetCard] at hSA ⊢
      exact ⟨Finset.subset_univ _, hSA.2⟩
    have h := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_prod, ← pow_two] at h
    have hsum : ∑ A ∈ 𝓕, (A.powersetCard l).card
        = 𝓕.card * (Fintype.card F).choose l := by
      rw [Finset.sum_congr rfl (fun A hA => by
        rw [Finset.card_powersetCard, hcard A hA]), Finset.sum_const, smul_eq_mul]
    rw [hsum] at h
    exact h
