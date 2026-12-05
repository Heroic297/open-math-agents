import OMAStatements.S_mo_405000
import Mathlib

open OMA.S_mo_405000 Set

lemma mo405000_atoms {X : Type} (s : Set X) : ClosedInf (Atoms s) := by
  intro f hf
  have heq : ∀ n, f n = f 0 := by
    intro n
    have hle : f n ≤ f 0 := hf (Nat.zero_le n)
    obtain ⟨x, _, hx⟩ := (f n).2
    obtain ⟨y, _, hy⟩ := (f 0).2
    have hsub : (f n).1 ⊆ (f 0).1 := hle
    rw [hx, hy] at hsub
    have hxy : x = y := by
      have := hsub (mem_singleton x)
      simpa using this
    apply Subtype.ext
    rw [hx, hy, hxy]
  refine ⟨f 0, ?_, ?_⟩
  · rintro q ⟨n, rfl⟩
    rw [heq n]
  · intro q hq
    exact hq ⟨0, rfl⟩

lemma mo405000_P : ClosedInf P := by
  intro f hf
  have hne : (⋂ n, (f n).1).Nonempty := by
    by_cases h : ∀ n, true ∈ (f n).1
    · exact ⟨true, mem_iInter.2 h⟩
    · push Not at h
      obtain ⟨N, hN⟩ := h
      refine ⟨false, mem_iInter.2 ?_⟩
      intro n
      have h1 : (f (max n N)).1 ⊆ (f n).1 := hf (le_max_left n N)
      have h2 : (f (max n N)).1 ⊆ (f N).1 := hf (le_max_right n N)
      obtain ⟨b, hb⟩ := (f (max n N)).2
      cases b
      · exact h1 hb
      · exact absurd (h2 hb) hN
  refine ⟨⟨⋂ n, (f n).1, hne⟩, ?_, ?_⟩
  · rintro q ⟨n, rfl⟩
    show (⋂ n, (f n).1) ⊆ (f n).1
    exact iInter_subset _ n
  · intro q hq
    show q.1 ⊆ ⋂ n, (f n).1
    refine subset_iInter ?_
    intro n
    exact hq ⟨n, rfl⟩

lemma mo405000_surj (n : ℕ) : Function.Surjective (pref n) := by
  intro a
  refine ⟨⟨fun i => if h : i < n then a ⟨i, h⟩ else false, n, ?_⟩, ?_⟩
  · intro m hm
    have : ¬ m < n := by omega
    simp [this]
  · funext i
    simp [pref, i.2]

theorem OMA.solution : type_of% @OMA.S_mo_405000.main := by
  refine ⟨mo405000_P, mo405000_atoms _, ?_, ?_, ?_, ?_, ?_⟩
  · intro I p
    exact ⟨fun i => (p i).2.some, fun i => (p i).2.some_mem⟩
  · intro n s t hst
    have h' : pref n ⁻¹' s = pref n ⁻¹' t := hst
    exact (mo405000_surj n).preimage_injective h'
  · intro m n h s
    rfl
  · intro n a
    refine ⟨mo405000_atoms _, ?_⟩
    intro t ht htc
    obtain ⟨x, hx⟩ := ht
    exact ⟨⟨{x}, x, htc hx, rfl⟩, singleton_subset_iff.2 hx⟩
  · rintro ⟨F, hF, hcomp⟩
    let y : ℕ → Bool := fun _ => true
    have hy : ({y} : Set (ℕ → Bool)) =
        ⨅ n : ℕ, (fun (x : ℕ → Bool) (i : Fin n) => x i) ⁻¹' {fun i : Fin n => y i} := by
      ext z
      simp only [iInf_eq_iInter, mem_iInter, mem_preimage, mem_singleton_iff]
      constructor
      · intro hz n
        rw [hz]
      · intro hz
        funext k
        exact congrFun (hz (k + 1)) ⟨k, Nat.lt_succ_self k⟩
    have hFy : F {y} = ⨅ n : ℕ, stage n {fun i : Fin n => y i} := by
      rw [hy, map_iInf]
      exact iInf_congr (fun n => hcomp n _)
    have hempty : F {y} = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      rw [hFy, iInf_eq_iInter, mem_iInter] at hx
      obtain ⟨N, hN⟩ := x.2
      have h1 : pref (N + 1) x ∈ ({fun i : Fin (N + 1) => y i} : Set (Fin (N + 1) → Bool)) :=
        hx (N + 1)
      rw [mem_singleton_iff] at h1
      have h2 : x.1 N = true := congrFun h1 ⟨N, Nat.lt_succ_self N⟩
      rw [hN N le_rfl] at h2
      exact Bool.false_ne_true h2
    have hbot : F ∅ = ∅ := map_bot F
    have : ({y} : Set (ℕ → Bool)) = ∅ := hF (hempty.trans hbot.symm)
    exact (singleton_nonempty y).ne_empty this
