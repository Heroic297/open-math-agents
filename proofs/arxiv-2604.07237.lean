import OMAStatements.S_arxiv_2604_07237

open OMA.S_arxiv_2604_07237 SimpleGraph

private lemma OMA.walk_dist_le_aux_2604_07237 {X : Type*} [MetricSpace X] {r : ℝ}
    {U : Set X} : ∀ {x y : U} (w : (stepGraph r U).Walk x y),
    dist x.val y.val ≤ (w.length : ℝ) * r := by
  intro x y w
  induction w with
  | nil => simp
  | @cons u v z huv w' ih =>
    have h1 : dist u.val z.val ≤ dist u.val v.val + dist v.val z.val :=
      dist_triangle _ _ _
    have h2 : dist u.val v.val ≤ r := huv.2
    have h3 : ((Walk.cons huv w').length : ℝ) = (w'.length : ℝ) + 1 := by
      rw [Walk.length_cons]; push_cast; ring
    rw [h3]; linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_07237.main := by
  intro X instMS d _H1 H2 r hr
  obtain ⟨U, N, hcov, hbound⟩ := H2 (2 * r) (by linarith)
  classical
  refine ⟨fun i => {S : Set X | ∃ C : (stepGraph (2 * r) (U i)).ConnectedComponent,
    S = Subtype.val '' C.supp}, 2 * r * N, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, hxi⟩ := hcov x
    refine ⟨i, Subtype.val '' ((stepGraph (2 * r) (U i)).connectedComponentMk
      ⟨x, hxi⟩).supp, ⟨_, rfl⟩, ⟨x, hxi⟩, rfl, rfl⟩
  · rintro i S ⟨C, rfl⟩ a ⟨xa, hxa, rfl⟩ b ⟨yb, hyb, rfl⟩
    have hReach : (stepGraph (2 * r) (U i)).Reachable xa yb :=
      C.reachable_of_mem_supp hxa hyb
    obtain ⟨p, hp, _⟩ := hReach.exists_path_of_dist
    have hwd := OMA.walk_dist_le_aux_2604_07237 p
    have hsupp : ∀ v ∈ p.support, v ∈ C.supp := by
      intro v hv
      have hreach_xav : (stepGraph (2 * r) (U i)).Reachable xa v :=
        (p.takeUntil v hv).reachable
      show (stepGraph (2 * r) (U i)).connectedComponentMk v = C
      rw [← hxa]
      exact (ConnectedComponent.eq.mpr hreach_xav).symm
    have hfin : C.supp.Finite := Set.finite_of_encard_le_coe (hbound i C)
    have hcard : hfin.toFinset.card ≤ N := by
      have hb := hbound i C
      rw [hfin.encard_eq_coe_toFinset_card] at hb
      exact_mod_cast hb
    have hsub : p.support.toFinset ⊆ hfin.toFinset := by
      intro v hv
      simp only [List.mem_toFinset] at hv
      exact hfin.mem_toFinset.mpr (hsupp v hv)
    have hlenbd : p.length + 1 ≤ N := by
      have h1 : p.support.toFinset.card ≤ N :=
        le_trans (Finset.card_le_card hsub) hcard
      have h2 : p.support.toFinset.card = p.support.length :=
        List.toFinset_card_of_nodup hp.support_nodup
      have h3 : p.support.length = p.length + 1 := p.length_support
      omega
    have hpN : (p.length : ℝ) ≤ (N : ℝ) := by
      have : p.length ≤ N := by omega
      exact_mod_cast this
    have h2r : (0 : ℝ) ≤ 2 * r := by linarith
    calc dist xa.val yb.val
        ≤ (p.length : ℝ) * (2 * r) := hwd
      _ ≤ (N : ℝ) * (2 * r) := by nlinarith
      _ = 2 * r * N := by ring
  · rintro i S T ⟨C, rfl⟩ ⟨D, rfl⟩ hST
    have hCD : C ≠ D := by rintro rfl; exact hST rfl
    refine ⟨2 * r, by linarith, ?_⟩
    rintro a ⟨xa, hxa, rfl⟩ b ⟨yb, hyb, rfl⟩
    by_contra hd
    have hd' : dist xa.val yb.val < 2 * r := lt_of_not_ge hd
    have hxy : xa ≠ yb := by
      rintro rfl
      exact hCD (hxa.symm.trans hyb)
    have hadj : (stepGraph (2 * r) (U i)).Adj xa yb := ⟨hxy, le_of_lt hd'⟩
    apply hCD
    exact hxa.symm.trans ((ConnectedComponent.eq.mpr hadj.reachable).trans hyb)
