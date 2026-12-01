import DagDegreeDeck

open Finset
open DagPathSquare DagUniversal DagDegreeDeck

namespace DagSourceLayer

abbrev Source (G : Graph n) (x : Fin n) : Prop := indeg G univ x = 0

def sources (G : Graph n) : Finset (Fin n) := univ.filter (Source G)

def CompleteSources (G : Graph n) : Prop :=
  ∀ x y, Source G x → ¬ Source G y → G x y = true

def Loopless (G : Graph n) : Prop := ∀ x, G x x = false

theorem mem_sources {G : Graph n} {v : Fin n} : v ∈ sources G ↔ Source G v := by
  simp [sources]

theorem indeg_zero_iff {G : Graph n} {s : Finset (Fin n)} {v : Fin n} :
    indeg G s v = 0 ↔ ∀ x ∈ s, x ≠ v → G x v = false := by
  simp [indeg, card_eq_zero, eq_empty_iff_forall_notMem]

theorem not_one_of_complete {G : Graph n} (h : CompleteSources G) (hc : 2 ≤ (sources G).card) :
    ∀ v, indeg G univ v ≠ 1 := by
  intro v hv
  have vns : ¬ Source G v := by unfold Source; omega
  have hsub : sources G ⊆ univ.filter (fun x => x ≠ v ∧ G x v = true) := by
    intro x hx
    have hs := mem_sources.mp hx
    exact mem_filter.mpr ⟨mem_univ _,fun ex => vns (ex ▸ hs),h _ _ hs vns⟩
  have hh : (sources G).card ≤ indeg G univ v := card_le_card hsub
  omega

theorem profile_one_zero {G : Graph n} (no : ∀ v, indeg G univ v ≠ 1) :
    profile G univ 1 = 0 := by
  simp [profile, no]

theorem no_one_of_profile {G : Graph n} (h : profile G univ 1 = 0) : ∀ v, indeg G univ v ≠ 1 := by
  intro v hv
  have he : v ∈ (univ : Finset (Fin n)).filter (fun i => indeg G univ i = 1) :=
    mem_filter.mpr ⟨mem_univ _,hv⟩
  have ho := card_pos.mpr ⟨_,he⟩
  exact (Nat.ne_of_gt ho) h

theorem delete_preserves_source {G : Graph n} (no : ∀ v, indeg G univ v ≠ 1) (p v : Fin n) :
    indeg G (univ.erase p) v = 0 ↔ Source G v := by
  let a : Finset (Fin n) := univ.filter (fun x => x ≠ v ∧ G x v = true)
  have e : (univ.erase p).filter (fun x => x ≠ v ∧ G x v = true) = a.erase p := by
    ext x
    simp [a]
  change ((univ.erase p).filter (fun x => x ≠ v ∧ G x v = true)).card = 0 ↔ a.card = 0
  rw [e]
  by_cases hp : p ∈ a
  · rw [card_erase_of_mem hp]
    have hn : a.card ≠ 1 := no v
    have hpos := card_pos.mpr ⟨p,hp⟩
    omega
  · rw [erase_eq_of_notMem hp]

theorem profile_zero_card {G : Graph n} (no : ∀ v, indeg G univ v ≠ 1) (p : Fin n) :
    profile G (univ.erase p) 0 = ((sources G).erase p).card := by
  unfold profile
  congr 1
  ext x
  simp [delete_preserves_source no, mem_sources, and_comm]

theorem deck_matches_source {G H : Graph (n+1)} {p q : Fin (n+1)}
    (eq : Iso (DagPathSquare.card G p) (DagPathSquare.card H q))
    (noG : ∀ v, indeg G univ v ≠ 1) (noH : ∀ v, indeg H univ v ≠ 1)
    (hc : (sources G).card = (sources H).card) :
    Source G p ↔ Source H q := by
  obtain ⟨σ,hσ⟩ := eq
  have he := profile_iso (cardIso σ hσ) 0
  rw [profile_zero_card noG, profile_zero_card noH] at he
  rw [← mem_sources, ← mem_sources]
  by_cases pG : p ∈ sources G <;> by_cases qH : q ∈ sources H
  · simp [pG,qH]
  · rw [card_erase_of_mem pG, erase_eq_of_notMem qH] at he
    have hpos := card_pos.mpr ⟨p,pG⟩
    omega
  · rw [erase_eq_of_notMem pG, card_erase_of_mem qH] at he
    have hpos := card_pos.mpr ⟨q,qH⟩
    omega
  · simp [pG,qH]

theorem transfer_source_on_card {G H : Graph (n+1)} {p q : Fin (n+1)}
    (e : FIso G (univ.erase p) H (univ.erase q))
    (noG : ∀ v, indeg G univ v ≠ 1) (noH : ∀ v, indeg H univ v ≠ 1)
    (x : (univ.erase p : Finset (Fin (n+1)))) : Source G x ↔ Source H (e.val x) := by
  rw [← delete_preserves_source noG p, ← delete_preserves_source noH q, indeg_iso e x]


theorem loopless_deck {G H : Graph (n+1)} (hn : 0 < n) (d : SameDeck G H)
    (gL : Loopless G) : Loopless H := by
  intro x
  let p := x.succAbove (⟨0,hn⟩ : Fin n)
  have hx : x ∈ (univ.erase p : Finset _) :=
    mem_erase.mpr ⟨(Fin.succAbove_ne x _).symm,mem_univ _⟩
  obtain ⟨π,hπ⟩ := deck_symm_dag d
  obtain ⟨σ,hσ⟩ := hπ p
  let e := cardIso σ hσ
  exact (e.property ⟨x,hx⟩ ⟨x,hx⟩).trans (gL _)

theorem complete_sources_transfer {G H : Graph (n+1)} (d : SameDeck G H)
    (gc : CompleteSources G) (noG : ∀ v, indeg G univ v ≠ 1)
    (noH : ∀ v, indeg H univ v ≠ 1)
    (h2 : 2 ≤ (sources H).card) : CompleteSources H := by
  intro x y hx hy
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (show 1 < (sources H).card by omega)
  have hs : ∃ w, Source H w ∧ w ≠ x := by
    by_cases ex : u = x
    · exact ⟨v, mem_sources.mp hv, ex ▸ huv.symm⟩
    · exact ⟨u, mem_sources.mp hu, ex⟩
  obtain ⟨w,hw,hwx⟩ := hs
  have hwy : y ≠ w := fun hyw => hy (hyw ▸ hw)
  obtain ⟨π,hπ⟩ := deck_symm_dag d
  obtain ⟨σ,hσ⟩ := hπ w
  let e := cardIso σ hσ
  let xx : (univ.erase w : Finset _) := ⟨x,mem_erase.mpr ⟨hwx.symm,mem_univ _⟩⟩
  let yy : (univ.erase w : Finset _) := ⟨y,mem_erase.mpr ⟨hwy,mem_univ _⟩⟩
  have h₁ := (transfer_source_on_card e noH noG xx).mp hx
  have h₂ : ¬ Source G (e.val yy) := fun he => hy ((transfer_source_on_card e noH noG yy).mpr he)
  exact (e.property xx yy).trans (gc _ _ h₁ h₂)

theorem lift_source_card {G H : Graph (n+1)} {p q : Fin (n+1)}
    (eq : Iso (DagPathSquare.card G p) (DagPathSquare.card H q))
    (gp : Source G p) (hq : Source H q)
    (gc : CompleteSources G) (hc : CompleteSources H)
    (gL : Loopless G) (hL : Loopless H)
    (noG : ∀ v, indeg G univ v ≠ 1) (noH : ∀ v, indeg H univ v ≠ 1) :
    Iso G H := by
  obtain ⟨σ,hσ⟩ := eq
  let τ : Equiv.Perm (Fin (n+1)) := (finSuccEquiv' p).trans
      ((Equiv.optionCongr σ).trans (finSuccEquiv' q).symm)
  have h₀ : τ p = q := by simp [τ]
  have hs (i : Fin n) : τ (p.succAbove i) = q.succAbove (σ i) := by simp [τ]
  have tt (i : Fin n) : Source G (p.succAbove i) ↔ Source H (q.succAbove (σ i)) := by
    have he := transfer_source_on_card (cardIso σ hσ) noG noH (eraseEquiv p i)
    simpa [cardIso] using he
  refine ⟨τ, fun i j => ?_⟩
  by_cases hip : i = p <;> by_cases hjp : j = p
  · subst i
    subst j
    rw [h₀, gL, hL]
  · subst i
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hjp
    rw [h₀,hs]
    by_cases hj : Source G (p.succAbove j)
    · rw [(indeg_zero_iff.mp hj) _ (mem_univ _) (Fin.succAbove_ne p j).symm,
        (indeg_zero_iff.mp ((tt j).mp hj)) _ (mem_univ _) (Fin.succAbove_ne q (σ j)).symm]
    · rw [gc _ _ gp hj, hc _ _ hq (fun h => hj ((tt j).mpr h))]
  · subst j
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hip
    rw [h₀,hs,(indeg_zero_iff.mp gp) _ (mem_univ _) (Fin.succAbove_ne p i),
      (indeg_zero_iff.mp hq) _ (mem_univ _) (Fin.succAbove_ne q (σ i))]
  · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hip
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hjp
    rw [hs,hs]
    exact hσ i j

theorem source_profile_four {G H : Graph 4} (d : SameDeck G H)
    (gc : CompleteSources G) (h2 : 2 ≤ (sources G).card) :
    profile G univ 0 = profile H univ 0 ∧ profile G univ 1 = profile H univ 1 := by
  let x := profile G univ
  let y := profile H univ
  have h0 : 2 ≤ x 0 := h2
  have h1 : x 1 = 0 := profile_one_zero (not_one_of_complete gc h2)
  have h02 : x 0 + x 2 ≤ 4 := by
    let a := (univ : Finset (Fin 4)).filter (fun i => indeg G univ i = 0)
    let b := (univ : Finset (Fin 4)).filter (fun i => indeg G univ i = 2)
    have hd : Disjoint a b := Finset.disjoint_left.mpr (fun i hi hj => by
      have h₀ := (mem_filter.mp hi).2
      have h₂ := (mem_filter.mp hj).2
      omega)
    change a.card + b.card ≤ 4
    rw [← card_union_of_disjoint hd]
    simpa using (card_le_univ (a ∪ b))
  have e (j : ℕ) : (3-j)*x j + (j+1)*x (j+1) =
      (3-j)*y j + (j+1)*y (j+1) := by
    simpa only [x,y,← profile_recurrence] using sum_card_profile d j
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  norm_num at e0 e1 e2
  change x 0 = y 0 ∧ x 1 = y 1
  omega

/-- A loopless digraph with at least two sources, each pointing to every
non-source, is reconstructible from its vertex-deleted deck at order ≥ 4. -/
theorem reconstruct_complete_sources {G H : Graph (n+1)} (hn : 3 ≤ n)
    (d : SameDeck G H) (gl : Loopless G) (gc : CompleteSources G)
    (hg2 : 2 ≤ (sources G).card) : Iso G H := by
  have h01 : profile G univ 0 = profile H univ 0 ∧ profile G univ 1 = profile H univ 1 := by
    by_cases hh : n = 3
    · subst n
      exact source_profile_four d gc hg2
    · exact ⟨reconstruct_indeg_profile (by omega) d 0, reconstruct_indeg_profile (by omega) d 1⟩
  have noG := not_one_of_complete gc hg2
  have noH : ∀ v, indeg H univ v ≠ 1 := no_one_of_profile
    (h01.2.symm.trans (profile_one_zero noG))
  have hcard : (sources G).card = (sources H).card := h01.1
  have hc := complete_sources_transfer d gc noG noH (hcard ▸ hg2)
  have hl := loopless_deck (by omega) d gl
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (sources G).card by omega)
  obtain ⟨π,hπ⟩ := d
  have gp := mem_sources.mp hp
  have hq := (deck_matches_source (hπ p) noG noH hcard).mp gp
  exact lift_source_card (hπ p) gp hq gc hc gl hl noG noH

#print axioms reconstruct_complete_sources


theorem reconstruct_complete_sinks {G H : Graph (n+1)} (hn : 3 ≤ n)
    (d : SameDeck G H) (gl : Loopless G) (gs : CompleteSources (transpose G))
    (hg2 : 2 ≤ (sources (transpose G)).card) : Iso G H :=
  transpose_iso (reconstruct_complete_sources hn (transpose_deck d) gl gs hg2)

theorem complete_source_sharp_at_three :
    Loopless forkIn ∧ CompleteSources forkIn ∧ 2 ≤ (sources forkIn).card ∧
    SameDeck forkIn forkOut ∧ ¬ Iso forkIn forkOut := by
  have hs := dag_sharp_at_three.2.2.2
  refine ⟨by unfold Loopless; decide, by unfold CompleteSources; decide,
    by decide, deck_symm_dag hs.1, fun h => hs.2 (iso_symm_dag h)⟩

#print axioms reconstruct_complete_sinks
#print axioms complete_source_sharp_at_three


theorem universal_of_unique_source {G : Graph n} (gl : Loopless G)
    (gc : CompleteSources G) (h : (sources G).card = 1) :
    ∃ u, Root G univ u := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (sources G).card by omega)
  have gu := mem_sources.mp hu
  refine ⟨u,mem_univ _, gl u,fun v _ hv => ?_⟩
  have vn : ¬ Source G v := by
    intro hs
    have hgt := one_lt_card.mpr ⟨v,mem_sources.mpr hs,u,hu,hv⟩
    omega
  exact ⟨gc _ _ gu vn,(indeg_zero_iff.mp gu) _ (mem_univ _) hv⟩

/-- A DAG in which every source has an arc to every non-source is
reconstructible from order four, with no DAG assumption on its competitor. -/
theorem reconstruct_dag_complete_source_layer {G H : Graph (n+1)} (hn : 3 ≤ n)
    (d : SameDeck G H) (wf : WellFounded (fun i j => G i j = true))
    (gc : CompleteSources G) : Iso G H := by
  obtain ⟨u,_,hu⟩ := wf.has_min Set.univ (Set.univ_nonempty (α := Fin (n+1)))
  have us : Source G u := indeg_zero_iff.mpr (fun x _ _ => Bool.eq_false_iff.mpr (hu x (Set.mem_univ _)))
  have hp := card_pos.mpr ⟨u,mem_sources.mpr us⟩
  have gl : Loopless G := fun x => Bool.eq_false_iff.mpr (fun hx => wf.irrefl.irrefl x hx)
  by_cases h : 2 ≤ (sources G).card
  · exact reconstruct_complete_sources hn d gl gc h
  · obtain ⟨_,hr⟩ := universal_of_unique_source gl gc (by omega)
    exact reconstruct_universal_source_wf hn d wf hr

#print axioms reconstruct_dag_complete_source_layer

end DagSourceLayer
