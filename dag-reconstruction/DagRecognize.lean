import DagSourceTwinsTwo

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagSourceTwinsTwo

namespace DagRecognize

theorem source_of_wf {G : Graph (n+1)} (g : WellFounded (fun i j => G i j = true)) :
    ∃ x, Source G x := by
  obtain ⟨x,_,hx⟩ := g.has_min Set.univ (Set.univ_nonempty (α := Fin (n+1)))
  exact ⟨x,indeg_zero_iff.mpr (fun i _ _ => Bool.eq_false_iff.mpr (hx i (Set.mem_univ _)))⟩

theorem source_of_same_deck_four {G H : Graph 4} (d : SameDeck G H) (gF : Forward G) :
    ∃ x, Source H x := by
  have gz : Source G 0 := indeg_zero_iff.mpr (fun i _ _ =>
    Bool.eq_false_iff.mpr (fun h => (Nat.not_lt_zero i.val) (gF i 0 h)))
  have good1 : indeg G univ (1 : Fin 4) ≤ 1 := by
    have hf : (univ : Finset (Fin 4)).filter (fun x => x ≠ 1 ∧ G x 1 = true) ⊆ {0} := by
      intro x hx
      have hx' : x < (1 : Fin 4) := gF _ _ (mem_filter.mp hx).2.2
      apply mem_singleton.mpr
      apply Fin.ext
      change x.val < 1 at hx'
      change x.val = 0
      omega
    simpa [indeg] using card_le_card hf
  let x := profile G univ
  let y := profile H univ
  have h0 : 0 < x 0 := card_pos.mpr ⟨0,mem_sources.mpr gz⟩
  have x2 : x 2 ≤ 2 := by
    let a : Finset (Fin 4) := {0,1}
    let b := (univ : Finset (Fin 4)).filter (fun z => indeg G univ z = 2)
    have hd : Disjoint a b := Finset.disjoint_left.mpr (fun z h hz => by
      have hdeg := (mem_filter.mp hz).2
      rcases mem_insert.mp h with hh | hh
      · subst z
        change indeg G univ 0 = 0 at gz
        omega
      · have ez := mem_singleton.mp hh
        subst z
        omega)
    have h := card_le_univ (a ∪ b)
    rw [card_union_of_disjoint hd, Fintype.card_fin] at h
    have ha : a.card = 2 := by decide
    exact (show x 2 ≤ 2 from by change b.card ≤ 2; omega)
  by_contra hx
  push Not at hx
  have y0 : y 0 = 0 := by simp [y,profile,hx]
  have e (j : ℕ) : (3-j)*x j + (j+1)*x (j+1) =
      (3-j)*y j + (j+1)*y (j+1) := by
    simpa only [x,y,← profile_recurrence] using sum_card_profile d j
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  norm_num at e0 e1 e2
  omega

theorem wellFounded_of_source_card {H : Graph (n+1)} {p : Fin (n+1)}
    (hp : Source H p) (hl : Loopless H)
    (hc : WellFounded (fun i j => DagPathSquare.card H p i j = true)) :
    WellFounded (fun i j => H i j = true) := by
  obtain ⟨σ, hσ⟩ := topological_numbering (DagPathSquare.card H p) hc
  let τ : Equiv.Perm (Fin (n+1)) := (finSuccEquiv' 0).trans
    ((Equiv.optionCongr σ).trans (finSuccEquiv' p).symm)
  have t0 : τ 0 = p := by simp [τ,finSuccEquiv'_zero]
  have ts (j : Fin n) : τ j.succ = p.succAbove (σ j) := by simp [τ,finSuccEquiv'_zero]
  have hf : Forward (rename H τ) := by
    intro i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp [rename,t0,hl p]
      | succ j => exact fun _ => j.succ_pos
    | succ i =>
      induction j using Fin.cases with
      | zero => simp [rename,t0,source_head_false hl hp]
      | succ j =>
        simp only [rename, ts]
        exact fun h => Fin.succ_lt_succ_iff.mpr (hσ _ _ h)
  exact wf_of_iso (wf_of_forward hf) ⟨τ,fun _ _ => rfl⟩

/-- Acyclicity is recognizable from the vertex-deleted deck at order four. -/
theorem dag_recognizable {G H : Graph (n+1)} (hn : 3 ≤ n)
    (d : SameDeck G H) (g : WellFounded (fun i j => G i j = true)) :
    WellFounded (fun i j => H i j = true) := by
  have hs : ∃ x, Source H x := by
    by_cases h : n = 3
    · subst n
      obtain ⟨σ,hσ⟩ := topological_numbering G g
      have dt := deck_symm_dag (deck_rename_right σ (deck_symm_dag d))
      exact source_of_same_deck_four dt hσ
    · obtain ⟨p,hp⟩ := source_of_wf g
      have hG : 0 < profile G univ 0 := card_pos.mpr ⟨p,mem_sources.mpr hp⟩
      rw [reconstruct_indeg_profile (by omega) d] at hG
      obtain ⟨q,hq⟩ := card_pos.mp hG
      exact ⟨q,mem_sources.mp hq⟩
  obtain ⟨q,hq⟩ := hs
  have hl : Loopless H := loopless_deck (by omega) d
    (fun v => Bool.eq_false_iff.mpr (g.irrefl.irrefl v))
  obtain ⟨π,hπ⟩ := d
  have hd := hπ (π.symm q)
  rw [Equiv.apply_symm_apply] at hd
  exact wellFounded_of_source_card hq hl (wf_of_iso (card_wf g _) hd)

def transitiveTriple : Graph 3 := fun i j => decide (i < j)

def cyclicTriple : Graph 3 := fun i j => (i+1) == j

theorem recognizability_sharp_at_three :
    WellFounded (fun i j => transitiveTriple i j = true) ∧
    SameDeck transitiveTriple cyclicTriple ∧
    ¬ WellFounded (fun i j => cyclicTriple i j = true) := by
  refine ⟨wf_of_forward (by unfold Forward; decide),?_,?_⟩
  · refine ⟨Equiv.refl _,fun p => ?_⟩
    let σ (p : Fin 3) : Equiv.Perm (Fin 2) := if p = 1 then Equiv.swap 0 1 else Equiv.refl _
    refine ⟨σ p,?_⟩
    change ∀ i j, DagPathSquare.card transitiveTriple p i j =
      DagPathSquare.card cyclicTriple p (σ p i) (σ p j)
    revert p
    decide
  · intro h
    obtain ⟨p,hp⟩ := source_of_wf h
    have hr : ∀ p, ¬ Source cyclicTriple p := by unfold Source; decide
    exact hr _ hp

#print axioms dag_recognizable
#print axioms recognizability_sharp_at_three

end DagRecognize
