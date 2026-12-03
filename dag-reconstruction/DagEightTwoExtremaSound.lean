import DagEightTwoExtremaBase

open Finset DagPathSquare DagArcCount DagSourceLayer
open DagEightDense (key key_eq)
open DagEightThreeSinks (PackedValid graphOfCode certificate_sound fromMissing_eq)

namespace DagEightTwoExtrema
set_option maxRecDepth 20000
theorem canonical_from_replay {lookup : ℕ→ℕ}
    (replay : ∀ (i : Fin 16) S, base i⊆S → S.card=5 → ∃ w,PackedValid lookup S w)
    {G : Graph 8} (fg : Forward G) (count : arcCount G univ=23)
    (sinks : TwoExtrema G) : Iso G (graphOfCode (lookup (key G))) := by
  obtain ⟨i,sub,sz⟩ := base_subset_of_graph fg count sinks
  obtain ⟨w,ok⟩ := replay i _ sub sz
  simpa only [fromMissing_eq fg] using certificate_sound ok

theorem reconstruct_forward_from_replay {lookup : ℕ→ℕ}
    (replay : ∀ (i : Fin 16) S, base i⊆S → S.card=5 → ∃ w,PackedValid lookup S w)
    {G H : Graph 8} (fg : Forward G) (fh : Forward H)
    (count : arcCount G univ=23) (sinks : TwoExtrema G) (deck : SameDeck G H) : Iso G H := by
  have ct : arcCount H univ=23 := (arc_reconstruct (by decide : 2≤7) deck) ▸ count
  obtain ⟨a,ha⟩ := canonical_from_replay replay fg count sinks
  rw [key_eq deck] at ha
  obtain ⟨b,hb⟩ := canonical_from_replay replay fh ct (extrema_deck deck sinks)
  refine ⟨a.trans b.symm,fun i j=>?_⟩
  rw [ha]
  simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using
    (hb (b.symm (a i)) (b.symm (a j))).symm

theorem reconstruct_from_replay {lookup : ℕ→ℕ}
    (replay : ∀ (i : Fin 16) S, base i⊆S → S.card=5 → ∃ w,PackedValid lookup S w)
    {G H : Graph 8} (deck : SameDeck G H) (acyc : WellFounded (fun i j=>G i j=true))
    (count : arcCount G univ=23) (sinks : TwoExtrema G) : Iso G H := by
  have h := DagRecognize.dag_recognizable (by decide : 3≤7) deck acyc
  obtain ⟨σ,gF⟩ := topological_numbering G acyc
  obtain ⟨ρ,hF⟩ := topological_numbering H h
  have d' := deck_symm_dag (deck_rename_right σ (deck_symm_dag (deck_rename_right ρ deck)))
  have gr : Iso (rename G σ) G := ⟨σ,fun _ _=>rfl⟩
  have gd := DagSeven.sameDeck_of_iso gr
  have gc := arc_reconstruct (by decide : 2≤7) gd
  obtain ⟨u,hu⟩ := reconstruct_forward_from_replay replay gF hF (gc.symm ▸ count)
    (extrema_deck (deck_symm_dag gd) sinks) d'
  refine ⟨σ.symm.trans (u.trans ρ),fun i j=>?_⟩
  simpa only [Equiv.trans_apply,rename,Equiv.apply_symm_apply] using hu (σ.symm i) (σ.symm j)

#print axioms reconstruct_from_replay
end DagEightTwoExtrema
