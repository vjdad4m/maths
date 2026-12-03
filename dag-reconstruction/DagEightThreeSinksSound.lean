import DagEightThreeSinksBase
import DagEightDenseSound

open Finset DagPathSquare DagArcCount DagSourceLayer
open DagEightDense (key key_eq mapAt index)

namespace DagEightThreeSinks
set_option maxRecDepth 20000

def graphOfCode (code : ℕ) : Graph 8 := fun i j=>decide (i<j) && !(code.testBit (index i j))
def storedKey (p : ℕ) : ℕ := p % 2^64
def storedCode (p : ℕ) : ℕ := (p / 2^64)%2^28
def storedPerm (p : ℕ) : ℕ := p / 2^92

def PackedValid (lookup : ℕ→ℕ) (S : Finset (Fin 28)) (p : ℕ) : Prop :=
  key (fromMissing S)=storedKey p ∧ lookup (storedKey p)=storedCode p ∧
  (∀ i j : Fin 8,mapAt (storedPerm p) i=mapAt (storedPerm p) j → i=j) ∧
  ∀ i j : Fin 8,fromMissing S i j=graphOfCode (storedCode p)
    (mapAt (storedPerm p) i) (mapAt (storedPerm p) j)

instance (lookup : ℕ→ℕ) (S : Finset (Fin 28)) (p : ℕ) :
    Decidable (PackedValid lookup S p) := by unfold PackedValid; infer_instance

theorem certificate_sound {lookup : ℕ→ℕ} {S : Finset (Fin 28)} {p : ℕ}
    (checked : PackedValid lookup S p) :
    Iso (fromMissing S) (graphOfCode (lookup (key (fromMissing S)))) := by
  obtain ⟨kh,ch,inj,h⟩ := checked
  let e := Equiv.ofBijective (mapAt (storedPerm p)) (Finite.injective_iff_bijective.mp inj)
  refine ⟨e,fun i j=>?_⟩
  rw [kh,ch]
  exact h i j

theorem canonical_from_replay {lookup : ℕ→ℕ}
    (replay : ∀ S, Pattern S → ∃ w,PackedValid lookup S w)
    {G : Graph 8} (fg : Forward G) (count : arcCount G univ=23)
    (sinks : ThreeSinks G) : Iso G (graphOfCode (lookup (key G))) := by
  obtain ⟨w,ok⟩ := replay _ (pattern_of_graph fg count sinks)
  simpa only [fromMissing_eq fg] using certificate_sound ok

theorem reconstruct_forward_from_replay {lookup : ℕ→ℕ}
    (replay : ∀ S, Pattern S → ∃ w,PackedValid lookup S w)
    {G H : Graph 8} (fg : Forward G) (fh : Forward H)
    (count : arcCount G univ=23) (sinks : ThreeSinks G) (deck : SameDeck G H) : Iso G H := by
  have ct : arcCount H univ=23 := (arc_reconstruct (by decide : 2≤7) deck) ▸ count
  obtain ⟨a,ha⟩ := canonical_from_replay replay fg count sinks
  rw [key_eq deck] at ha
  obtain ⟨b,hb⟩ := canonical_from_replay replay fh ct (sinks_deck deck sinks)
  refine ⟨a.trans b.symm,fun i j=>?_⟩
  rw [ha]
  simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using
    (hb (b.symm (a i)) (b.symm (a j))).symm

theorem reconstruct_from_replay {lookup : ℕ→ℕ}
    (replay : ∀ S, Pattern S → ∃ w,PackedValid lookup S w)
    {G H : Graph 8} (deck : SameDeck G H) (acyc : WellFounded (fun i j=>G i j=true))
    (count : arcCount G univ=23) (sinks : ThreeSinks G) : Iso G H := by
  have h := DagRecognize.dag_recognizable (by decide : 3≤7) deck acyc
  obtain ⟨σ,gF⟩ := topological_numbering G acyc
  obtain ⟨ρ,hF⟩ := topological_numbering H h
  have d' := deck_symm_dag (deck_rename_right σ (deck_symm_dag (deck_rename_right ρ deck)))
  have gr : Iso (rename G σ) G := ⟨σ,fun _ _=>rfl⟩
  have gd := DagSeven.sameDeck_of_iso gr
  have gc := arc_reconstruct (by decide : 2≤7) gd
  obtain ⟨u,hu⟩ := reconstruct_forward_from_replay replay gF hF (gc.symm ▸ count)
    (sinks_deck (deck_symm_dag gd) sinks) d'
  refine ⟨σ.symm.trans (u.trans ρ),fun i j=>?_⟩
  simpa only [Equiv.trans_apply,rename,Equiv.apply_symm_apply] using hu (σ.symm i) (σ.symm j)

#print axioms reconstruct_from_replay
end DagEightThreeSinks
