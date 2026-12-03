import DagEightFourBase
import DagEightDenseSound

open Finset DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagArcCount

namespace DagEightFour
open DagEightDense (key key_eq mapAt)
set_option linter.unusedSimpArgs false

def label (code n : ℕ) : Fin 28 := ⟨((code/32^n)%32)%28,by omega⟩
def graphOfCode (code : ℕ) : Graph 8 := ofMissing (label code 0) (label code 1) (label code 2) (label code 3)
def storedKey (p : ℕ) : ℕ := p % 2^64
def storedCode (p : ℕ) : ℕ := (p / 2^64)%2^20
def storedPerm (p : ℕ) : ℕ := p / 2^84

def PackedValid (lookup : ℕ→ℕ) (a b c d : Fin 28) (p : ℕ) : Prop :=
  key (ofMissing a b c d)=storedKey p ∧ lookup (storedKey p)=storedCode p ∧
  (∀ i j : Fin 8,mapAt (storedPerm p) i=mapAt (storedPerm p) j → i=j) ∧
  ∀ i j : Fin 8,ofMissing a b c d i j=
    graphOfCode (storedCode p) (mapAt (storedPerm p) i) (mapAt (storedPerm p) j)

instance (lookup : ℕ→ℕ) (a b c d : Fin 28) (p : ℕ) :
    Decidable (PackedValid lookup a b c d p) := by
  unfold PackedValid
  infer_instance

theorem certificate_sound {lookup : ℕ→ℕ} {a b c d : Fin 28} {p : ℕ}
    (checked : PackedValid lookup a b c d p) :
    Iso (ofMissing a b c d) (graphOfCode (lookup (key (ofMissing a b c d)))) := by
  obtain ⟨key_eq,code_eq,inj,h⟩ := checked
  let e := Equiv.ofBijective (mapAt (storedPerm p)) (Finite.injective_iff_bijective.mp inj)
  refine ⟨e,fun i j=>?_⟩
  rw [key_eq,code_eq]
  exact h i j

theorem canonical_from_replay {lookup : ℕ→ℕ} (replay :
    ∀ a b c d : Fin 28,a<b → b<c → c<d → ∃ w,PackedValid lookup a b c d w)
    {G : Graph 8} (fg : Forward G) (dense : arcCount G univ=24) :
    Iso G (graphOfCode (lookup (key G))) := by
  obtain ⟨a,b,c,d,ab,bc,cd,rfl⟩ := represent fg dense
  obtain ⟨w,ok⟩ := replay a b c d ab bc cd
  exact certificate_sound ok

theorem reconstruct_forward_from_replay {lookup : ℕ→ℕ} (replay :
    ∀ a b c d : Fin 28,a<b → b<c → c<d → ∃ w,PackedValid lookup a b c d w)
    {G H : Graph 8} (fg : Forward G) (fh : Forward H) (dense : arcCount G univ=24)
    (deck : SameDeck G H) : Iso G H := by
  have hd : arcCount H univ=24 := (arc_reconstruct (by decide : 2≤7) deck) ▸ dense
  obtain ⟨a,ha⟩ := canonical_from_replay replay fg dense
  rw [key_eq deck] at ha
  obtain ⟨b,hb⟩ := canonical_from_replay replay fh hd
  refine ⟨a.trans b.symm,fun i j=>?_⟩
  rw [ha]
  simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using
    (hb (b.symm (a i)) (b.symm (a j))).symm

theorem reconstruct_from_replay {lookup : ℕ→ℕ} (replay :
    ∀ a b c d : Fin 28,a<b → b<c → c<d → ∃ w,PackedValid lookup a b c d w)
    {G H : Graph 8} (deck : SameDeck G H) (acyc : WellFounded (fun i j=>G i j=true))
    (dense : arcCount G univ=24) : Iso G H := by
  have h := DagRecognize.dag_recognizable (by decide : 3≤7) deck acyc
  obtain ⟨σ,gF⟩ := topological_numbering G acyc
  obtain ⟨ρ,hF⟩ := topological_numbering H h
  have d' := deck_symm_dag (deck_rename_right σ (deck_symm_dag (deck_rename_right ρ deck)))
  have gr : Iso (rename G σ) G := ⟨σ,fun _ _=>rfl⟩
  have gd := arc_reconstruct (by decide : 2≤7) (DagSeven.sameDeck_of_iso gr)
  obtain ⟨u,hu⟩ := reconstruct_forward_from_replay replay gF hF (gd.symm ▸ dense) d'
  refine ⟨σ.symm.trans (u.trans ρ),fun i j=>?_⟩
  simpa only [Equiv.trans_apply,rename,Equiv.apply_symm_apply] using hu (σ.symm i) (σ.symm j)

#print axioms reconstruct_from_replay
end DagEightFour
