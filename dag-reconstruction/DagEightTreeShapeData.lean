import DagEightTreeShape
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagArcCount DagKelly
open DagTreeParentEncoding DagEightDense DagJointDegree
open private oriented_of_wf from DagJointDegreeRecover

namespace DagEightTree
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

def repEdges : Fin 23→Fin 7→Fin 8×Fin 8 := ![
  ![(0,1), (0,5), (1,2), (2,3), (3,4), (5,6), (6,7)],
  ![(0,1), (0,5), (1,2), (2,3), (2,4), (5,6), (6,7)],
  ![(0,1), (0,5), (1,2), (2,3), (2,4), (5,6), (5,7)],
  ![(0,1), (0,5), (1,2), (1,4), (2,3), (5,6), (6,7)],
  ![(0,1), (0,5), (1,2), (1,4), (2,3), (5,6), (5,7)],
  ![(0,1), (0,5), (0,7), (1,2), (1,4), (2,3), (5,6)],
  ![(0,1), (0,4), (0,7), (1,2), (2,3), (4,5), (5,6)],
  ![(0,1), (0,4), (1,2), (2,3), (4,5), (4,6), (4,7)],
  ![(0,1), (0,4), (0,7), (1,2), (2,3), (4,5), (4,6)],
  ![(0,1), (0,4), (0,6), (1,2), (2,3), (4,5), (6,7)],
  ![(0,1), (0,4), (0,6), (0,7), (1,2), (2,3), (4,5)],
  ![(0,1), (0,6), (1,2), (1,3), (1,4), (1,5), (6,7)],
  ![(0,1), (0,5), (1,2), (1,3), (1,4), (5,6), (5,7)],
  ![(0,1), (0,5), (0,7), (1,2), (1,3), (1,4), (5,6)],
  ![(0,1), (0,5), (0,6), (0,7), (1,2), (1,3), (1,4)],
  ![(0,1), (0,4), (0,7), (1,2), (1,3), (4,5), (4,6)],
  ![(0,1), (0,4), (0,6), (1,2), (1,3), (4,5), (6,7)],
  ![(0,1), (0,4), (0,6), (0,7), (1,2), (1,3), (4,5)],
  ![(0,1), (0,4), (0,5), (0,6), (0,7), (1,2), (1,3)],
  ![(0,1), (0,3), (0,5), (0,7), (1,2), (3,4), (5,6)],
  ![(0,1), (0,3), (0,5), (0,6), (0,7), (1,2), (3,4)],
  ![(0,1), (0,3), (0,4), (0,5), (0,6), (0,7), (1,2)],
  ![(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7)]]

theorem repEdge_ascending : ∀ i e,(repEdges i e).1<(repEdges i e).2 := by decide +kernel

def parentType (w : ℕ) : Fin 23 := ⟨w%23,by omega⟩
def parentPerm (w : ℕ) : Fin 8→Fin 8 := mapAt (w/23)

def ParentGood (k : Fin 5040) (w : ℕ) : Prop :=
  (∀ a b : Fin 8,parentPerm w a=parentPerm w b → a=b) ∧
  ∀ a b : Fin 8,pAdj (parentsAt k) a b ↔
    edgeSetAdj (repEdges (parentType w)) (parentPerm w a) (parentPerm w b)

instance (k : Fin 5040) (w : ℕ) : Decidable (ParentGood k w) := by
  unfold ParentGood
  infer_instance

def orientedRep (i : Fin 23) (d : Fin 128) : Graph 8 :=
  orientedCode (repEdges i) (fun j=>d.val.testBit j.val)

def reprCode (z : ℕ) : Graph 8 := fun a b=>z.testBit (8*a.val+b.val)

def LookupValid (lookup : ℕ→ℕ) (i : Fin 23) (d : Fin 128)
    (rawCode keyCode graphCode permCode : ℕ) : Prop :=
  (∀ a b : Fin 8,orientedRep i d a b=reprCode rawCode a b) ∧
  key (reprCode rawCode)=keyCode ∧ lookup keyCode=graphCode ∧
  (∀ a b : Fin 8,mapAt permCode a=mapAt permCode b → a=b) ∧
  ∀ a b : Fin 8,reprCode rawCode a b=reprCode graphCode (mapAt permCode a) (mapAt permCode b)

instance (lookup : ℕ→ℕ) (i : Fin 23) (d : Fin 128) (w k g p : ℕ) :
    Decidable (LookupValid lookup i d w k g p) := by
  unfold LookupValid
  infer_instance

theorem lookup_sound {lookup : ℕ→ℕ} {i : Fin 23} {d : Fin 128} {w k g p : ℕ}
    (h : LookupValid lookup i d w k g p) :
    Iso (orientedRep i d) (reprCode (lookup (key (orientedRep i d)))) := by
  obtain ⟨encoded,ke,ge,inj,edges⟩ := h
  have E : orientedRep i d=reprCode w := funext fun a=>funext (encoded a)
  rw [E,ke,ge]
  let e := Equiv.ofBijective (mapAt p) (Finite.injective_iff_bijective.mp inj)
  exact ⟨e,edges⟩

#print axioms lookup_sound
end DagEightTree
