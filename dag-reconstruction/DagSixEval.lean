import DagSixScores
import DagSixDecode
import DagSixWitnesses

open DagPathSquare
open scoped BigOperators

namespace DagSix

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def fastKey (G : Graph 6) : Nat :=
  let f (p : Fin 6) := cachedScore (DagFive.pack (card G p))
  (f 0+f 1+f 2+f 3+f 4+f 5)%modulus

theorem fastKey_spec
    (sound : ∀ m : Fin (2^10),cachedScore m=score (DagFiveMemo.key (DagFive.graph m)))
    (G : Graph 6) (gF : Forward G) : fastKey G=key G := by
  have h (p : Fin 6) : cachedScore (DagFive.pack (card G p)) = score (DagFive.deckKey (card G p)) := by
    rw [sound,DagFive.unpack _ (forward_card gF p),DagFiveMemo.key_spec _ (forward_card gF p)]
  unfold fastKey key
  simp only [h]
  apply congrArg (fun z : Nat=>z%modulus)
  simp [Fin.sum_univ_succ,Nat.add_assoc]

def Valid (m : Mask) : Prop :=
  (∀ i,reverseWitness m (forwardWitness m i)=i ∧ forwardWitness m (reverseWitness m i)=i) ∧
    (∀ i j,graph m i j=graph (decode (fastKey (graph m))) (forwardWitness m i) (forwardWitness m j))

instance (m : Mask) : Decidable (Valid m) := by unfold Valid; infer_instance

theorem iso_of_valid {m : Mask} (h : Valid m) :
    Iso (graph m) (graph (decode (fastKey (graph m)))) := by
  refine ⟨⟨forwardWitness m,reverseWitness m,fun i=>(h.1 i).1,fun i=>(h.1 i).2⟩,h.2⟩

def chunkMask (outer : Fin 64) (inner : Fin 16) (i : Fin 32) : Mask :=
  ⟨512*outer.val+32*inner.val+i.val, by
    have := outer.isLt; have := inner.isLt; have := i.isLt; omega⟩

end DagSix
