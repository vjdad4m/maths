import DagSevenBase
import DagSixEval
import DagSixScoreSound

open DagPathSquare
open scoped BigOperators
namespace DagSeven
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def tagAt (m : DagSix.Mask) : Nat := score (DagSix.fastKey (DagSix.graph m))

theorem tagAt_pack (G : Graph 6) (forward : Forward G) :
    tagAt (DagSix.pack G)=score (DagSix.key G) := by
  rw [tagAt,DagSix.unpack G forward,DagSix.fastKey_spec DagSix.sound_scores G forward]

def quickKey (tag : DagSix.Mask→Nat) (G : Graph 7) : Nat :=
  let f (p : Fin 7) := tag (DagSix.pack (card G p))
  (f 0+f 1+f 2+f 3+f 4+f 5+f 6)%modulus

theorem quickKey_eq {tag : DagSix.Mask→Nat} {G : Graph 7} (fw : Forward G)
    (sound : ∀ p : Fin 7,tag (DagSix.pack (card G p))=tagAt (DagSix.pack (card G p))) :
    quickKey tag G=key G := by
  have eq (p : Fin 7) : tag (DagSix.pack (card G p))=score (DagSix.key (card G p)) :=
    (sound p).trans (tagAt_pack _ (forward_card fw p))
  unfold quickKey key
  simp only [eq]
  apply congrArg (fun w : Nat=>w%modulus)
  simp [Fin.sum_univ_succ,Nat.add_assoc]

def select (packed tag : Nat) : Nat → Nat
  | 0 => 0
  | fuel+1 =>
    let w := packed % 2^72
    if w=0 then 0
    else if w / 2^21=tag then w % 2^21
    else select (packed >>> 72) tag fuel

def decode (bucket : Nat→Nat) (fuel k : Nat) : Mask :=
  Fin.ofNat (2^21) (select (bucket (k%16384)) (k/16384+1) fuel)

def forwardWitness (get : Nat→Nat) (m : Mask) (i : Fin 7) :=
  mapCode (get m.val % 2^20) i

def reverseWitness (get : Nat→Nat) (m : Mask) (i : Fin 7) :=
  mapCode (get m.val >>> 20) i

def Valid (tag : DagSix.Mask→Nat) (bucket witness : Nat→Nat) (fuel : Nat) (m : Mask) : Prop :=
  (∀ i, reverseWitness witness m (forwardWitness witness m i)=i ∧
    forwardWitness witness m (reverseWitness witness m i)=i) ∧
  (∀ i j,graph m i j=graph (decode bucket fuel (quickKey tag (graph m)))
    (forwardWitness witness m i) (forwardWitness witness m j))

instance (tag : DagSix.Mask→Nat) (bucket witness : Nat→Nat) (fuel : Nat) (m : Mask) :
    Decidable (Valid tag bucket witness fuel m) := by unfold Valid; infer_instance

theorem iso_of_valid {tag : DagSix.Mask→Nat} {bucket witness : Nat→Nat} {fuel : Nat} {m : Mask}
    (h : Valid tag bucket witness fuel m) :
    Iso (graph m) (graph (decode bucket fuel (quickKey tag (graph m)))) :=
  ⟨⟨forwardWitness witness m,reverseWitness witness m,fun i=>(h.1 i).1,fun i=>(h.1 i).2⟩,h.2⟩

#print axioms iso_of_valid
end DagSeven
