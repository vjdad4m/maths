import DagSevenFullData
import DagSevenFastMinimum

open DagPathSquare
namespace DagSeven
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def ReplayValid (m : Mask) : Prop :=
  ¬IsFastMinimum m ∨ Valid fullTag fullBucket fullWitness fullFuel m

instance (m : Mask) : Decidable (ReplayValid m) := by unfold ReplayValid; infer_instance

def ReplayTagsValid (m : Mask) : Prop :=
  ¬IsFastMinimum m ∨
    ∀ p : Fin 7, fullTag (DagSix.pack (card (graph m) p)) =
      tagAt (DagSix.pack (card (graph m) p))

instance (m : Mask) : Decidable (ReplayTagsValid m) := by unfold ReplayTagsValid; infer_instance

def replayMask (m : Fin 32) : Mask := Fin.ofNat (2^21) (0x1ac200+m.val)

theorem replay_pilot_valid : ∀ m : Fin 32,ReplayValid (replayMask m) := by decide +kernel

theorem replay_pilot_tag : ∀ m : Fin 32,ReplayTagsValid (replayMask m) := by decide +kernel

theorem replay_pilot_canonical (m : Fin 32) (lo : IsFastMinimum (replayMask m)) :
    Iso (graph (replayMask m)) (graph (decode fullBucket fullFuel (key (graph (replayMask m))))) := by
  have v := (replay_pilot_valid m).resolve_left (not_not_intro lo)
  have t := (replay_pilot_tag m).resolve_left (not_not_intro lo)
  have out := iso_of_valid v
  rw [quickKey_eq (graph_forward _) t] at out
  exact out

#print axioms replay_pilot_canonical
end DagSeven
