import SeventeenBridgeWitness0
import SeventeenBridgeWitness1
import SeventeenBridgeWitness2
import SeventeenBridgeWitness3
import SeventeenBridgeWitness4
import CommonNeighborFingerprint

namespace CubicAttachment.SeventeenBridge
open Finset SimpleGraph
set_option maxHeartbeats 0

def model : Fin 5 → SimpleGraph (Fin 17) := ![W0.G,W1.G,W2.G,W3.G,W4.G]

def modelBits : Fin 5 → Fin 17 → Fin 17 → Bool := ![W0.bit,W1.bit,W2.bit,W3.bit,W4.bit]

private theorem adj_bits (m : Fin 5) (a b : Fin 17) : (model m).Adj a b ↔ modelBits m a b=true := by
  fin_cases m <;> rfl

instance (m : Fin 5) : DecidableRel (model m).Adj :=
  fun a b => decidable_of_iff (modelBits m a b=true) (adj_bits m a b).symm

def signatures : Fin 5 → ℕ×ℕ := ![(302,1),(310,1),(318,0),(310,3),(318,1)]

theorem model_signatures (m : Fin 5) : CommonNeighbor.signature (model m)=signatures m := by
  fin_cases m <;> decide

theorem distinct_models {m n : Fin 5} (ne : m≠n) : IsEmpty (model m ≃g model n) := by
  constructor
  intro F
  have E := CommonNeighbor.signature_iso F
  rw [model_signatures,model_signatures] at E
  exact ne ((by decide : Function.Injective signatures) E)

#print axioms model_signatures
#print axioms distinct_models
end CubicAttachment.SeventeenBridge
