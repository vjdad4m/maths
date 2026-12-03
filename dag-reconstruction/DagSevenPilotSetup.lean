import DagSevenPilotData
import DagSevenCertificateCore

open DagPathSquare
namespace DagSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def pilotFastTag (m : DagSix.Mask) : Nat := pilotTag m.val

def pilotMask (b : Fin 4) (m : Fin 32) : Mask :=
  Fin.ofNat (2^21) (pilotStart + b.val*32 + m.val)

def PilotTagSound (m : Mask) : Prop :=
  ∀ p : Fin 7, pilotFastTag (DagSix.pack (card (graph m) p)) =
    tagAt (DagSix.pack (card (graph m) p))

instance (m : Mask) : Decidable (PilotTagSound m) := by
  unfold PilotTagSound
  infer_instance

end DagSeven
