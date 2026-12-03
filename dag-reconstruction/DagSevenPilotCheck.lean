import DagSevenPilotBlock0
import DagSevenPilotBlock1
import DagSevenPilotBlock2
import DagSevenPilotBlock3

open DagPathSquare
namespace DagSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem pilot_canonical_iso (b : Fin 4) (m : Fin 32) :
    Iso (graph (pilotMask b m)) (graph (decode pilotBucket pilotBucketFuel (key (graph (pilotMask b m))))) := by
  have good : Valid pilotFastTag pilotBucket pilotWitness pilotBucketFuel (pilotMask b m) := by
    fin_cases b
    · exact pilot_iso_0 m
    · exact pilot_iso_1 m
    · exact pilot_iso_2 m
    · exact pilot_iso_3 m
  have ts : PilotTagSound (pilotMask b m) := by
    fin_cases b
    · exact pilot_tags_0 m
    · exact pilot_tags_1 m
    · exact pilot_tags_2 m
    · exact pilot_tags_3 m
  have result := iso_of_valid good
  rw [quickKey_eq (graph_forward _) ts] at result
  exact result

#print axioms pilot_canonical_iso
end DagSeven
