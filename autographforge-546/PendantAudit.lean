import LegalSchedule
import PendantClasses
import PendantPlanar
import BurningAsymptotic

namespace BurningForts
open Finset SimpleGraph

theorem finite_audit :
    (G 25).Connected ∧
    CubicAttachment.ProperDrawing.HasGeometricDrawing (G 25) ∧
    ChordalRestrained.Chordal (G 25) ∧
    (∀ v,(G 25).degree v≤3) ∧
    powerNumber=26 ∧ BurningUpper.burning (G 25)≤10 := by
  refine ⟨conn (by decide),geometric_planar (by decide),chordal 25,subcubic,?_,Nat.sInf_le ten_burns⟩
  exact exact_power (m:=25) (by decide)

#print axioms finite_audit
end BurningForts
