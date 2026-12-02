import ThirteenRup1FinalEmpty
import ThirteenRupClose
import ThirteenRup1InspectIns
import ThirteenRup1InspectStp

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 35000
theorem contradiction_close (a : Atom→Bool)
    (sat : ∀ i : ℕ,i<P.inputCount→(origin i).Valid 1→CNF.Clause.eval a ((origin i).clause 1)=true) : False := by
  have sf : ∀ i<P.inputCount,CNF.Clause.eval a (P.input i)=true := by
    intro i hi
    exact sat i hi (insAllProbe i hi)
  have st : ∀ i<P.count,RupLite.checks P i=true := stpAllProbe
  exact RupLite.false_of_checked_empty P a sf st 8310 finalIndex finalEmpty

#print axioms contradiction_close

end CubicAttachment.ThirteenPort.Normalize.R1
