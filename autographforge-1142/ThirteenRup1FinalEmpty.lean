import ThirteenRup1Data
namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 35000
theorem finalIndex : 8310<P.inputCount+P.count := by decide
theorem finalEmpty : RupLite.get P 8310=[] := by rfl
#print axioms finalEmpty
end CubicAttachment.ThirteenPort.Normalize.R1
