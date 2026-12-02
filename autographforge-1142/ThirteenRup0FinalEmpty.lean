import ThirteenRup0Data
namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 35000
theorem finalIndex : 11890<P.inputCount+P.count := by decide
theorem finalEmpty : RupLite.get P 11890=[] := by rfl
#print axioms finalEmpty
end CubicAttachment.ThirteenPort.Normalize.R0
