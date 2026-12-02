import ThirteenRup2Data
namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem finalIndex : 7468<P.inputCount+P.count := by decide
theorem finalEmpty : RupLite.get P 7468=[] := by rfl
#print axioms finalEmpty
end CubicAttachment.ThirteenPort.Normalize.R2
