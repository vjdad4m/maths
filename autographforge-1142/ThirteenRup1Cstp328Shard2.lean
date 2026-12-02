import ThirteenRup1Data

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp332 : ∀ r : Fin 16, RupLite.checks P (332*16+r.val)=true := by decide +kernel
theorem stp333 : ∀ r : Fin 16, RupLite.checks P (333*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R1
