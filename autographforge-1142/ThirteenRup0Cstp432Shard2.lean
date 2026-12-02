import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp436 : ∀ r : Fin 16, RupLite.checks P (436*16+r.val)=true := by decide +kernel
theorem stp437 : ∀ r : Fin 16, RupLite.checks P (437*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R0
