import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp314 : ∀ r : Fin 16, RupLite.checks P (314*16+r.val)=true := by decide +kernel
theorem stp315 : ∀ r : Fin 16, RupLite.checks P (315*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R0
