import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp336 : ∀ r : Fin 16, RupLite.checks P (336*16+r.val)=true := by decide +kernel
theorem stp337 : ∀ r : Fin 16, RupLite.checks P (337*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R0
