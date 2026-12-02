import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp256 : ∀ r : Fin 16, RupLite.checks P (256*16+r.val)=true := by decide +kernel
theorem stp257 : ∀ r : Fin 16, RupLite.checks P (257*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R0
