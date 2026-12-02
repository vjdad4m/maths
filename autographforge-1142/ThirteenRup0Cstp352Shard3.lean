import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp358 : ∀ r : Fin 16, RupLite.checks P (358*16+r.val)=true := by decide +kernel
theorem stp359 : ∀ r : Fin 16, RupLite.checks P (359*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R0
