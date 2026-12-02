import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp460 : ∀ r : Fin 16, RupLite.checks P (460*16+r.val)=true := by decide +kernel
theorem stp461 : ∀ r : Fin 16, RupLite.checks P (461*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R0
