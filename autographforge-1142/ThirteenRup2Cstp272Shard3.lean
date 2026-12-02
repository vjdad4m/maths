import ThirteenRup2Data

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp278 : ∀ r : Fin 16, RupLite.checks P (278*16+r.val)=true := by decide +kernel
theorem stp279 : ∀ r : Fin 16, RupLite.checks P (279*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R2
