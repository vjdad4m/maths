import ThirteenRup2Data

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp244 : ∀ r : Fin 16, RupLite.checks P (244*16+r.val)=true := by decide +kernel
theorem stp245 : ∀ r : Fin 16, RupLite.checks P (245*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R2
