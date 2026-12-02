import ThirteenRup2Data

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp254 : ∀ r : Fin 16, RupLite.checks P (254*16+r.val)=true := by decide +kernel
theorem stp255 : ∀ r : Fin 16, RupLite.checks P (255*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R2
