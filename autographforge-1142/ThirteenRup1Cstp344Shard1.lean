import ThirteenRup1Data

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp346 : ∀ r : Fin 9, RupLite.checks P (346*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R1
