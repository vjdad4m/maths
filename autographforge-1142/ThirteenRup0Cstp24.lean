import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp24 : ∀ r : Fin 16, RupLite.checks P (24*16+r.val)=true := by decide +kernel
theorem stp25 : ∀ r : Fin 16, RupLite.checks P (25*16+r.val)=true := by decide +kernel
theorem stp26 : ∀ r : Fin 16, RupLite.checks P (26*16+r.val)=true := by decide +kernel
theorem stp27 : ∀ r : Fin 16, RupLite.checks P (27*16+r.val)=true := by decide +kernel
theorem stp28 : ∀ r : Fin 16, RupLite.checks P (28*16+r.val)=true := by decide +kernel
theorem stp29 : ∀ r : Fin 16, RupLite.checks P (29*16+r.val)=true := by decide +kernel
theorem stp30 : ∀ r : Fin 16, RupLite.checks P (30*16+r.val)=true := by decide +kernel
theorem stp31 : ∀ r : Fin 16, RupLite.checks P (31*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R0
