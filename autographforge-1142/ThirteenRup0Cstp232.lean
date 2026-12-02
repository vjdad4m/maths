import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp232 : ∀ r : Fin 16, RupLite.checks P (232*16+r.val)=true := by decide +kernel
theorem stp233 : ∀ r : Fin 16, RupLite.checks P (233*16+r.val)=true := by decide +kernel
theorem stp234 : ∀ r : Fin 16, RupLite.checks P (234*16+r.val)=true := by decide +kernel
theorem stp235 : ∀ r : Fin 16, RupLite.checks P (235*16+r.val)=true := by decide +kernel
theorem stp236 : ∀ r : Fin 16, RupLite.checks P (236*16+r.val)=true := by decide +kernel
theorem stp237 : ∀ r : Fin 16, RupLite.checks P (237*16+r.val)=true := by decide +kernel
theorem stp238 : ∀ r : Fin 16, RupLite.checks P (238*16+r.val)=true := by decide +kernel
theorem stp239 : ∀ r : Fin 16, RupLite.checks P (239*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R0
