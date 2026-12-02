import ThirteenRup1Data

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp8 : ∀ r : Fin 16, RupLite.checks P (8*16+r.val)=true := by decide +kernel
theorem stp9 : ∀ r : Fin 16, RupLite.checks P (9*16+r.val)=true := by decide +kernel
theorem stp10 : ∀ r : Fin 16, RupLite.checks P (10*16+r.val)=true := by decide +kernel
theorem stp11 : ∀ r : Fin 16, RupLite.checks P (11*16+r.val)=true := by decide +kernel
theorem stp12 : ∀ r : Fin 16, RupLite.checks P (12*16+r.val)=true := by decide +kernel
theorem stp13 : ∀ r : Fin 16, RupLite.checks P (13*16+r.val)=true := by decide +kernel
theorem stp14 : ∀ r : Fin 16, RupLite.checks P (14*16+r.val)=true := by decide +kernel
theorem stp15 : ∀ r : Fin 16, RupLite.checks P (15*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R1
