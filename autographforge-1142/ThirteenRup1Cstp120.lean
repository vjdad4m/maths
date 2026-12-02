import ThirteenRup1Data

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp120 : ∀ r : Fin 16, RupLite.checks P (120*16+r.val)=true := by decide +kernel
theorem stp121 : ∀ r : Fin 16, RupLite.checks P (121*16+r.val)=true := by decide +kernel
theorem stp122 : ∀ r : Fin 16, RupLite.checks P (122*16+r.val)=true := by decide +kernel
theorem stp123 : ∀ r : Fin 16, RupLite.checks P (123*16+r.val)=true := by decide +kernel
theorem stp124 : ∀ r : Fin 16, RupLite.checks P (124*16+r.val)=true := by decide +kernel
theorem stp125 : ∀ r : Fin 16, RupLite.checks P (125*16+r.val)=true := by decide +kernel
theorem stp126 : ∀ r : Fin 16, RupLite.checks P (126*16+r.val)=true := by decide +kernel
theorem stp127 : ∀ r : Fin 16, RupLite.checks P (127*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R1
