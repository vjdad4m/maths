import ThirteenRup1Data

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp104 : ∀ r : Fin 16, RupLite.checks P (104*16+r.val)=true := by decide +kernel
theorem stp105 : ∀ r : Fin 16, RupLite.checks P (105*16+r.val)=true := by decide +kernel
theorem stp106 : ∀ r : Fin 16, RupLite.checks P (106*16+r.val)=true := by decide +kernel
theorem stp107 : ∀ r : Fin 16, RupLite.checks P (107*16+r.val)=true := by decide +kernel
theorem stp108 : ∀ r : Fin 16, RupLite.checks P (108*16+r.val)=true := by decide +kernel
theorem stp109 : ∀ r : Fin 16, RupLite.checks P (109*16+r.val)=true := by decide +kernel
theorem stp110 : ∀ r : Fin 16, RupLite.checks P (110*16+r.val)=true := by decide +kernel
theorem stp111 : ∀ r : Fin 16, RupLite.checks P (111*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R1
