import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp96 : ∀ r : Fin 16, RupLite.checks P (96*16+r.val)=true := by decide +kernel
theorem stp97 : ∀ r : Fin 16, RupLite.checks P (97*16+r.val)=true := by decide +kernel
theorem stp98 : ∀ r : Fin 16, RupLite.checks P (98*16+r.val)=true := by decide +kernel
theorem stp99 : ∀ r : Fin 16, RupLite.checks P (99*16+r.val)=true := by decide +kernel
theorem stp100 : ∀ r : Fin 16, RupLite.checks P (100*16+r.val)=true := by decide +kernel
theorem stp101 : ∀ r : Fin 16, RupLite.checks P (101*16+r.val)=true := by decide +kernel
theorem stp102 : ∀ r : Fin 16, RupLite.checks P (102*16+r.val)=true := by decide +kernel
theorem stp103 : ∀ r : Fin 16, RupLite.checks P (103*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R0
