import ThirteenRup1Data

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp88 : ∀ r : Fin 16, RupLite.checks P (88*16+r.val)=true := by decide +kernel
theorem stp89 : ∀ r : Fin 16, RupLite.checks P (89*16+r.val)=true := by decide +kernel
theorem stp90 : ∀ r : Fin 16, RupLite.checks P (90*16+r.val)=true := by decide +kernel
theorem stp91 : ∀ r : Fin 16, RupLite.checks P (91*16+r.val)=true := by decide +kernel
theorem stp92 : ∀ r : Fin 16, RupLite.checks P (92*16+r.val)=true := by decide +kernel
theorem stp93 : ∀ r : Fin 16, RupLite.checks P (93*16+r.val)=true := by decide +kernel
theorem stp94 : ∀ r : Fin 16, RupLite.checks P (94*16+r.val)=true := by decide +kernel
theorem stp95 : ∀ r : Fin 16, RupLite.checks P (95*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R1
