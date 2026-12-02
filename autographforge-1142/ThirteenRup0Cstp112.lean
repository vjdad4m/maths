import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp112 : ∀ r : Fin 16, RupLite.checks P (112*16+r.val)=true := by decide +kernel
theorem stp113 : ∀ r : Fin 16, RupLite.checks P (113*16+r.val)=true := by decide +kernel
theorem stp114 : ∀ r : Fin 16, RupLite.checks P (114*16+r.val)=true := by decide +kernel
theorem stp115 : ∀ r : Fin 16, RupLite.checks P (115*16+r.val)=true := by decide +kernel
theorem stp116 : ∀ r : Fin 16, RupLite.checks P (116*16+r.val)=true := by decide +kernel
theorem stp117 : ∀ r : Fin 16, RupLite.checks P (117*16+r.val)=true := by decide +kernel
theorem stp118 : ∀ r : Fin 16, RupLite.checks P (118*16+r.val)=true := by decide +kernel
theorem stp119 : ∀ r : Fin 16, RupLite.checks P (119*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R0
