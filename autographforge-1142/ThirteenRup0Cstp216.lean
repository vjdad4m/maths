import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp216 : ∀ r : Fin 16, RupLite.checks P (216*16+r.val)=true := by decide +kernel
theorem stp217 : ∀ r : Fin 16, RupLite.checks P (217*16+r.val)=true := by decide +kernel
theorem stp218 : ∀ r : Fin 16, RupLite.checks P (218*16+r.val)=true := by decide +kernel
theorem stp219 : ∀ r : Fin 16, RupLite.checks P (219*16+r.val)=true := by decide +kernel
theorem stp220 : ∀ r : Fin 16, RupLite.checks P (220*16+r.val)=true := by decide +kernel
theorem stp221 : ∀ r : Fin 16, RupLite.checks P (221*16+r.val)=true := by decide +kernel
theorem stp222 : ∀ r : Fin 16, RupLite.checks P (222*16+r.val)=true := by decide +kernel
theorem stp223 : ∀ r : Fin 16, RupLite.checks P (223*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R0
