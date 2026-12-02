import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp32 : ∀ r : Fin 16, RupLite.checks P (32*16+r.val)=true := by decide +kernel
theorem stp33 : ∀ r : Fin 16, RupLite.checks P (33*16+r.val)=true := by decide +kernel
theorem stp34 : ∀ r : Fin 16, RupLite.checks P (34*16+r.val)=true := by decide +kernel
theorem stp35 : ∀ r : Fin 16, RupLite.checks P (35*16+r.val)=true := by decide +kernel
theorem stp36 : ∀ r : Fin 16, RupLite.checks P (36*16+r.val)=true := by decide +kernel
theorem stp37 : ∀ r : Fin 16, RupLite.checks P (37*16+r.val)=true := by decide +kernel
theorem stp38 : ∀ r : Fin 16, RupLite.checks P (38*16+r.val)=true := by decide +kernel
theorem stp39 : ∀ r : Fin 16, RupLite.checks P (39*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R0
