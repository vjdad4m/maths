import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp16 : ∀ r : Fin 16, RupLite.checks P (16*16+r.val)=true := by decide +kernel
theorem stp17 : ∀ r : Fin 16, RupLite.checks P (17*16+r.val)=true := by decide +kernel
theorem stp18 : ∀ r : Fin 16, RupLite.checks P (18*16+r.val)=true := by decide +kernel
theorem stp19 : ∀ r : Fin 16, RupLite.checks P (19*16+r.val)=true := by decide +kernel
theorem stp20 : ∀ r : Fin 16, RupLite.checks P (20*16+r.val)=true := by decide +kernel
theorem stp21 : ∀ r : Fin 16, RupLite.checks P (21*16+r.val)=true := by decide +kernel
theorem stp22 : ∀ r : Fin 16, RupLite.checks P (22*16+r.val)=true := by decide +kernel
theorem stp23 : ∀ r : Fin 16, RupLite.checks P (23*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R0
