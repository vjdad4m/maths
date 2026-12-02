import ThirteenRup1Data

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp240 : ∀ r : Fin 16, RupLite.checks P (240*16+r.val)=true := by decide +kernel
theorem stp241 : ∀ r : Fin 16, RupLite.checks P (241*16+r.val)=true := by decide +kernel
theorem stp242 : ∀ r : Fin 16, RupLite.checks P (242*16+r.val)=true := by decide +kernel
theorem stp243 : ∀ r : Fin 16, RupLite.checks P (243*16+r.val)=true := by decide +kernel
theorem stp244 : ∀ r : Fin 16, RupLite.checks P (244*16+r.val)=true := by decide +kernel
theorem stp245 : ∀ r : Fin 16, RupLite.checks P (245*16+r.val)=true := by decide +kernel
theorem stp246 : ∀ r : Fin 16, RupLite.checks P (246*16+r.val)=true := by decide +kernel
theorem stp247 : ∀ r : Fin 16, RupLite.checks P (247*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R1
