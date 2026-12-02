import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp208 : ∀ r : Fin 16, RupLite.checks P (208*16+r.val)=true := by decide +kernel
theorem stp209 : ∀ r : Fin 16, RupLite.checks P (209*16+r.val)=true := by decide +kernel
theorem stp210 : ∀ r : Fin 16, RupLite.checks P (210*16+r.val)=true := by decide +kernel
theorem stp211 : ∀ r : Fin 16, RupLite.checks P (211*16+r.val)=true := by decide +kernel
theorem stp212 : ∀ r : Fin 16, RupLite.checks P (212*16+r.val)=true := by decide +kernel
theorem stp213 : ∀ r : Fin 16, RupLite.checks P (213*16+r.val)=true := by decide +kernel
theorem stp214 : ∀ r : Fin 16, RupLite.checks P (214*16+r.val)=true := by decide +kernel
theorem stp215 : ∀ r : Fin 16, RupLite.checks P (215*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R0
