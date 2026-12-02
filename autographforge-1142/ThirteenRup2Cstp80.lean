import ThirteenRup2Data

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp80 : ∀ r : Fin 16, RupLite.checks P (80*16+r.val)=true := by decide +kernel
theorem stp81 : ∀ r : Fin 16, RupLite.checks P (81*16+r.val)=true := by decide +kernel
theorem stp82 : ∀ r : Fin 16, RupLite.checks P (82*16+r.val)=true := by decide +kernel
theorem stp83 : ∀ r : Fin 16, RupLite.checks P (83*16+r.val)=true := by decide +kernel
theorem stp84 : ∀ r : Fin 16, RupLite.checks P (84*16+r.val)=true := by decide +kernel
theorem stp85 : ∀ r : Fin 16, RupLite.checks P (85*16+r.val)=true := by decide +kernel
theorem stp86 : ∀ r : Fin 16, RupLite.checks P (86*16+r.val)=true := by decide +kernel
theorem stp87 : ∀ r : Fin 16, RupLite.checks P (87*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R2
