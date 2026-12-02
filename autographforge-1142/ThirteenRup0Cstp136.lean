import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp136 : ∀ r : Fin 16, RupLite.checks P (136*16+r.val)=true := by decide +kernel
theorem stp137 : ∀ r : Fin 16, RupLite.checks P (137*16+r.val)=true := by decide +kernel
theorem stp138 : ∀ r : Fin 16, RupLite.checks P (138*16+r.val)=true := by decide +kernel
theorem stp139 : ∀ r : Fin 16, RupLite.checks P (139*16+r.val)=true := by decide +kernel
theorem stp140 : ∀ r : Fin 16, RupLite.checks P (140*16+r.val)=true := by decide +kernel
theorem stp141 : ∀ r : Fin 16, RupLite.checks P (141*16+r.val)=true := by decide +kernel
theorem stp142 : ∀ r : Fin 16, RupLite.checks P (142*16+r.val)=true := by decide +kernel
theorem stp143 : ∀ r : Fin 16, RupLite.checks P (143*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R0
