import ThirteenRup2Data

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp56 : ∀ r : Fin 16, RupLite.checks P (56*16+r.val)=true := by decide +kernel
theorem stp57 : ∀ r : Fin 16, RupLite.checks P (57*16+r.val)=true := by decide +kernel
theorem stp58 : ∀ r : Fin 16, RupLite.checks P (58*16+r.val)=true := by decide +kernel
theorem stp59 : ∀ r : Fin 16, RupLite.checks P (59*16+r.val)=true := by decide +kernel
theorem stp60 : ∀ r : Fin 16, RupLite.checks P (60*16+r.val)=true := by decide +kernel
theorem stp61 : ∀ r : Fin 16, RupLite.checks P (61*16+r.val)=true := by decide +kernel
theorem stp62 : ∀ r : Fin 16, RupLite.checks P (62*16+r.val)=true := by decide +kernel
theorem stp63 : ∀ r : Fin 16, RupLite.checks P (63*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R2
