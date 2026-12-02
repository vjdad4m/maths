import ThirteenRup2Data

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp176 : ∀ r : Fin 16, RupLite.checks P (176*16+r.val)=true := by decide +kernel
theorem stp177 : ∀ r : Fin 16, RupLite.checks P (177*16+r.val)=true := by decide +kernel
theorem stp178 : ∀ r : Fin 16, RupLite.checks P (178*16+r.val)=true := by decide +kernel
theorem stp179 : ∀ r : Fin 16, RupLite.checks P (179*16+r.val)=true := by decide +kernel
theorem stp180 : ∀ r : Fin 16, RupLite.checks P (180*16+r.val)=true := by decide +kernel
theorem stp181 : ∀ r : Fin 16, RupLite.checks P (181*16+r.val)=true := by decide +kernel
theorem stp182 : ∀ r : Fin 16, RupLite.checks P (182*16+r.val)=true := by decide +kernel
theorem stp183 : ∀ r : Fin 16, RupLite.checks P (183*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R2
