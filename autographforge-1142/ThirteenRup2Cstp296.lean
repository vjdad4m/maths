import ThirteenRup2Data

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp296 : ∀ r : Fin 16, RupLite.checks P (296*16+r.val)=true := by decide +kernel
theorem stp297 : ∀ r : Fin 16, RupLite.checks P (297*16+r.val)=true := by decide +kernel
theorem stp298 : ∀ r : Fin 16, RupLite.checks P (298*16+r.val)=true := by decide +kernel
theorem stp299 : ∀ r : Fin 16, RupLite.checks P (299*16+r.val)=true := by decide +kernel
theorem stp300 : ∀ r : Fin 16, RupLite.checks P (300*16+r.val)=true := by decide +kernel
theorem stp301 : ∀ r : Fin 16, RupLite.checks P (301*16+r.val)=true := by decide +kernel
theorem stp302 : ∀ r : Fin 8, RupLite.checks P (302*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R2
