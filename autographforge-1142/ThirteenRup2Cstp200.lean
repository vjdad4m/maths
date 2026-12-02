import ThirteenRup2Data

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp200 : ∀ r : Fin 16, RupLite.checks P (200*16+r.val)=true := by decide +kernel
theorem stp201 : ∀ r : Fin 16, RupLite.checks P (201*16+r.val)=true := by decide +kernel
theorem stp202 : ∀ r : Fin 16, RupLite.checks P (202*16+r.val)=true := by decide +kernel
theorem stp203 : ∀ r : Fin 16, RupLite.checks P (203*16+r.val)=true := by decide +kernel
theorem stp204 : ∀ r : Fin 16, RupLite.checks P (204*16+r.val)=true := by decide +kernel
theorem stp205 : ∀ r : Fin 16, RupLite.checks P (205*16+r.val)=true := by decide +kernel
theorem stp206 : ∀ r : Fin 16, RupLite.checks P (206*16+r.val)=true := by decide +kernel
theorem stp207 : ∀ r : Fin 16, RupLite.checks P (207*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R2
