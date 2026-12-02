import ThirteenRup2Data

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp64 : ∀ r : Fin 16, RupLite.checks P (64*16+r.val)=true := by decide +kernel
theorem stp65 : ∀ r : Fin 16, RupLite.checks P (65*16+r.val)=true := by decide +kernel
theorem stp66 : ∀ r : Fin 16, RupLite.checks P (66*16+r.val)=true := by decide +kernel
theorem stp67 : ∀ r : Fin 16, RupLite.checks P (67*16+r.val)=true := by decide +kernel
theorem stp68 : ∀ r : Fin 16, RupLite.checks P (68*16+r.val)=true := by decide +kernel
theorem stp69 : ∀ r : Fin 16, RupLite.checks P (69*16+r.val)=true := by decide +kernel
theorem stp70 : ∀ r : Fin 16, RupLite.checks P (70*16+r.val)=true := by decide +kernel
theorem stp71 : ∀ r : Fin 16, RupLite.checks P (71*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R2
