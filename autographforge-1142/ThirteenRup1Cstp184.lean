import ThirteenRup1Data

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp184 : ∀ r : Fin 16, RupLite.checks P (184*16+r.val)=true := by decide +kernel
theorem stp185 : ∀ r : Fin 16, RupLite.checks P (185*16+r.val)=true := by decide +kernel
theorem stp186 : ∀ r : Fin 16, RupLite.checks P (186*16+r.val)=true := by decide +kernel
theorem stp187 : ∀ r : Fin 16, RupLite.checks P (187*16+r.val)=true := by decide +kernel
theorem stp188 : ∀ r : Fin 16, RupLite.checks P (188*16+r.val)=true := by decide +kernel
theorem stp189 : ∀ r : Fin 16, RupLite.checks P (189*16+r.val)=true := by decide +kernel
theorem stp190 : ∀ r : Fin 16, RupLite.checks P (190*16+r.val)=true := by decide +kernel
theorem stp191 : ∀ r : Fin 16, RupLite.checks P (191*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R1
