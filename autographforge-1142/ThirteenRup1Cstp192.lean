import ThirteenRup1Data

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp192 : ∀ r : Fin 16, RupLite.checks P (192*16+r.val)=true := by decide +kernel
theorem stp193 : ∀ r : Fin 16, RupLite.checks P (193*16+r.val)=true := by decide +kernel
theorem stp194 : ∀ r : Fin 16, RupLite.checks P (194*16+r.val)=true := by decide +kernel
theorem stp195 : ∀ r : Fin 16, RupLite.checks P (195*16+r.val)=true := by decide +kernel
theorem stp196 : ∀ r : Fin 16, RupLite.checks P (196*16+r.val)=true := by decide +kernel
theorem stp197 : ∀ r : Fin 16, RupLite.checks P (197*16+r.val)=true := by decide +kernel
theorem stp198 : ∀ r : Fin 16, RupLite.checks P (198*16+r.val)=true := by decide +kernel
theorem stp199 : ∀ r : Fin 16, RupLite.checks P (199*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R1
