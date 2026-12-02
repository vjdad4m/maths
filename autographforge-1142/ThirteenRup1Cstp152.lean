import ThirteenRup1Data

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp152 : ∀ r : Fin 16, RupLite.checks P (152*16+r.val)=true := by decide +kernel
theorem stp153 : ∀ r : Fin 16, RupLite.checks P (153*16+r.val)=true := by decide +kernel
theorem stp154 : ∀ r : Fin 16, RupLite.checks P (154*16+r.val)=true := by decide +kernel
theorem stp155 : ∀ r : Fin 16, RupLite.checks P (155*16+r.val)=true := by decide +kernel
theorem stp156 : ∀ r : Fin 16, RupLite.checks P (156*16+r.val)=true := by decide +kernel
theorem stp157 : ∀ r : Fin 16, RupLite.checks P (157*16+r.val)=true := by decide +kernel
theorem stp158 : ∀ r : Fin 16, RupLite.checks P (158*16+r.val)=true := by decide +kernel
theorem stp159 : ∀ r : Fin 16, RupLite.checks P (159*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R1
