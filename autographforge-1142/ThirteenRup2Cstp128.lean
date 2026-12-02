import ThirteenRup2Data

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp128 : ∀ r : Fin 16, RupLite.checks P (128*16+r.val)=true := by decide +kernel
theorem stp129 : ∀ r : Fin 16, RupLite.checks P (129*16+r.val)=true := by decide +kernel
theorem stp130 : ∀ r : Fin 16, RupLite.checks P (130*16+r.val)=true := by decide +kernel
theorem stp131 : ∀ r : Fin 16, RupLite.checks P (131*16+r.val)=true := by decide +kernel
theorem stp132 : ∀ r : Fin 16, RupLite.checks P (132*16+r.val)=true := by decide +kernel
theorem stp133 : ∀ r : Fin 16, RupLite.checks P (133*16+r.val)=true := by decide +kernel
theorem stp134 : ∀ r : Fin 16, RupLite.checks P (134*16+r.val)=true := by decide +kernel
theorem stp135 : ∀ r : Fin 16, RupLite.checks P (135*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R2
