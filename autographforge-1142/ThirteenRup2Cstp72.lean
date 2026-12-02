import ThirteenRup2Data

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp72 : ∀ r : Fin 16, RupLite.checks P (72*16+r.val)=true := by decide +kernel
theorem stp73 : ∀ r : Fin 16, RupLite.checks P (73*16+r.val)=true := by decide +kernel
theorem stp74 : ∀ r : Fin 16, RupLite.checks P (74*16+r.val)=true := by decide +kernel
theorem stp75 : ∀ r : Fin 16, RupLite.checks P (75*16+r.val)=true := by decide +kernel
theorem stp76 : ∀ r : Fin 16, RupLite.checks P (76*16+r.val)=true := by decide +kernel
theorem stp77 : ∀ r : Fin 16, RupLite.checks P (77*16+r.val)=true := by decide +kernel
theorem stp78 : ∀ r : Fin 16, RupLite.checks P (78*16+r.val)=true := by decide +kernel
theorem stp79 : ∀ r : Fin 16, RupLite.checks P (79*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R2
