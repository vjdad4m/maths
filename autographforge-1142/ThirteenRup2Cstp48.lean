import ThirteenRup2Data

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp48 : ∀ r : Fin 16, RupLite.checks P (48*16+r.val)=true := by decide +kernel
theorem stp49 : ∀ r : Fin 16, RupLite.checks P (49*16+r.val)=true := by decide +kernel
theorem stp50 : ∀ r : Fin 16, RupLite.checks P (50*16+r.val)=true := by decide +kernel
theorem stp51 : ∀ r : Fin 16, RupLite.checks P (51*16+r.val)=true := by decide +kernel
theorem stp52 : ∀ r : Fin 16, RupLite.checks P (52*16+r.val)=true := by decide +kernel
theorem stp53 : ∀ r : Fin 16, RupLite.checks P (53*16+r.val)=true := by decide +kernel
theorem stp54 : ∀ r : Fin 16, RupLite.checks P (54*16+r.val)=true := by decide +kernel
theorem stp55 : ∀ r : Fin 16, RupLite.checks P (55*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R2
