import ThirteenRup1Data

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp40 : ∀ r : Fin 16, RupLite.checks P (40*16+r.val)=true := by decide +kernel
theorem stp41 : ∀ r : Fin 16, RupLite.checks P (41*16+r.val)=true := by decide +kernel
theorem stp42 : ∀ r : Fin 16, RupLite.checks P (42*16+r.val)=true := by decide +kernel
theorem stp43 : ∀ r : Fin 16, RupLite.checks P (43*16+r.val)=true := by decide +kernel
theorem stp44 : ∀ r : Fin 16, RupLite.checks P (44*16+r.val)=true := by decide +kernel
theorem stp45 : ∀ r : Fin 16, RupLite.checks P (45*16+r.val)=true := by decide +kernel
theorem stp46 : ∀ r : Fin 16, RupLite.checks P (46*16+r.val)=true := by decide +kernel
theorem stp47 : ∀ r : Fin 16, RupLite.checks P (47*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R1
