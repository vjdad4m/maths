import ThirteenRup1Data

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp0 : ∀ r : Fin 16, RupLite.checks P (0*16+r.val)=true := by decide +kernel
theorem stp1 : ∀ r : Fin 16, RupLite.checks P (1*16+r.val)=true := by decide +kernel
theorem stp2 : ∀ r : Fin 16, RupLite.checks P (2*16+r.val)=true := by decide +kernel
theorem stp3 : ∀ r : Fin 16, RupLite.checks P (3*16+r.val)=true := by decide +kernel
theorem stp4 : ∀ r : Fin 16, RupLite.checks P (4*16+r.val)=true := by decide +kernel
theorem stp5 : ∀ r : Fin 16, RupLite.checks P (5*16+r.val)=true := by decide +kernel
theorem stp6 : ∀ r : Fin 16, RupLite.checks P (6*16+r.val)=true := by decide +kernel
theorem stp7 : ∀ r : Fin 16, RupLite.checks P (7*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R1
