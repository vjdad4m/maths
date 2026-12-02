import ThirteenRup1Data

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp144 : ∀ r : Fin 16, RupLite.checks P (144*16+r.val)=true := by decide +kernel
theorem stp145 : ∀ r : Fin 16, RupLite.checks P (145*16+r.val)=true := by decide +kernel
theorem stp146 : ∀ r : Fin 16, RupLite.checks P (146*16+r.val)=true := by decide +kernel
theorem stp147 : ∀ r : Fin 16, RupLite.checks P (147*16+r.val)=true := by decide +kernel
theorem stp148 : ∀ r : Fin 16, RupLite.checks P (148*16+r.val)=true := by decide +kernel
theorem stp149 : ∀ r : Fin 16, RupLite.checks P (149*16+r.val)=true := by decide +kernel
theorem stp150 : ∀ r : Fin 16, RupLite.checks P (150*16+r.val)=true := by decide +kernel
theorem stp151 : ∀ r : Fin 16, RupLite.checks P (151*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R1
