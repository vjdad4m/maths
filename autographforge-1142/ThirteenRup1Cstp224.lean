import ThirteenRup1Data

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp224 : ∀ r : Fin 16, RupLite.checks P (224*16+r.val)=true := by decide +kernel
theorem stp225 : ∀ r : Fin 16, RupLite.checks P (225*16+r.val)=true := by decide +kernel
theorem stp226 : ∀ r : Fin 16, RupLite.checks P (226*16+r.val)=true := by decide +kernel
theorem stp227 : ∀ r : Fin 16, RupLite.checks P (227*16+r.val)=true := by decide +kernel
theorem stp228 : ∀ r : Fin 16, RupLite.checks P (228*16+r.val)=true := by decide +kernel
theorem stp229 : ∀ r : Fin 16, RupLite.checks P (229*16+r.val)=true := by decide +kernel
theorem stp230 : ∀ r : Fin 16, RupLite.checks P (230*16+r.val)=true := by decide +kernel
theorem stp231 : ∀ r : Fin 16, RupLite.checks P (231*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R1
