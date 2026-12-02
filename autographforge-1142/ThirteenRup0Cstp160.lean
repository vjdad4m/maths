import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp160 : ∀ r : Fin 16, RupLite.checks P (160*16+r.val)=true := by decide +kernel
theorem stp161 : ∀ r : Fin 16, RupLite.checks P (161*16+r.val)=true := by decide +kernel
theorem stp162 : ∀ r : Fin 16, RupLite.checks P (162*16+r.val)=true := by decide +kernel
theorem stp163 : ∀ r : Fin 16, RupLite.checks P (163*16+r.val)=true := by decide +kernel
theorem stp164 : ∀ r : Fin 16, RupLite.checks P (164*16+r.val)=true := by decide +kernel
theorem stp165 : ∀ r : Fin 16, RupLite.checks P (165*16+r.val)=true := by decide +kernel
theorem stp166 : ∀ r : Fin 16, RupLite.checks P (166*16+r.val)=true := by decide +kernel
theorem stp167 : ∀ r : Fin 16, RupLite.checks P (167*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R0
