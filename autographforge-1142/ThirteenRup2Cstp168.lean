import ThirteenRup2Data

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp168 : ∀ r : Fin 16, RupLite.checks P (168*16+r.val)=true := by decide +kernel
theorem stp169 : ∀ r : Fin 16, RupLite.checks P (169*16+r.val)=true := by decide +kernel
theorem stp170 : ∀ r : Fin 16, RupLite.checks P (170*16+r.val)=true := by decide +kernel
theorem stp171 : ∀ r : Fin 16, RupLite.checks P (171*16+r.val)=true := by decide +kernel
theorem stp172 : ∀ r : Fin 16, RupLite.checks P (172*16+r.val)=true := by decide +kernel
theorem stp173 : ∀ r : Fin 16, RupLite.checks P (173*16+r.val)=true := by decide +kernel
theorem stp174 : ∀ r : Fin 16, RupLite.checks P (174*16+r.val)=true := by decide +kernel
theorem stp175 : ∀ r : Fin 16, RupLite.checks P (175*16+r.val)=true := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R2
