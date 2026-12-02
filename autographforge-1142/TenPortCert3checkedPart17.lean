import TenPortCert3Data

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked136 : ∀ r : Fin 16, RupLite.checks P (2176+r.val)=true := by decide +kernel
theorem checked137 : ∀ r : Fin 16, RupLite.checks P (2192+r.val)=true := by decide +kernel
theorem checked138 : ∀ r : Fin 16, RupLite.checks P (2208+r.val)=true := by decide +kernel
theorem checked139 : ∀ r : Fin 16, RupLite.checks P (2224+r.val)=true := by decide +kernel
theorem checked140 : ∀ r : Fin 16, RupLite.checks P (2240+r.val)=true := by decide +kernel
theorem checked141 : ∀ r : Fin 16, RupLite.checks P (2256+r.val)=true := by decide +kernel
theorem checked142 : ∀ r : Fin 16, RupLite.checks P (2272+r.val)=true := by decide +kernel
theorem checked143 : ∀ r : Fin 16, RupLite.checks P (2288+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert3
