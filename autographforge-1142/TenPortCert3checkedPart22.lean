import TenPortCert3Data

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked176 : ∀ r : Fin 16, RupLite.checks P (2816+r.val)=true := by decide +kernel
theorem checked177 : ∀ r : Fin 16, RupLite.checks P (2832+r.val)=true := by decide +kernel
theorem checked178 : ∀ r : Fin 16, RupLite.checks P (2848+r.val)=true := by decide +kernel
theorem checked179 : ∀ r : Fin 16, RupLite.checks P (2864+r.val)=true := by decide +kernel
theorem checked180 : ∀ r : Fin 16, RupLite.checks P (2880+r.val)=true := by decide +kernel
theorem checked181 : ∀ r : Fin 16, RupLite.checks P (2896+r.val)=true := by decide +kernel
theorem checked182 : ∀ r : Fin 16, RupLite.checks P (2912+r.val)=true := by decide +kernel
theorem checked183 : ∀ r : Fin 16, RupLite.checks P (2928+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert3
