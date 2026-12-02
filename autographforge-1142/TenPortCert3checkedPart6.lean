import TenPortCert3Data

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked48 : ∀ r : Fin 16, RupLite.checks P (768+r.val)=true := by decide +kernel
theorem checked49 : ∀ r : Fin 16, RupLite.checks P (784+r.val)=true := by decide +kernel
theorem checked50 : ∀ r : Fin 16, RupLite.checks P (800+r.val)=true := by decide +kernel
theorem checked51 : ∀ r : Fin 16, RupLite.checks P (816+r.val)=true := by decide +kernel
theorem checked52 : ∀ r : Fin 16, RupLite.checks P (832+r.val)=true := by decide +kernel
theorem checked53 : ∀ r : Fin 16, RupLite.checks P (848+r.val)=true := by decide +kernel
theorem checked54 : ∀ r : Fin 16, RupLite.checks P (864+r.val)=true := by decide +kernel
theorem checked55 : ∀ r : Fin 16, RupLite.checks P (880+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert3
