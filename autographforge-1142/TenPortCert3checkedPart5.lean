import TenPortCert3Data

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked40 : ∀ r : Fin 16, RupLite.checks P (640+r.val)=true := by decide +kernel
theorem checked41 : ∀ r : Fin 16, RupLite.checks P (656+r.val)=true := by decide +kernel
theorem checked42 : ∀ r : Fin 16, RupLite.checks P (672+r.val)=true := by decide +kernel
theorem checked43 : ∀ r : Fin 16, RupLite.checks P (688+r.val)=true := by decide +kernel
theorem checked44 : ∀ r : Fin 16, RupLite.checks P (704+r.val)=true := by decide +kernel
theorem checked45 : ∀ r : Fin 16, RupLite.checks P (720+r.val)=true := by decide +kernel
theorem checked46 : ∀ r : Fin 16, RupLite.checks P (736+r.val)=true := by decide +kernel
theorem checked47 : ∀ r : Fin 16, RupLite.checks P (752+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert3
