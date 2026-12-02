import TenPortCert2Data

namespace CubicAttachment.TenTwoExit.Cert2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked40 : ∀ r : Fin 16, RupLite.checks P (640+r.val)=true := by decide +kernel
theorem checked41 : ∀ r : Fin 16, RupLite.checks P (656+r.val)=true := by decide +kernel
theorem checked42 : ∀ r : Fin 16, RupLite.checks P (672+r.val)=true := by decide +kernel
theorem checked43 : ∀ r : Fin 11, RupLite.checks P (688+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert2
