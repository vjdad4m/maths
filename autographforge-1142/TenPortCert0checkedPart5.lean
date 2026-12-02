import TenPortCert0Data

namespace CubicAttachment.TenTwoExit.Cert0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked40 : ∀ r : Fin 16, RupLite.checks P (640+r.val)=true := by decide +kernel
theorem checked41 : ∀ r : Fin 9, RupLite.checks P (656+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert0
