import TenPortCert1Data

namespace CubicAttachment.TenTwoExit.Cert1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked40 : ∀ r : Fin 16, RupLite.checks P (640+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert1
