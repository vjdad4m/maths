import TenPortCert3Data

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked200 : ∀ r : Fin 16, RupLite.checks P (3200+r.val)=true := by decide +kernel
theorem checked201 : ∀ r : Fin 8, RupLite.checks P (3216+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert3
