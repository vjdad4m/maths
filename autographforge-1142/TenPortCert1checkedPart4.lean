import TenPortCert1Data

namespace CubicAttachment.TenTwoExit.Cert1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked32 : ∀ r : Fin 16, RupLite.checks P (512+r.val)=true := by decide +kernel
theorem checked33 : ∀ r : Fin 16, RupLite.checks P (528+r.val)=true := by decide +kernel
theorem checked34 : ∀ r : Fin 16, RupLite.checks P (544+r.val)=true := by decide +kernel
theorem checked35 : ∀ r : Fin 16, RupLite.checks P (560+r.val)=true := by decide +kernel
theorem checked36 : ∀ r : Fin 16, RupLite.checks P (576+r.val)=true := by decide +kernel
theorem checked37 : ∀ r : Fin 16, RupLite.checks P (592+r.val)=true := by decide +kernel
theorem checked38 : ∀ r : Fin 16, RupLite.checks P (608+r.val)=true := by decide +kernel
theorem checked39 : ∀ r : Fin 16, RupLite.checks P (624+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert1
