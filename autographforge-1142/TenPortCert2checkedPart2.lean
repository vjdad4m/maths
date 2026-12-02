import TenPortCert2Data

namespace CubicAttachment.TenTwoExit.Cert2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked16 : ∀ r : Fin 16, RupLite.checks P (256+r.val)=true := by decide +kernel
theorem checked17 : ∀ r : Fin 16, RupLite.checks P (272+r.val)=true := by decide +kernel
theorem checked18 : ∀ r : Fin 16, RupLite.checks P (288+r.val)=true := by decide +kernel
theorem checked19 : ∀ r : Fin 16, RupLite.checks P (304+r.val)=true := by decide +kernel
theorem checked20 : ∀ r : Fin 16, RupLite.checks P (320+r.val)=true := by decide +kernel
theorem checked21 : ∀ r : Fin 16, RupLite.checks P (336+r.val)=true := by decide +kernel
theorem checked22 : ∀ r : Fin 16, RupLite.checks P (352+r.val)=true := by decide +kernel
theorem checked23 : ∀ r : Fin 16, RupLite.checks P (368+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert2
