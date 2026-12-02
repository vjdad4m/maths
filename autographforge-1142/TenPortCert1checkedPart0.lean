import TenPortCert1Data

namespace CubicAttachment.TenTwoExit.Cert1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked0 : ∀ r : Fin 16, RupLite.checks P (0+r.val)=true := by decide +kernel
theorem checked1 : ∀ r : Fin 16, RupLite.checks P (16+r.val)=true := by decide +kernel
theorem checked2 : ∀ r : Fin 16, RupLite.checks P (32+r.val)=true := by decide +kernel
theorem checked3 : ∀ r : Fin 16, RupLite.checks P (48+r.val)=true := by decide +kernel
theorem checked4 : ∀ r : Fin 16, RupLite.checks P (64+r.val)=true := by decide +kernel
theorem checked5 : ∀ r : Fin 16, RupLite.checks P (80+r.val)=true := by decide +kernel
theorem checked6 : ∀ r : Fin 16, RupLite.checks P (96+r.val)=true := by decide +kernel
theorem checked7 : ∀ r : Fin 16, RupLite.checks P (112+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert1
