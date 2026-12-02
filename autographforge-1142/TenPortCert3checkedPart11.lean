import TenPortCert3Data

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked88 : ∀ r : Fin 16, RupLite.checks P (1408+r.val)=true := by decide +kernel
theorem checked89 : ∀ r : Fin 16, RupLite.checks P (1424+r.val)=true := by decide +kernel
theorem checked90 : ∀ r : Fin 16, RupLite.checks P (1440+r.val)=true := by decide +kernel
theorem checked91 : ∀ r : Fin 16, RupLite.checks P (1456+r.val)=true := by decide +kernel
theorem checked92 : ∀ r : Fin 16, RupLite.checks P (1472+r.val)=true := by decide +kernel
theorem checked93 : ∀ r : Fin 16, RupLite.checks P (1488+r.val)=true := by decide +kernel
theorem checked94 : ∀ r : Fin 16, RupLite.checks P (1504+r.val)=true := by decide +kernel
theorem checked95 : ∀ r : Fin 16, RupLite.checks P (1520+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert3
