import TenPortCert3Data

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked96 : ∀ r : Fin 16, RupLite.checks P (1536+r.val)=true := by decide +kernel
theorem checked97 : ∀ r : Fin 16, RupLite.checks P (1552+r.val)=true := by decide +kernel
theorem checked98 : ∀ r : Fin 16, RupLite.checks P (1568+r.val)=true := by decide +kernel
theorem checked99 : ∀ r : Fin 16, RupLite.checks P (1584+r.val)=true := by decide +kernel
theorem checked100 : ∀ r : Fin 16, RupLite.checks P (1600+r.val)=true := by decide +kernel
theorem checked101 : ∀ r : Fin 16, RupLite.checks P (1616+r.val)=true := by decide +kernel
theorem checked102 : ∀ r : Fin 16, RupLite.checks P (1632+r.val)=true := by decide +kernel
theorem checked103 : ∀ r : Fin 16, RupLite.checks P (1648+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert3
