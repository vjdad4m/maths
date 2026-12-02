import TenPortCert3Data

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked56 : ∀ r : Fin 16, RupLite.checks P (896+r.val)=true := by decide +kernel
theorem checked57 : ∀ r : Fin 16, RupLite.checks P (912+r.val)=true := by decide +kernel
theorem checked58 : ∀ r : Fin 16, RupLite.checks P (928+r.val)=true := by decide +kernel
theorem checked59 : ∀ r : Fin 16, RupLite.checks P (944+r.val)=true := by decide +kernel
theorem checked60 : ∀ r : Fin 16, RupLite.checks P (960+r.val)=true := by decide +kernel
theorem checked61 : ∀ r : Fin 16, RupLite.checks P (976+r.val)=true := by decide +kernel
theorem checked62 : ∀ r : Fin 16, RupLite.checks P (992+r.val)=true := by decide +kernel
theorem checked63 : ∀ r : Fin 16, RupLite.checks P (1008+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert3
