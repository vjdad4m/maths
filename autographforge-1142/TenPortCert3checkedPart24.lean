import TenPortCert3Data

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked192 : ∀ r : Fin 16, RupLite.checks P (3072+r.val)=true := by decide +kernel
theorem checked193 : ∀ r : Fin 16, RupLite.checks P (3088+r.val)=true := by decide +kernel
theorem checked194 : ∀ r : Fin 16, RupLite.checks P (3104+r.val)=true := by decide +kernel
theorem checked195 : ∀ r : Fin 16, RupLite.checks P (3120+r.val)=true := by decide +kernel
theorem checked196 : ∀ r : Fin 16, RupLite.checks P (3136+r.val)=true := by decide +kernel
theorem checked197 : ∀ r : Fin 16, RupLite.checks P (3152+r.val)=true := by decide +kernel
theorem checked198 : ∀ r : Fin 16, RupLite.checks P (3168+r.val)=true := by decide +kernel
theorem checked199 : ∀ r : Fin 16, RupLite.checks P (3184+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert3
