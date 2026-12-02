import TenPortCert3Data

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked72 : ∀ r : Fin 16, RupLite.checks P (1152+r.val)=true := by decide +kernel
theorem checked73 : ∀ r : Fin 16, RupLite.checks P (1168+r.val)=true := by decide +kernel
theorem checked74 : ∀ r : Fin 16, RupLite.checks P (1184+r.val)=true := by decide +kernel
theorem checked75 : ∀ r : Fin 16, RupLite.checks P (1200+r.val)=true := by decide +kernel
theorem checked76 : ∀ r : Fin 16, RupLite.checks P (1216+r.val)=true := by decide +kernel
theorem checked77 : ∀ r : Fin 16, RupLite.checks P (1232+r.val)=true := by decide +kernel
theorem checked78 : ∀ r : Fin 16, RupLite.checks P (1248+r.val)=true := by decide +kernel
theorem checked79 : ∀ r : Fin 16, RupLite.checks P (1264+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert3
