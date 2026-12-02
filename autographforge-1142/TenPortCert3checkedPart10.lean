import TenPortCert3Data

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked80 : ∀ r : Fin 16, RupLite.checks P (1280+r.val)=true := by decide +kernel
theorem checked81 : ∀ r : Fin 16, RupLite.checks P (1296+r.val)=true := by decide +kernel
theorem checked82 : ∀ r : Fin 16, RupLite.checks P (1312+r.val)=true := by decide +kernel
theorem checked83 : ∀ r : Fin 16, RupLite.checks P (1328+r.val)=true := by decide +kernel
theorem checked84 : ∀ r : Fin 16, RupLite.checks P (1344+r.val)=true := by decide +kernel
theorem checked85 : ∀ r : Fin 16, RupLite.checks P (1360+r.val)=true := by decide +kernel
theorem checked86 : ∀ r : Fin 16, RupLite.checks P (1376+r.val)=true := by decide +kernel
theorem checked87 : ∀ r : Fin 16, RupLite.checks P (1392+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert3
