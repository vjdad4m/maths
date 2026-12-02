import TenPortCert3Data

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked64 : ∀ r : Fin 16, RupLite.checks P (1024+r.val)=true := by decide +kernel
theorem checked65 : ∀ r : Fin 16, RupLite.checks P (1040+r.val)=true := by decide +kernel
theorem checked66 : ∀ r : Fin 16, RupLite.checks P (1056+r.val)=true := by decide +kernel
theorem checked67 : ∀ r : Fin 16, RupLite.checks P (1072+r.val)=true := by decide +kernel
theorem checked68 : ∀ r : Fin 16, RupLite.checks P (1088+r.val)=true := by decide +kernel
theorem checked69 : ∀ r : Fin 16, RupLite.checks P (1104+r.val)=true := by decide +kernel
theorem checked70 : ∀ r : Fin 16, RupLite.checks P (1120+r.val)=true := by decide +kernel
theorem checked71 : ∀ r : Fin 16, RupLite.checks P (1136+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert3
