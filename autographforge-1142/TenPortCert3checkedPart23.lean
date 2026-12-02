import TenPortCert3Data

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked184 : ∀ r : Fin 16, RupLite.checks P (2944+r.val)=true := by decide +kernel
theorem checked185 : ∀ r : Fin 16, RupLite.checks P (2960+r.val)=true := by decide +kernel
theorem checked186 : ∀ r : Fin 16, RupLite.checks P (2976+r.val)=true := by decide +kernel
theorem checked187 : ∀ r : Fin 16, RupLite.checks P (2992+r.val)=true := by decide +kernel
theorem checked188 : ∀ r : Fin 16, RupLite.checks P (3008+r.val)=true := by decide +kernel
theorem checked189 : ∀ r : Fin 16, RupLite.checks P (3024+r.val)=true := by decide +kernel
theorem checked190 : ∀ r : Fin 16, RupLite.checks P (3040+r.val)=true := by decide +kernel
theorem checked191 : ∀ r : Fin 16, RupLite.checks P (3056+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert3
