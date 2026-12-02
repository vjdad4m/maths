import TenPortCert0Data

namespace CubicAttachment.TenTwoExit.Cert0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked24 : ∀ r : Fin 16, RupLite.checks P (384+r.val)=true := by decide +kernel
theorem checked25 : ∀ r : Fin 16, RupLite.checks P (400+r.val)=true := by decide +kernel
theorem checked26 : ∀ r : Fin 16, RupLite.checks P (416+r.val)=true := by decide +kernel
theorem checked27 : ∀ r : Fin 16, RupLite.checks P (432+r.val)=true := by decide +kernel
theorem checked28 : ∀ r : Fin 16, RupLite.checks P (448+r.val)=true := by decide +kernel
theorem checked29 : ∀ r : Fin 16, RupLite.checks P (464+r.val)=true := by decide +kernel
theorem checked30 : ∀ r : Fin 16, RupLite.checks P (480+r.val)=true := by decide +kernel
theorem checked31 : ∀ r : Fin 16, RupLite.checks P (496+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert0
