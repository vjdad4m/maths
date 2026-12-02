import TenPortCert3Data

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked144 : ∀ r : Fin 16, RupLite.checks P (2304+r.val)=true := by decide +kernel
theorem checked145 : ∀ r : Fin 16, RupLite.checks P (2320+r.val)=true := by decide +kernel
theorem checked146 : ∀ r : Fin 16, RupLite.checks P (2336+r.val)=true := by decide +kernel
theorem checked147 : ∀ r : Fin 16, RupLite.checks P (2352+r.val)=true := by decide +kernel
theorem checked148 : ∀ r : Fin 16, RupLite.checks P (2368+r.val)=true := by decide +kernel
theorem checked149 : ∀ r : Fin 16, RupLite.checks P (2384+r.val)=true := by decide +kernel
theorem checked150 : ∀ r : Fin 16, RupLite.checks P (2400+r.val)=true := by decide +kernel
theorem checked151 : ∀ r : Fin 16, RupLite.checks P (2416+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert3
