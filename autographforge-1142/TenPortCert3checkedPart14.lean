import TenPortCert3Data

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked112 : ∀ r : Fin 16, RupLite.checks P (1792+r.val)=true := by decide +kernel
theorem checked113 : ∀ r : Fin 16, RupLite.checks P (1808+r.val)=true := by decide +kernel
theorem checked114 : ∀ r : Fin 16, RupLite.checks P (1824+r.val)=true := by decide +kernel
theorem checked115 : ∀ r : Fin 16, RupLite.checks P (1840+r.val)=true := by decide +kernel
theorem checked116 : ∀ r : Fin 16, RupLite.checks P (1856+r.val)=true := by decide +kernel
theorem checked117 : ∀ r : Fin 16, RupLite.checks P (1872+r.val)=true := by decide +kernel
theorem checked118 : ∀ r : Fin 16, RupLite.checks P (1888+r.val)=true := by decide +kernel
theorem checked119 : ∀ r : Fin 16, RupLite.checks P (1904+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert3
