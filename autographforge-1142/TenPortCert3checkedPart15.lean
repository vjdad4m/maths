import TenPortCert3Data

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked120 : ∀ r : Fin 16, RupLite.checks P (1920+r.val)=true := by decide +kernel
theorem checked121 : ∀ r : Fin 16, RupLite.checks P (1936+r.val)=true := by decide +kernel
theorem checked122 : ∀ r : Fin 16, RupLite.checks P (1952+r.val)=true := by decide +kernel
theorem checked123 : ∀ r : Fin 16, RupLite.checks P (1968+r.val)=true := by decide +kernel
theorem checked124 : ∀ r : Fin 16, RupLite.checks P (1984+r.val)=true := by decide +kernel
theorem checked125 : ∀ r : Fin 16, RupLite.checks P (2000+r.val)=true := by decide +kernel
theorem checked126 : ∀ r : Fin 16, RupLite.checks P (2016+r.val)=true := by decide +kernel
theorem checked127 : ∀ r : Fin 16, RupLite.checks P (2032+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert3
