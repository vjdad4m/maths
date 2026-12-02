import TenPortCert3Data

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked104 : ∀ r : Fin 16, RupLite.checks P (1664+r.val)=true := by decide +kernel
theorem checked105 : ∀ r : Fin 16, RupLite.checks P (1680+r.val)=true := by decide +kernel
theorem checked106 : ∀ r : Fin 16, RupLite.checks P (1696+r.val)=true := by decide +kernel
theorem checked107 : ∀ r : Fin 16, RupLite.checks P (1712+r.val)=true := by decide +kernel
theorem checked108 : ∀ r : Fin 16, RupLite.checks P (1728+r.val)=true := by decide +kernel
theorem checked109 : ∀ r : Fin 16, RupLite.checks P (1744+r.val)=true := by decide +kernel
theorem checked110 : ∀ r : Fin 16, RupLite.checks P (1760+r.val)=true := by decide +kernel
theorem checked111 : ∀ r : Fin 16, RupLite.checks P (1776+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert3
