import TenPortCert3Data

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked128 : ∀ r : Fin 16, RupLite.checks P (2048+r.val)=true := by decide +kernel
theorem checked129 : ∀ r : Fin 16, RupLite.checks P (2064+r.val)=true := by decide +kernel
theorem checked130 : ∀ r : Fin 16, RupLite.checks P (2080+r.val)=true := by decide +kernel
theorem checked131 : ∀ r : Fin 16, RupLite.checks P (2096+r.val)=true := by decide +kernel
theorem checked132 : ∀ r : Fin 16, RupLite.checks P (2112+r.val)=true := by decide +kernel
theorem checked133 : ∀ r : Fin 16, RupLite.checks P (2128+r.val)=true := by decide +kernel
theorem checked134 : ∀ r : Fin 16, RupLite.checks P (2144+r.val)=true := by decide +kernel
theorem checked135 : ∀ r : Fin 16, RupLite.checks P (2160+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert3
