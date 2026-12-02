import TenPortCert3Data

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked168 : ∀ r : Fin 16, RupLite.checks P (2688+r.val)=true := by decide +kernel
theorem checked169 : ∀ r : Fin 16, RupLite.checks P (2704+r.val)=true := by decide +kernel
theorem checked170 : ∀ r : Fin 16, RupLite.checks P (2720+r.val)=true := by decide +kernel
theorem checked171 : ∀ r : Fin 16, RupLite.checks P (2736+r.val)=true := by decide +kernel
theorem checked172 : ∀ r : Fin 16, RupLite.checks P (2752+r.val)=true := by decide +kernel
theorem checked173 : ∀ r : Fin 16, RupLite.checks P (2768+r.val)=true := by decide +kernel
theorem checked174 : ∀ r : Fin 16, RupLite.checks P (2784+r.val)=true := by decide +kernel
theorem checked175 : ∀ r : Fin 16, RupLite.checks P (2800+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert3
