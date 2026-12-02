import TenPortCert3Data

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked8 : ∀ r : Fin 16, RupLite.checks P (128+r.val)=true := by decide +kernel
theorem checked9 : ∀ r : Fin 16, RupLite.checks P (144+r.val)=true := by decide +kernel
theorem checked10 : ∀ r : Fin 16, RupLite.checks P (160+r.val)=true := by decide +kernel
theorem checked11 : ∀ r : Fin 16, RupLite.checks P (176+r.val)=true := by decide +kernel
theorem checked12 : ∀ r : Fin 16, RupLite.checks P (192+r.val)=true := by decide +kernel
theorem checked13 : ∀ r : Fin 16, RupLite.checks P (208+r.val)=true := by decide +kernel
theorem checked14 : ∀ r : Fin 16, RupLite.checks P (224+r.val)=true := by decide +kernel
theorem checked15 : ∀ r : Fin 16, RupLite.checks P (240+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert3
