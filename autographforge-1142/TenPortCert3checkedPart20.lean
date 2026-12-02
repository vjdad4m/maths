import TenPortCert3Data

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked160 : ∀ r : Fin 16, RupLite.checks P (2560+r.val)=true := by decide +kernel
theorem checked161 : ∀ r : Fin 16, RupLite.checks P (2576+r.val)=true := by decide +kernel
theorem checked162 : ∀ r : Fin 16, RupLite.checks P (2592+r.val)=true := by decide +kernel
theorem checked163 : ∀ r : Fin 16, RupLite.checks P (2608+r.val)=true := by decide +kernel
theorem checked164 : ∀ r : Fin 16, RupLite.checks P (2624+r.val)=true := by decide +kernel
theorem checked165 : ∀ r : Fin 16, RupLite.checks P (2640+r.val)=true := by decide +kernel
theorem checked166 : ∀ r : Fin 16, RupLite.checks P (2656+r.val)=true := by decide +kernel
theorem checked167 : ∀ r : Fin 16, RupLite.checks P (2672+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert3
