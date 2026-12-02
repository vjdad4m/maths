import TenPortCert3Data

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checked152 : ∀ r : Fin 16, RupLite.checks P (2432+r.val)=true := by decide +kernel
theorem checked153 : ∀ r : Fin 16, RupLite.checks P (2448+r.val)=true := by decide +kernel
theorem checked154 : ∀ r : Fin 16, RupLite.checks P (2464+r.val)=true := by decide +kernel
theorem checked155 : ∀ r : Fin 16, RupLite.checks P (2480+r.val)=true := by decide +kernel
theorem checked156 : ∀ r : Fin 16, RupLite.checks P (2496+r.val)=true := by decide +kernel
theorem checked157 : ∀ r : Fin 16, RupLite.checks P (2512+r.val)=true := by decide +kernel
theorem checked158 : ∀ r : Fin 16, RupLite.checks P (2528+r.val)=true := by decide +kernel
theorem checked159 : ∀ r : Fin 16, RupLite.checks P (2544+r.val)=true := by decide +kernel

end CubicAttachment.TenTwoExit.Cert3
