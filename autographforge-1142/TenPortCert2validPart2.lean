import TenPortCert2Data

namespace CubicAttachment.TenTwoExit.Cert2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem valid16 : ∀ r : Fin 16, (input (256+r.val)).Valid 2 := by decide +kernel
theorem valid17 : ∀ r : Fin 10, (input (272+r.val)).Valid 2 := by decide +kernel

end CubicAttachment.TenTwoExit.Cert2
