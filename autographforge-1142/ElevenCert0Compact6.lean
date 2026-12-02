import ElevenCert0CompactData

namespace CubicAttachment.ElevenPort.Cert0Split
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option linter.unusedSimpArgs false

theorem steps54 : ∀ i : Fin 16,RupLite.checks P (864+i.val)=true := by decide +kernel
theorem steps55 : ∀ i : Fin 16,RupLite.checks P (880+i.val)=true := by decide +kernel
theorem steps56 : ∀ i : Fin 16,RupLite.checks P (896+i.val)=true := by decide +kernel
theorem steps57 : ∀ i : Fin 16,RupLite.checks P (912+i.val)=true := by decide +kernel
theorem steps58 : ∀ i : Fin 16,RupLite.checks P (928+i.val)=true := by decide +kernel
theorem steps59 : ∀ i : Fin 16,RupLite.checks P (944+i.val)=true := by decide +kernel
theorem steps60 : ∀ i : Fin 16,RupLite.checks P (960+i.val)=true := by decide +kernel
theorem steps61 : ∀ i : Fin 16,RupLite.checks P (976+i.val)=true := by decide +kernel
theorem steps62 : ∀ i : Fin 16,RupLite.checks P (992+i.val)=true := by decide +kernel
theorem steps63 : ∀ i : Fin 16,RupLite.checks P (1008+i.val)=true := by decide +kernel
theorem steps64 : ∀ i : Fin 16,RupLite.checks P (1024+i.val)=true := by decide +kernel
theorem steps65 : ∀ i : Fin 16,RupLite.checks P (1040+i.val)=true := by decide +kernel
theorem steps66 : ∀ i : Fin 14,RupLite.checks P (1056+i.val)=true := by decide +kernel

end CubicAttachment.ElevenPort.Cert0Split
