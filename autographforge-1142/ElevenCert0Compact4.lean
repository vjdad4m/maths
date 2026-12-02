import ElevenCert0CompactData

namespace CubicAttachment.ElevenPort.Cert0Split
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option linter.unusedSimpArgs false

theorem steps20 : ∀ i : Fin 16,RupLite.checks P (320+i.val)=true := by decide +kernel
theorem steps21 : ∀ i : Fin 16,RupLite.checks P (336+i.val)=true := by decide +kernel
theorem steps22 : ∀ i : Fin 16,RupLite.checks P (352+i.val)=true := by decide +kernel
theorem steps23 : ∀ i : Fin 16,RupLite.checks P (368+i.val)=true := by decide +kernel
theorem steps24 : ∀ i : Fin 16,RupLite.checks P (384+i.val)=true := by decide +kernel
theorem steps25 : ∀ i : Fin 16,RupLite.checks P (400+i.val)=true := by decide +kernel
theorem steps26 : ∀ i : Fin 16,RupLite.checks P (416+i.val)=true := by decide +kernel
theorem steps27 : ∀ i : Fin 16,RupLite.checks P (432+i.val)=true := by decide +kernel
theorem steps28 : ∀ i : Fin 16,RupLite.checks P (448+i.val)=true := by decide +kernel
theorem steps29 : ∀ i : Fin 16,RupLite.checks P (464+i.val)=true := by decide +kernel
theorem steps30 : ∀ i : Fin 16,RupLite.checks P (480+i.val)=true := by decide +kernel
theorem steps31 : ∀ i : Fin 16,RupLite.checks P (496+i.val)=true := by decide +kernel
theorem steps32 : ∀ i : Fin 16,RupLite.checks P (512+i.val)=true := by decide +kernel
theorem steps33 : ∀ i : Fin 16,RupLite.checks P (528+i.val)=true := by decide +kernel
theorem steps34 : ∀ i : Fin 16,RupLite.checks P (544+i.val)=true := by decide +kernel
theorem steps35 : ∀ i : Fin 16,RupLite.checks P (560+i.val)=true := by decide +kernel
theorem steps36 : ∀ i : Fin 16,RupLite.checks P (576+i.val)=true := by decide +kernel

end CubicAttachment.ElevenPort.Cert0Split
