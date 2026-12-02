import ElevenCert0CompactData

namespace CubicAttachment.ElevenPort.Cert0Split
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option linter.unusedSimpArgs false

theorem steps3 : ∀ i : Fin 16,RupLite.checks P (48+i.val)=true := by decide +kernel
theorem steps4 : ∀ i : Fin 16,RupLite.checks P (64+i.val)=true := by decide +kernel
theorem steps5 : ∀ i : Fin 16,RupLite.checks P (80+i.val)=true := by decide +kernel
theorem steps6 : ∀ i : Fin 16,RupLite.checks P (96+i.val)=true := by decide +kernel
theorem steps7 : ∀ i : Fin 16,RupLite.checks P (112+i.val)=true := by decide +kernel
theorem steps8 : ∀ i : Fin 16,RupLite.checks P (128+i.val)=true := by decide +kernel
theorem steps9 : ∀ i : Fin 16,RupLite.checks P (144+i.val)=true := by decide +kernel
theorem steps10 : ∀ i : Fin 16,RupLite.checks P (160+i.val)=true := by decide +kernel
theorem steps11 : ∀ i : Fin 16,RupLite.checks P (176+i.val)=true := by decide +kernel
theorem steps12 : ∀ i : Fin 16,RupLite.checks P (192+i.val)=true := by decide +kernel
theorem steps13 : ∀ i : Fin 16,RupLite.checks P (208+i.val)=true := by decide +kernel
theorem steps14 : ∀ i : Fin 16,RupLite.checks P (224+i.val)=true := by decide +kernel
theorem steps15 : ∀ i : Fin 16,RupLite.checks P (240+i.val)=true := by decide +kernel
theorem steps16 : ∀ i : Fin 16,RupLite.checks P (256+i.val)=true := by decide +kernel
theorem steps17 : ∀ i : Fin 16,RupLite.checks P (272+i.val)=true := by decide +kernel
theorem steps18 : ∀ i : Fin 16,RupLite.checks P (288+i.val)=true := by decide +kernel
theorem steps19 : ∀ i : Fin 16,RupLite.checks P (304+i.val)=true := by decide +kernel

end CubicAttachment.ElevenPort.Cert0Split
