import EightTwoExitResolutionData

namespace CubicAttachment.EightTwoExit
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checkedStep0 (r : Fin 16) : RupLite.checks certProgram (0+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep1 (r : Fin 16) : RupLite.checks certProgram (16+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep2 (r : Fin 16) : RupLite.checks certProgram (32+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep3 (r : Fin 16) : RupLite.checks certProgram (48+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep4 (r : Fin 16) : RupLite.checks certProgram (64+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep5 (r : Fin 16) : RupLite.checks certProgram (80+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep6 (r : Fin 16) : RupLite.checks certProgram (96+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep7 (r : Fin 16) : RupLite.checks certProgram (112+r.val)=true := by
  revert r
  decide +kernel

end CubicAttachment.EightTwoExit
