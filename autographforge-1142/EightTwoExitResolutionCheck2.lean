import EightTwoExitResolutionData

namespace CubicAttachment.EightTwoExit
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checkedStep16 (r : Fin 16) : RupLite.checks certProgram (256+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep17 (r : Fin 16) : RupLite.checks certProgram (272+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep18 (r : Fin 16) : RupLite.checks certProgram (288+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep19 (r : Fin 16) : RupLite.checks certProgram (304+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep20 (r : Fin 16) : RupLite.checks certProgram (320+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep21 (r : Fin 16) : RupLite.checks certProgram (336+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep22 (r : Fin 16) : RupLite.checks certProgram (352+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep23 (r : Fin 16) : RupLite.checks certProgram (368+r.val)=true := by
  revert r
  decide +kernel

end CubicAttachment.EightTwoExit
