import EightTwoExitResolutionData

namespace CubicAttachment.EightTwoExit
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checkedStep24 (r : Fin 16) : RupLite.checks certProgram (384+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep25 (r : Fin 16) : RupLite.checks certProgram (400+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep26 (r : Fin 16) : RupLite.checks certProgram (416+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep27 (r : Fin 16) : RupLite.checks certProgram (432+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep28 (r : Fin 16) : RupLite.checks certProgram (448+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep29 (r : Fin 16) : RupLite.checks certProgram (464+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep30 (r : Fin 16) : RupLite.checks certProgram (480+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep31 (r : Fin 16) : RupLite.checks certProgram (496+r.val)=true := by
  revert r
  decide +kernel

end CubicAttachment.EightTwoExit
