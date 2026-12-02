import EightTwoExitResolutionData

namespace CubicAttachment.EightTwoExit
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checkedStep40 (r : Fin 16) : RupLite.checks certProgram (640+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep41 (r : Fin 16) : RupLite.checks certProgram (656+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep42 (r : Fin 16) : RupLite.checks certProgram (672+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep43 (r : Fin 16) : RupLite.checks certProgram (688+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep44 (r : Fin 16) : RupLite.checks certProgram (704+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep45 (r : Fin 16) : RupLite.checks certProgram (720+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep46 (r : Fin 16) : RupLite.checks certProgram (736+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep47 (r : Fin 16) : RupLite.checks certProgram (752+r.val)=true := by
  revert r
  decide +kernel

end CubicAttachment.EightTwoExit
