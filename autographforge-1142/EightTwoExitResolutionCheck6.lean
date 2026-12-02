import EightTwoExitResolutionData

namespace CubicAttachment.EightTwoExit
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checkedStep48 (r : Fin 16) : RupLite.checks certProgram (768+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep49 (r : Fin 1) : RupLite.checks certProgram (784+r.val)=true := by
  revert r
  decide +kernel

end CubicAttachment.EightTwoExit
