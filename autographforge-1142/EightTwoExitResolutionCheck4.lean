import EightTwoExitResolutionData

namespace CubicAttachment.EightTwoExit
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checkedStep32 (r : Fin 16) : RupLite.checks certProgram (512+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep33 (r : Fin 16) : RupLite.checks certProgram (528+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep34 (r : Fin 16) : RupLite.checks certProgram (544+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep35 (r : Fin 16) : RupLite.checks certProgram (560+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep36 (r : Fin 16) : RupLite.checks certProgram (576+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep37 (r : Fin 16) : RupLite.checks certProgram (592+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep38 (r : Fin 16) : RupLite.checks certProgram (608+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep39 (r : Fin 16) : RupLite.checks certProgram (624+r.val)=true := by
  revert r
  decide +kernel

end CubicAttachment.EightTwoExit
