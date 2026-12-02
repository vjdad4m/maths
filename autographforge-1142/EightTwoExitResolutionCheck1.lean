import EightTwoExitResolutionData

namespace CubicAttachment.EightTwoExit
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checkedStep8 (r : Fin 16) : RupLite.checks certProgram (128+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep9 (r : Fin 16) : RupLite.checks certProgram (144+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep10 (r : Fin 16) : RupLite.checks certProgram (160+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep11 (r : Fin 16) : RupLite.checks certProgram (176+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep12 (r : Fin 16) : RupLite.checks certProgram (192+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep13 (r : Fin 16) : RupLite.checks certProgram (208+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep14 (r : Fin 16) : RupLite.checks certProgram (224+r.val)=true := by
  revert r
  decide +kernel

theorem checkedStep15 (r : Fin 16) : RupLite.checks certProgram (240+r.val)=true := by
  revert r
  decide +kernel

end CubicAttachment.EightTwoExit
