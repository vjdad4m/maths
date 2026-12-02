import ThirteenRup0Cstp480
import ThirteenRup0Cstp488

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard30 (j : Fin 16) (r : Fin 16) (h : ((480+j.val)*16+r.val)<8260) : RupLite.checks P ((480+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp480 r
  · exact stp481 r
  · exact stp482 r
  · exact stp483 r
  · exact stp484 r
  · exact stp485 r
  · exact stp486 r
  · exact stp487 r
  · exact stp488 r
  · exact stp489 r
  · exact stp490 r
  · exact stp491 r
  · exact stp492 r
  · exact stp493 r
  · exact stp494 r
  · exact stp495 r

end CubicAttachment.ThirteenPort.Normalize.R0
