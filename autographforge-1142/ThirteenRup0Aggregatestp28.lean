import ThirteenRup0Cstp448
import ThirteenRup0Cstp456

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard28 (j : Fin 16) (r : Fin 16) (h : ((448+j.val)*16+r.val)<8260) : RupLite.checks P ((448+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp448 r
  · exact stp449 r
  · exact stp450 r
  · exact stp451 r
  · exact stp452 r
  · exact stp453 r
  · exact stp454 r
  · exact stp455 r
  · exact stp456 r
  · exact stp457 r
  · exact stp458 r
  · exact stp459 r
  · exact stp460 r
  · exact stp461 r
  · exact stp462 r
  · exact stp463 r

end CubicAttachment.ThirteenPort.Normalize.R0
