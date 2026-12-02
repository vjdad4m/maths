import ThirteenRup0Cstp464
import ThirteenRup0Cstp472

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard29 (j : Fin 16) (r : Fin 16) (h : ((464+j.val)*16+r.val)<8260) : RupLite.checks P ((464+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp464 r
  · exact stp465 r
  · exact stp466 r
  · exact stp467 r
  · exact stp468 r
  · exact stp469 r
  · exact stp470 r
  · exact stp471 r
  · exact stp472 r
  · exact stp473 r
  · exact stp474 r
  · exact stp475 r
  · exact stp476 r
  · exact stp477 r
  · exact stp478 r
  · exact stp479 r

end CubicAttachment.ThirteenPort.Normalize.R0
