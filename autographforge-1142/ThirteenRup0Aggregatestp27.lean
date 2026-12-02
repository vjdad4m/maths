import ThirteenRup0Cstp432
import ThirteenRup0Cstp440

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard27 (j : Fin 16) (r : Fin 16) (h : ((432+j.val)*16+r.val)<8260) : RupLite.checks P ((432+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp432 r
  · exact stp433 r
  · exact stp434 r
  · exact stp435 r
  · exact stp436 r
  · exact stp437 r
  · exact stp438 r
  · exact stp439 r
  · exact stp440 r
  · exact stp441 r
  · exact stp442 r
  · exact stp443 r
  · exact stp444 r
  · exact stp445 r
  · exact stp446 r
  · exact stp447 r

end CubicAttachment.ThirteenPort.Normalize.R0
