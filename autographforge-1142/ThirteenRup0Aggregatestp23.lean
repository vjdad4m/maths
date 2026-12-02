import ThirteenRup0Cstp368
import ThirteenRup0Cstp376

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard23 (j : Fin 16) (r : Fin 16) (h : ((368+j.val)*16+r.val)<8260) : RupLite.checks P ((368+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp368 r
  · exact stp369 r
  · exact stp370 r
  · exact stp371 r
  · exact stp372 r
  · exact stp373 r
  · exact stp374 r
  · exact stp375 r
  · exact stp376 r
  · exact stp377 r
  · exact stp378 r
  · exact stp379 r
  · exact stp380 r
  · exact stp381 r
  · exact stp382 r
  · exact stp383 r

end CubicAttachment.ThirteenPort.Normalize.R0
