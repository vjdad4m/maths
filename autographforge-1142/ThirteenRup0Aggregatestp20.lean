import ThirteenRup0Cstp320
import ThirteenRup0Cstp328

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard20 (j : Fin 16) (r : Fin 16) (h : ((320+j.val)*16+r.val)<8260) : RupLite.checks P ((320+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp320 r
  · exact stp321 r
  · exact stp322 r
  · exact stp323 r
  · exact stp324 r
  · exact stp325 r
  · exact stp326 r
  · exact stp327 r
  · exact stp328 r
  · exact stp329 r
  · exact stp330 r
  · exact stp331 r
  · exact stp332 r
  · exact stp333 r
  · exact stp334 r
  · exact stp335 r

end CubicAttachment.ThirteenPort.Normalize.R0
