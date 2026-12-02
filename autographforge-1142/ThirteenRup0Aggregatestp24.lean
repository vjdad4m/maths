import ThirteenRup0Cstp384
import ThirteenRup0Cstp392

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard24 (j : Fin 16) (r : Fin 16) (h : ((384+j.val)*16+r.val)<8260) : RupLite.checks P ((384+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp384 r
  · exact stp385 r
  · exact stp386 r
  · exact stp387 r
  · exact stp388 r
  · exact stp389 r
  · exact stp390 r
  · exact stp391 r
  · exact stp392 r
  · exact stp393 r
  · exact stp394 r
  · exact stp395 r
  · exact stp396 r
  · exact stp397 r
  · exact stp398 r
  · exact stp399 r

end CubicAttachment.ThirteenPort.Normalize.R0
