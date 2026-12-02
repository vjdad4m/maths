import ThirteenRup0Cstp400
import ThirteenRup0Cstp408

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard25 (j : Fin 16) (r : Fin 16) (h : ((400+j.val)*16+r.val)<8260) : RupLite.checks P ((400+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp400 r
  · exact stp401 r
  · exact stp402 r
  · exact stp403 r
  · exact stp404 r
  · exact stp405 r
  · exact stp406 r
  · exact stp407 r
  · exact stp408 r
  · exact stp409 r
  · exact stp410 r
  · exact stp411 r
  · exact stp412 r
  · exact stp413 r
  · exact stp414 r
  · exact stp415 r

end CubicAttachment.ThirteenPort.Normalize.R0
