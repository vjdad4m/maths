import ThirteenRup0Cstp64
import ThirteenRup0Cstp72

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard4 (j : Fin 16) (r : Fin 16) (h : ((64+j.val)*16+r.val)<8260) : RupLite.checks P ((64+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp64 r
  · exact stp65 r
  · exact stp66 r
  · exact stp67 r
  · exact stp68 r
  · exact stp69 r
  · exact stp70 r
  · exact stp71 r
  · exact stp72 r
  · exact stp73 r
  · exact stp74 r
  · exact stp75 r
  · exact stp76 r
  · exact stp77 r
  · exact stp78 r
  · exact stp79 r

end CubicAttachment.ThirteenPort.Normalize.R0
