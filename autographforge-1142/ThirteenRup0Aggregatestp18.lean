import ThirteenRup0Cstp288
import ThirteenRup0Cstp296

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard18 (j : Fin 16) (r : Fin 16) (h : ((288+j.val)*16+r.val)<8260) : RupLite.checks P ((288+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp288 r
  · exact stp289 r
  · exact stp290 r
  · exact stp291 r
  · exact stp292 r
  · exact stp293 r
  · exact stp294 r
  · exact stp295 r
  · exact stp296 r
  · exact stp297 r
  · exact stp298 r
  · exact stp299 r
  · exact stp300 r
  · exact stp301 r
  · exact stp302 r
  · exact stp303 r

end CubicAttachment.ThirteenPort.Normalize.R0
