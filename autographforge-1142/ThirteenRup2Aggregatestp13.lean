import ThirteenRup2Cstp208
import ThirteenRup2Cstp216

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard13 (j : Fin 16) (r : Fin 16) (h : ((208+j.val)*16+r.val)<4840) : RupLite.checks P ((208+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp208 r
  · exact stp209 r
  · exact stp210 r
  · exact stp211 r
  · exact stp212 r
  · exact stp213 r
  · exact stp214 r
  · exact stp215 r
  · exact stp216 r
  · exact stp217 r
  · exact stp218 r
  · exact stp219 r
  · exact stp220 r
  · exact stp221 r
  · exact stp222 r
  · exact stp223 r

end CubicAttachment.ThirteenPort.Normalize.R2
