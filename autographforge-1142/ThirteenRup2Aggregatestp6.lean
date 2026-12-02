import ThirteenRup2Cstp96
import ThirteenRup2Cstp104

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard6 (j : Fin 16) (r : Fin 16) (h : ((96+j.val)*16+r.val)<4840) : RupLite.checks P ((96+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp96 r
  · exact stp97 r
  · exact stp98 r
  · exact stp99 r
  · exact stp100 r
  · exact stp101 r
  · exact stp102 r
  · exact stp103 r
  · exact stp104 r
  · exact stp105 r
  · exact stp106 r
  · exact stp107 r
  · exact stp108 r
  · exact stp109 r
  · exact stp110 r
  · exact stp111 r

end CubicAttachment.ThirteenPort.Normalize.R2
