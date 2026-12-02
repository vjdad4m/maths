import ThirteenRup2Cstp128
import ThirteenRup2Cstp136

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard8 (j : Fin 16) (r : Fin 16) (h : ((128+j.val)*16+r.val)<4840) : RupLite.checks P ((128+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp128 r
  · exact stp129 r
  · exact stp130 r
  · exact stp131 r
  · exact stp132 r
  · exact stp133 r
  · exact stp134 r
  · exact stp135 r
  · exact stp136 r
  · exact stp137 r
  · exact stp138 r
  · exact stp139 r
  · exact stp140 r
  · exact stp141 r
  · exact stp142 r
  · exact stp143 r

end CubicAttachment.ThirteenPort.Normalize.R2
