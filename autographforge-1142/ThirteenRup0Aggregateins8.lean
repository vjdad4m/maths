import ThirteenRup0Cins128
import ThirteenRup0Cins136

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem insShard8 (j : Fin 16) (r : Fin 16) (h : ((128+j.val)*16+r.val)<3631) : (origin ((128+j.val)*16+r.val)).Valid 0 := by
  fin_cases j
  · exact ins128 r
  · exact ins129 r
  · exact ins130 r
  · exact ins131 r
  · exact ins132 r
  · exact ins133 r
  · exact ins134 r
  · exact ins135 r
  · exact ins136 r
  · exact ins137 r
  · exact ins138 r
  · exact ins139 r
  · exact ins140 r
  · exact ins141 r
  · exact ins142 r
  · exact ins143 r

end CubicAttachment.ThirteenPort.Normalize.R0
