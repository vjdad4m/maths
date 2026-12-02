import ThirteenRup0Cins160
import ThirteenRup0Cins168

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem insShard10 (j : Fin 16) (r : Fin 16) (h : ((160+j.val)*16+r.val)<3631) : (origin ((160+j.val)*16+r.val)).Valid 0 := by
  fin_cases j
  · exact ins160 r
  · exact ins161 r
  · exact ins162 r
  · exact ins163 r
  · exact ins164 r
  · exact ins165 r
  · exact ins166 r
  · exact ins167 r
  · exact ins168 r
  · exact ins169 r
  · exact ins170 r
  · exact ins171 r
  · exact ins172 r
  · exact ins173 r
  · exact ins174 r
  · exact ins175 r

end CubicAttachment.ThirteenPort.Normalize.R0
