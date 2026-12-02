import ThirteenRup0Cins192
import ThirteenRup0Cins200

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem insShard12 (j : Fin 16) (r : Fin 16) (h : ((192+j.val)*16+r.val)<3631) : (origin ((192+j.val)*16+r.val)).Valid 0 := by
  fin_cases j
  · exact ins192 r
  · exact ins193 r
  · exact ins194 r
  · exact ins195 r
  · exact ins196 r
  · exact ins197 r
  · exact ins198 r
  · exact ins199 r
  · exact ins200 r
  · exact ins201 r
  · exact ins202 r
  · exact ins203 r
  · exact ins204 r
  · exact ins205 r
  · exact ins206 r
  · exact ins207 r

end CubicAttachment.ThirteenPort.Normalize.R0
