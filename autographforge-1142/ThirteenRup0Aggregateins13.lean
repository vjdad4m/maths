import ThirteenRup0Cins208
import ThirteenRup0Cins216

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem insShard13 (j : Fin 16) (r : Fin 16) (h : ((208+j.val)*16+r.val)<3631) : (origin ((208+j.val)*16+r.val)).Valid 0 := by
  fin_cases j
  · exact ins208 r
  · exact ins209 r
  · exact ins210 r
  · exact ins211 r
  · exact ins212 r
  · exact ins213 r
  · exact ins214 r
  · exact ins215 r
  · exact ins216 r
  · exact ins217 r
  · exact ins218 r
  · exact ins219 r
  · exact ins220 r
  · exact ins221 r
  · exact ins222 r
  · exact ins223 r

end CubicAttachment.ThirteenPort.Normalize.R0
