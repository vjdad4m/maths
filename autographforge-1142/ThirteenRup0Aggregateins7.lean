import ThirteenRup0Cins112
import ThirteenRup0Cins120

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem insShard7 (j : Fin 16) (r : Fin 16) (h : ((112+j.val)*16+r.val)<3631) : (origin ((112+j.val)*16+r.val)).Valid 0 := by
  fin_cases j
  · exact ins112 r
  · exact ins113 r
  · exact ins114 r
  · exact ins115 r
  · exact ins116 r
  · exact ins117 r
  · exact ins118 r
  · exact ins119 r
  · exact ins120 r
  · exact ins121 r
  · exact ins122 r
  · exact ins123 r
  · exact ins124 r
  · exact ins125 r
  · exact ins126 r
  · exact ins127 r

end CubicAttachment.ThirteenPort.Normalize.R0
