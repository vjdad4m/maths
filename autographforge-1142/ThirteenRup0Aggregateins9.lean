import ThirteenRup0Cins144
import ThirteenRup0Cins152

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem insShard9 (j : Fin 16) (r : Fin 16) (h : ((144+j.val)*16+r.val)<3631) : (origin ((144+j.val)*16+r.val)).Valid 0 := by
  fin_cases j
  · exact ins144 r
  · exact ins145 r
  · exact ins146 r
  · exact ins147 r
  · exact ins148 r
  · exact ins149 r
  · exact ins150 r
  · exact ins151 r
  · exact ins152 r
  · exact ins153 r
  · exact ins154 r
  · exact ins155 r
  · exact ins156 r
  · exact ins157 r
  · exact ins158 r
  · exact ins159 r

end CubicAttachment.ThirteenPort.Normalize.R0
