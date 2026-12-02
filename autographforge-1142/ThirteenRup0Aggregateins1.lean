import ThirteenRup0Cins16
import ThirteenRup0Cins24

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem insShard1 (j : Fin 16) (r : Fin 16) (h : ((16+j.val)*16+r.val)<3631) : (origin ((16+j.val)*16+r.val)).Valid 0 := by
  fin_cases j
  · exact ins16 r
  · exact ins17 r
  · exact ins18 r
  · exact ins19 r
  · exact ins20 r
  · exact ins21 r
  · exact ins22 r
  · exact ins23 r
  · exact ins24 r
  · exact ins25 r
  · exact ins26 r
  · exact ins27 r
  · exact ins28 r
  · exact ins29 r
  · exact ins30 r
  · exact ins31 r

end CubicAttachment.ThirteenPort.Normalize.R0
