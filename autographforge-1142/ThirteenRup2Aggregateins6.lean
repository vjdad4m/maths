import ThirteenRup2Cins96
import ThirteenRup2Cins104

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem insShard6 (j : Fin 16) (r : Fin 16) (h : ((96+j.val)*16+r.val)<2629) : (origin ((96+j.val)*16+r.val)).Valid 2 := by
  fin_cases j
  · exact ins96 r
  · exact ins97 r
  · exact ins98 r
  · exact ins99 r
  · exact ins100 r
  · exact ins101 r
  · exact ins102 r
  · exact ins103 r
  · exact ins104 r
  · exact ins105 r
  · exact ins106 r
  · exact ins107 r
  · exact ins108 r
  · exact ins109 r
  · exact ins110 r
  · exact ins111 r

end CubicAttachment.ThirteenPort.Normalize.R2
