import ThirteenRup1Cins80
import ThirteenRup1Cins88

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem insShard5 (j : Fin 16) (r : Fin 16) (h : ((80+j.val)*16+r.val)<2766) : (origin ((80+j.val)*16+r.val)).Valid 1 := by
  fin_cases j
  · exact ins80 r
  · exact ins81 r
  · exact ins82 r
  · exact ins83 r
  · exact ins84 r
  · exact ins85 r
  · exact ins86 r
  · exact ins87 r
  · exact ins88 r
  · exact ins89 r
  · exact ins90 r
  · exact ins91 r
  · exact ins92 r
  · exact ins93 r
  · exact ins94 r
  · exact ins95 r

end CubicAttachment.ThirteenPort.Normalize.R1
