import ThirteenRup2Cins64
import ThirteenRup2Cins72

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem insShard4 (j : Fin 16) (r : Fin 16) (h : ((64+j.val)*16+r.val)<2629) : (origin ((64+j.val)*16+r.val)).Valid 2 := by
  fin_cases j
  · exact ins64 r
  · exact ins65 r
  · exact ins66 r
  · exact ins67 r
  · exact ins68 r
  · exact ins69 r
  · exact ins70 r
  · exact ins71 r
  · exact ins72 r
  · exact ins73 r
  · exact ins74 r
  · exact ins75 r
  · exact ins76 r
  · exact ins77 r
  · exact ins78 r
  · exact ins79 r

end CubicAttachment.ThirteenPort.Normalize.R2
