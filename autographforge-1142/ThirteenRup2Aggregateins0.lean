import ThirteenRup2Cins0
import ThirteenRup2Cins8

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem insShard0 (j : Fin 16) (r : Fin 16) (h : ((0+j.val)*16+r.val)<2629) : (origin ((0+j.val)*16+r.val)).Valid 2 := by
  fin_cases j
  · exact ins0 r
  · exact ins1 r
  · exact ins2 r
  · exact ins3 r
  · exact ins4 r
  · exact ins5 r
  · exact ins6 r
  · exact ins7 r
  · exact ins8 r
  · exact ins9 r
  · exact ins10 r
  · exact ins11 r
  · exact ins12 r
  · exact ins13 r
  · exact ins14 r
  · exact ins15 r

end CubicAttachment.ThirteenPort.Normalize.R2
