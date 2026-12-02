import ThirteenRup1Cstp336
import ThirteenRup1Cstp344

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard21 (j : Fin 11) (r : Fin 16) (h : ((336+j.val)*16+r.val)<5545) : RupLite.checks P ((336+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp336 r
  · exact stp337 r
  · exact stp338 r
  · exact stp339 r
  · exact stp340 r
  · exact stp341 r
  · exact stp342 r
  · exact stp343 r
  · exact stp344 r
  · exact stp345 r
  · have h' : r.val<9 := by change 5536+r.val<5545 at h; omega
    exact stp346 ⟨r.val,h'⟩

end CubicAttachment.ThirteenPort.Normalize.R1
