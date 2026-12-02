import ThirteenRup1Cstp160
import ThirteenRup1Cstp168

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard10 (j : Fin 16) (r : Fin 16) (h : ((160+j.val)*16+r.val)<5545) : RupLite.checks P ((160+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp160 r
  · exact stp161 r
  · exact stp162 r
  · exact stp163 r
  · exact stp164 r
  · exact stp165 r
  · exact stp166 r
  · exact stp167 r
  · exact stp168 r
  · exact stp169 r
  · exact stp170 r
  · exact stp171 r
  · exact stp172 r
  · exact stp173 r
  · exact stp174 r
  · exact stp175 r

end CubicAttachment.ThirteenPort.Normalize.R1
