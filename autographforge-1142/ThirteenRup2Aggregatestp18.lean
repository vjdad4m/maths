import ThirteenRup2Cstp288
import ThirteenRup2Cstp296

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard18 (j : Fin 15) (r : Fin 16) (h : ((288+j.val)*16+r.val)<4840) : RupLite.checks P ((288+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp288 r
  · exact stp289 r
  · exact stp290 r
  · exact stp291 r
  · exact stp292 r
  · exact stp293 r
  · exact stp294 r
  · exact stp295 r
  · exact stp296 r
  · exact stp297 r
  · exact stp298 r
  · exact stp299 r
  · exact stp300 r
  · exact stp301 r
  · have h' : r.val<8 := by change 4832+r.val<4840 at h; omega
    exact stp302 ⟨r.val,h'⟩

end CubicAttachment.ThirteenPort.Normalize.R2
