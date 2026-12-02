import ThirteenRup0Cstp512

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard32 (j : Fin 5) (r : Fin 16) (h : ((512+j.val)*16+r.val)<8260) : RupLite.checks P ((512+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp512 r
  · exact stp513 r
  · exact stp514 r
  · exact stp515 r
  · have h' : r.val<4 := by change 8256+r.val<8260 at h; omega
    exact stp516 ⟨r.val,h'⟩

end CubicAttachment.ThirteenPort.Normalize.R0
