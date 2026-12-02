import ThirteenRup2Cins160

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem insShard10 (j : Fin 5) (r : Fin 16) (h : ((160+j.val)*16+r.val)<2629) : (origin ((160+j.val)*16+r.val)).Valid 2 := by
  fin_cases j
  · exact ins160 r
  · exact ins161 r
  · exact ins162 r
  · exact ins163 r
  · have h' : r.val<5 := by change 2624+r.val<2629 at h; omega
    exact ins164 ⟨r.val,h'⟩

end CubicAttachment.ThirteenPort.Normalize.R2
