import ThirteenRup1Cins160
import ThirteenRup1Cins168

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem insShard10 (j : Fin 13) (r : Fin 16) (h : ((160+j.val)*16+r.val)<2766) : (origin ((160+j.val)*16+r.val)).Valid 1 := by
  fin_cases j
  · exact ins160 r
  · exact ins161 r
  · exact ins162 r
  · exact ins163 r
  · exact ins164 r
  · exact ins165 r
  · exact ins166 r
  · exact ins167 r
  · exact ins168 r
  · exact ins169 r
  · exact ins170 r
  · exact ins171 r
  · have h' : r.val<14 := by change 2752+r.val<2766 at h; omega
    exact ins172 ⟨r.val,h'⟩

end CubicAttachment.ThirteenPort.Normalize.R1
