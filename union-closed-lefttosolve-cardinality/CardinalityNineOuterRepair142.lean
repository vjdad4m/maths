import CardinalityNineOuterRepair142Routes0
import CardinalityNineOuterRepair142Routes1
import CardinalityNineOuterRepair142Routes2
import CardinalityNineOuterRepair142Routes3
import CardinalityNineOuterRepair142Routes4
import CardinalityNineOuterRepair142Routes5
import CardinalityNineOuterRepair142Routes6
import CardinalityNineOuterRepair142Routes7
import CardinalityNineOuterRepair142Routes8
import CardinalityNineOuterRepair142Routes9
import CardinalityNineOuterRepair142Routes10
import CardinalityNineOuterRepair142Routes11

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes142 : NineOuterRoutes := nineOuterRepairRoutes142Group0 ++ nineOuterRepairRoutes142Group1 ++ nineOuterRepairRoutes142Group2 ++ nineOuterRepairRoutes142Group3 ++ nineOuterRepairRoutes142Group4 ++ nineOuterRepairRoutes142Group5 ++ nineOuterRepairRoutes142Group6 ++ nineOuterRepairRoutes142Group7 ++ nineOuterRepairRoutes142Group8 ++ nineOuterRepairRoutes142Group9 ++ nineOuterRepairRoutes142Group10 ++ nineOuterRepairRoutes142Group11

private theorem nineOuterRepairRoutes142_all : ∀ r∈nineOuterRepairRoutes142,
    ∀ a∈outerSlots nineOuterRepairShape142 6, a|||r.1≠r.1 →
      checkOuterRoute nineOuterRepairShape142 nineOuterRepairCases142 [r] r.1 a := by
  intro r h
  simp only [nineOuterRepairRoutes142,List.mem_append] at h
  rcases h with (((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
  · exact nineOuterRepairRoutes142Group0_ok r h
  · exact nineOuterRepairRoutes142Group1_ok r h
  · exact nineOuterRepairRoutes142Group2_ok r h
  · exact nineOuterRepairRoutes142Group3_ok r h
  · exact nineOuterRepairRoutes142Group4_ok r h
  · exact nineOuterRepairRoutes142Group5_ok r h
  · exact nineOuterRepairRoutes142Group6_ok r h
  · exact nineOuterRepairRoutes142Group7_ok r h
  · exact nineOuterRepairRoutes142Group8_ok r h
  · exact nineOuterRepairRoutes142Group9_ok r h
  · exact nineOuterRepairRoutes142Group10_ok r h
  · exact nineOuterRepairRoutes142Group11_ok r h

def nineOuterRepairBoard142 : NineOuterBoard where
  s := nineOuterRepairShape142
  cases := nineOuterRepairCases142
  routes := nineOuterRepairRoutes142
  checked := outerRoute_reassemble _ _ _ (by decide +kernel)
    (by decide +kernel) nineOuterRepairRoutes142_all

#print axioms nineOuterRepairBoard142

end UnionClosedBoundary.FiniteMask
