import CardinalityNineOuterRepair141Routes0
import CardinalityNineOuterRepair141Routes1
import CardinalityNineOuterRepair141Routes2
import CardinalityNineOuterRepair141Routes3
import CardinalityNineOuterRepair141Routes4
import CardinalityNineOuterRepair141Routes5
import CardinalityNineOuterRepair141Routes6
import CardinalityNineOuterRepair141Routes7
import CardinalityNineOuterRepair141Routes8
import CardinalityNineOuterRepair141Routes9

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes141 : NineOuterRoutes := nineOuterRepairRoutes141Group0 ++ nineOuterRepairRoutes141Group1 ++ nineOuterRepairRoutes141Group2 ++ nineOuterRepairRoutes141Group3 ++ nineOuterRepairRoutes141Group4 ++ nineOuterRepairRoutes141Group5 ++ nineOuterRepairRoutes141Group6 ++ nineOuterRepairRoutes141Group7 ++ nineOuterRepairRoutes141Group8 ++ nineOuterRepairRoutes141Group9

private theorem nineOuterRepairRoutes141_all : ∀ r∈nineOuterRepairRoutes141,
    ∀ a∈outerSlots nineOuterRepairShape141 6, a|||r.1≠r.1 →
      checkOuterRoute nineOuterRepairShape141 nineOuterRepairCases141 [r] r.1 a := by
  intro r h
  simp only [nineOuterRepairRoutes141,List.mem_append] at h
  rcases h with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)
  · exact nineOuterRepairRoutes141Group0_ok r h
  · exact nineOuterRepairRoutes141Group1_ok r h
  · exact nineOuterRepairRoutes141Group2_ok r h
  · exact nineOuterRepairRoutes141Group3_ok r h
  · exact nineOuterRepairRoutes141Group4_ok r h
  · exact nineOuterRepairRoutes141Group5_ok r h
  · exact nineOuterRepairRoutes141Group6_ok r h
  · exact nineOuterRepairRoutes141Group7_ok r h
  · exact nineOuterRepairRoutes141Group8_ok r h
  · exact nineOuterRepairRoutes141Group9_ok r h

def nineOuterRepairBoard141 : NineOuterBoard where
  s := nineOuterRepairShape141
  cases := nineOuterRepairCases141
  routes := nineOuterRepairRoutes141
  checked := outerRoute_reassemble _ _ _ (by decide +kernel)
    (by decide +kernel) nineOuterRepairRoutes141_all

#print axioms nineOuterRepairBoard141

end UnionClosedBoundary.FiniteMask
