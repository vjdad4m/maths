import CardinalityNineOuterRepair142Routes2Part0
import CardinalityNineOuterRepair142Routes2Part1
import CardinalityNineOuterRepair142Routes2Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairRoutes142Group2 : NineOuterRoutes := nineOuterRepairRoutes142Group2Part0 ++ nineOuterRepairRoutes142Group2Part1 ++ nineOuterRepairRoutes142Group2Part2
theorem nineOuterRepairRoutes142Group2_ok : ∀ r∈nineOuterRepairRoutes142Group2, ∀ a∈outerSlots nineOuterRepairShape142 6, a|||r.1≠r.1 →
      checkOuterRoute nineOuterRepairShape142 nineOuterRepairCases142 [r] r.1 a := by
  intro r m
  simp only [nineOuterRepairRoutes142Group2,List.mem_append] at m
  rcases m with (m|m)|m
  · exact nineOuterRepairRoutes142Group2Part0_ok r m
  · exact nineOuterRepairRoutes142Group2Part1_ok r m
  · exact nineOuterRepairRoutes142Group2Part2_ok r m

end UnionClosedBoundary.FiniteMask
