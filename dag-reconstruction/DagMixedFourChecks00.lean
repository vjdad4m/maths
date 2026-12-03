import DagMixedFourData
namespace DagMixedFour
set_option maxHeartbeats 0
set_option maxRecDepth 25000

theorem check_00_0 : ∀ i : Fin 32,Valid (mask 0 0 i) := by decide +kernel

theorem check_00_1 : ∀ i : Fin 32,Valid (mask 0 1 i) := by decide +kernel

theorem check_00_2 : ∀ i : Fin 32,Valid (mask 0 2 i) := by decide +kernel

theorem check_00_3 : ∀ i : Fin 32,Valid (mask 0 3 i) := by decide +kernel

theorem check_00_4 : ∀ i : Fin 32,Valid (mask 0 4 i) := by decide +kernel

theorem check_00_5 : ∀ i : Fin 32,Valid (mask 0 5 i) := by decide +kernel

theorem check_00_6 : ∀ i : Fin 32,Valid (mask 0 6 i) := by decide +kernel

theorem check_00_7 : ∀ i : Fin 32,Valid (mask 0 7 i) := by decide +kernel

theorem group_00 (b : Fin 8) : ∀ i : Fin 32,Valid (mask 0 b i) := by
  fin_cases b
  · exact check_00_0
  · exact check_00_1
  · exact check_00_2
  · exact check_00_3
  · exact check_00_4
  · exact check_00_5
  · exact check_00_6
  · exact check_00_7

end DagMixedFour
