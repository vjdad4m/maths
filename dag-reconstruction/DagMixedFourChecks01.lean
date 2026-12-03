import DagMixedFourData
namespace DagMixedFour
set_option maxHeartbeats 0
set_option maxRecDepth 25000

theorem check_01_0 : ∀ i : Fin 32,Valid (mask 1 0 i) := by decide +kernel

theorem check_01_1 : ∀ i : Fin 32,Valid (mask 1 1 i) := by decide +kernel

theorem check_01_2 : ∀ i : Fin 32,Valid (mask 1 2 i) := by decide +kernel

theorem check_01_3 : ∀ i : Fin 32,Valid (mask 1 3 i) := by decide +kernel

theorem check_01_4 : ∀ i : Fin 32,Valid (mask 1 4 i) := by decide +kernel

theorem check_01_5 : ∀ i : Fin 32,Valid (mask 1 5 i) := by decide +kernel

theorem check_01_6 : ∀ i : Fin 32,Valid (mask 1 6 i) := by decide +kernel

theorem check_01_7 : ∀ i : Fin 32,Valid (mask 1 7 i) := by decide +kernel

theorem group_01 (b : Fin 8) : ∀ i : Fin 32,Valid (mask 1 b i) := by
  fin_cases b
  · exact check_01_0
  · exact check_01_1
  · exact check_01_2
  · exact check_01_3
  · exact check_01_4
  · exact check_01_5
  · exact check_01_6
  · exact check_01_7

end DagMixedFour
