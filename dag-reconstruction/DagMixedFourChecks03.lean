import DagMixedFourData
namespace DagMixedFour
set_option maxHeartbeats 0
set_option maxRecDepth 25000

theorem check_03_0 : ∀ i : Fin 32,Valid (mask 3 0 i) := by decide +kernel

theorem check_03_1 : ∀ i : Fin 32,Valid (mask 3 1 i) := by decide +kernel

theorem check_03_2 : ∀ i : Fin 32,Valid (mask 3 2 i) := by decide +kernel

theorem check_03_3 : ∀ i : Fin 32,Valid (mask 3 3 i) := by decide +kernel

theorem check_03_4 : ∀ i : Fin 32,Valid (mask 3 4 i) := by decide +kernel

theorem check_03_5 : ∀ i : Fin 32,Valid (mask 3 5 i) := by decide +kernel

theorem check_03_6 : ∀ i : Fin 32,Valid (mask 3 6 i) := by decide +kernel

theorem check_03_7 : ∀ i : Fin 32,Valid (mask 3 7 i) := by decide +kernel

theorem group_03 (b : Fin 8) : ∀ i : Fin 32,Valid (mask 3 b i) := by
  fin_cases b
  · exact check_03_0
  · exact check_03_1
  · exact check_03_2
  · exact check_03_3
  · exact check_03_4
  · exact check_03_5
  · exact check_03_6
  · exact check_03_7

end DagMixedFour
