import DagMixedFourData
namespace DagMixedFour
set_option maxHeartbeats 0
set_option maxRecDepth 25000

theorem check_07_0 : ∀ i : Fin 32,Valid (mask 7 0 i) := by decide +kernel

theorem check_07_1 : ∀ i : Fin 32,Valid (mask 7 1 i) := by decide +kernel

theorem check_07_2 : ∀ i : Fin 32,Valid (mask 7 2 i) := by decide +kernel

theorem check_07_3 : ∀ i : Fin 32,Valid (mask 7 3 i) := by decide +kernel

theorem check_07_4 : ∀ i : Fin 32,Valid (mask 7 4 i) := by decide +kernel

theorem check_07_5 : ∀ i : Fin 32,Valid (mask 7 5 i) := by decide +kernel

theorem check_07_6 : ∀ i : Fin 32,Valid (mask 7 6 i) := by decide +kernel

theorem check_07_7 : ∀ i : Fin 32,Valid (mask 7 7 i) := by decide +kernel

theorem group_07 (b : Fin 8) : ∀ i : Fin 32,Valid (mask 7 b i) := by
  fin_cases b
  · exact check_07_0
  · exact check_07_1
  · exact check_07_2
  · exact check_07_3
  · exact check_07_4
  · exact check_07_5
  · exact check_07_6
  · exact check_07_7

end DagMixedFour
