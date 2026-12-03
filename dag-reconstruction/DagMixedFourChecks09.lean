import DagMixedFourData
namespace DagMixedFour
set_option maxHeartbeats 0
set_option maxRecDepth 25000

theorem check_09_0 : ∀ i : Fin 32,Valid (mask 9 0 i) := by decide +kernel

theorem check_09_1 : ∀ i : Fin 32,Valid (mask 9 1 i) := by decide +kernel

theorem check_09_2 : ∀ i : Fin 32,Valid (mask 9 2 i) := by decide +kernel

theorem check_09_3 : ∀ i : Fin 32,Valid (mask 9 3 i) := by decide +kernel

theorem check_09_4 : ∀ i : Fin 32,Valid (mask 9 4 i) := by decide +kernel

theorem check_09_5 : ∀ i : Fin 32,Valid (mask 9 5 i) := by decide +kernel

theorem check_09_6 : ∀ i : Fin 32,Valid (mask 9 6 i) := by decide +kernel

theorem check_09_7 : ∀ i : Fin 32,Valid (mask 9 7 i) := by decide +kernel

theorem group_09 (b : Fin 8) : ∀ i : Fin 32,Valid (mask 9 b i) := by
  fin_cases b
  · exact check_09_0
  · exact check_09_1
  · exact check_09_2
  · exact check_09_3
  · exact check_09_4
  · exact check_09_5
  · exact check_09_6
  · exact check_09_7

end DagMixedFour
