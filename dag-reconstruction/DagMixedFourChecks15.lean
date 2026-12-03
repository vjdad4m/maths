import DagMixedFourData
namespace DagMixedFour
set_option maxHeartbeats 0
set_option maxRecDepth 25000

theorem check_15_0 : ∀ i : Fin 32,Valid (mask 15 0 i) := by decide +kernel

theorem check_15_1 : ∀ i : Fin 32,Valid (mask 15 1 i) := by decide +kernel

theorem check_15_2 : ∀ i : Fin 32,Valid (mask 15 2 i) := by decide +kernel

theorem check_15_3 : ∀ i : Fin 32,Valid (mask 15 3 i) := by decide +kernel

theorem check_15_4 : ∀ i : Fin 32,Valid (mask 15 4 i) := by decide +kernel

theorem check_15_5 : ∀ i : Fin 32,Valid (mask 15 5 i) := by decide +kernel

theorem check_15_6 : ∀ i : Fin 32,Valid (mask 15 6 i) := by decide +kernel

theorem check_15_7 : ∀ i : Fin 32,Valid (mask 15 7 i) := by decide +kernel

theorem group_15 (b : Fin 8) : ∀ i : Fin 32,Valid (mask 15 b i) := by
  fin_cases b
  · exact check_15_0
  · exact check_15_1
  · exact check_15_2
  · exact check_15_3
  · exact check_15_4
  · exact check_15_5
  · exact check_15_6
  · exact check_15_7

end DagMixedFour
