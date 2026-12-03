import DagMixedFourData
namespace DagMixedFour
set_option maxHeartbeats 0
set_option maxRecDepth 25000

theorem check_13_0 : ∀ i : Fin 32,Valid (mask 13 0 i) := by decide +kernel

theorem check_13_1 : ∀ i : Fin 32,Valid (mask 13 1 i) := by decide +kernel

theorem check_13_2 : ∀ i : Fin 32,Valid (mask 13 2 i) := by decide +kernel

theorem check_13_3 : ∀ i : Fin 32,Valid (mask 13 3 i) := by decide +kernel

theorem check_13_4 : ∀ i : Fin 32,Valid (mask 13 4 i) := by decide +kernel

theorem check_13_5 : ∀ i : Fin 32,Valid (mask 13 5 i) := by decide +kernel

theorem check_13_6 : ∀ i : Fin 32,Valid (mask 13 6 i) := by decide +kernel

theorem check_13_7 : ∀ i : Fin 32,Valid (mask 13 7 i) := by decide +kernel

theorem group_13 (b : Fin 8) : ∀ i : Fin 32,Valid (mask 13 b i) := by
  fin_cases b
  · exact check_13_0
  · exact check_13_1
  · exact check_13_2
  · exact check_13_3
  · exact check_13_4
  · exact check_13_5
  · exact check_13_6
  · exact check_13_7

end DagMixedFour
