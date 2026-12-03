import DagMixedFourData
namespace DagMixedFour
set_option maxHeartbeats 0
set_option maxRecDepth 25000

theorem check_05_0 : ∀ i : Fin 32,Valid (mask 5 0 i) := by decide +kernel

theorem check_05_1 : ∀ i : Fin 32,Valid (mask 5 1 i) := by decide +kernel

theorem check_05_2 : ∀ i : Fin 32,Valid (mask 5 2 i) := by decide +kernel

theorem check_05_3 : ∀ i : Fin 32,Valid (mask 5 3 i) := by decide +kernel

theorem check_05_4 : ∀ i : Fin 32,Valid (mask 5 4 i) := by decide +kernel

theorem check_05_5 : ∀ i : Fin 32,Valid (mask 5 5 i) := by decide +kernel

theorem check_05_6 : ∀ i : Fin 32,Valid (mask 5 6 i) := by decide +kernel

theorem check_05_7 : ∀ i : Fin 32,Valid (mask 5 7 i) := by decide +kernel

theorem group_05 (b : Fin 8) : ∀ i : Fin 32,Valid (mask 5 b i) := by
  fin_cases b
  · exact check_05_0
  · exact check_05_1
  · exact check_05_2
  · exact check_05_3
  · exact check_05_4
  · exact check_05_5
  · exact check_05_6
  · exact check_05_7

end DagMixedFour
