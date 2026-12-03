import DagMixedFourData
namespace DagMixedFour
set_option maxHeartbeats 0
set_option maxRecDepth 25000

theorem check_06_0 : ∀ i : Fin 32,Valid (mask 6 0 i) := by decide +kernel

theorem check_06_1 : ∀ i : Fin 32,Valid (mask 6 1 i) := by decide +kernel

theorem check_06_2 : ∀ i : Fin 32,Valid (mask 6 2 i) := by decide +kernel

theorem check_06_3 : ∀ i : Fin 32,Valid (mask 6 3 i) := by decide +kernel

theorem check_06_4 : ∀ i : Fin 32,Valid (mask 6 4 i) := by decide +kernel

theorem check_06_5 : ∀ i : Fin 32,Valid (mask 6 5 i) := by decide +kernel

theorem check_06_6 : ∀ i : Fin 32,Valid (mask 6 6 i) := by decide +kernel

theorem check_06_7 : ∀ i : Fin 32,Valid (mask 6 7 i) := by decide +kernel

theorem group_06 (b : Fin 8) : ∀ i : Fin 32,Valid (mask 6 b i) := by
  fin_cases b
  · exact check_06_0
  · exact check_06_1
  · exact check_06_2
  · exact check_06_3
  · exact check_06_4
  · exact check_06_5
  · exact check_06_6
  · exact check_06_7

end DagMixedFour
