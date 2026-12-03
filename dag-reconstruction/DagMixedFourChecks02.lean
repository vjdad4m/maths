import DagMixedFourData
namespace DagMixedFour
set_option maxHeartbeats 0
set_option maxRecDepth 25000

theorem check_02_0 : ∀ i : Fin 32,Valid (mask 2 0 i) := by decide +kernel

theorem check_02_1 : ∀ i : Fin 32,Valid (mask 2 1 i) := by decide +kernel

theorem check_02_2 : ∀ i : Fin 32,Valid (mask 2 2 i) := by decide +kernel

theorem check_02_3 : ∀ i : Fin 32,Valid (mask 2 3 i) := by decide +kernel

theorem check_02_4 : ∀ i : Fin 32,Valid (mask 2 4 i) := by decide +kernel

theorem check_02_5 : ∀ i : Fin 32,Valid (mask 2 5 i) := by decide +kernel

theorem check_02_6 : ∀ i : Fin 32,Valid (mask 2 6 i) := by decide +kernel

theorem check_02_7 : ∀ i : Fin 32,Valid (mask 2 7 i) := by decide +kernel

theorem group_02 (b : Fin 8) : ∀ i : Fin 32,Valid (mask 2 b i) := by
  fin_cases b
  · exact check_02_0
  · exact check_02_1
  · exact check_02_2
  · exact check_02_3
  · exact check_02_4
  · exact check_02_5
  · exact check_02_6
  · exact check_02_7

end DagMixedFour
