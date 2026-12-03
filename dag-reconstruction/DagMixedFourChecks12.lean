import DagMixedFourData
namespace DagMixedFour
set_option maxHeartbeats 0
set_option maxRecDepth 25000

theorem check_12_0 : ∀ i : Fin 32,Valid (mask 12 0 i) := by decide +kernel

theorem check_12_1 : ∀ i : Fin 32,Valid (mask 12 1 i) := by decide +kernel

theorem check_12_2 : ∀ i : Fin 32,Valid (mask 12 2 i) := by decide +kernel

theorem check_12_3 : ∀ i : Fin 32,Valid (mask 12 3 i) := by decide +kernel

theorem check_12_4 : ∀ i : Fin 32,Valid (mask 12 4 i) := by decide +kernel

theorem check_12_5 : ∀ i : Fin 32,Valid (mask 12 5 i) := by decide +kernel

theorem check_12_6 : ∀ i : Fin 32,Valid (mask 12 6 i) := by decide +kernel

theorem check_12_7 : ∀ i : Fin 32,Valid (mask 12 7 i) := by decide +kernel

theorem group_12 (b : Fin 8) : ∀ i : Fin 32,Valid (mask 12 b i) := by
  fin_cases b
  · exact check_12_0
  · exact check_12_1
  · exact check_12_2
  · exact check_12_3
  · exact check_12_4
  · exact check_12_5
  · exact check_12_6
  · exact check_12_7

end DagMixedFour
