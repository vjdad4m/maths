import DagMixedFourData
namespace DagMixedFour
set_option maxHeartbeats 0
set_option maxRecDepth 25000

theorem check_14_0 : ∀ i : Fin 32,Valid (mask 14 0 i) := by decide +kernel

theorem check_14_1 : ∀ i : Fin 32,Valid (mask 14 1 i) := by decide +kernel

theorem check_14_2 : ∀ i : Fin 32,Valid (mask 14 2 i) := by decide +kernel

theorem check_14_3 : ∀ i : Fin 32,Valid (mask 14 3 i) := by decide +kernel

theorem check_14_4 : ∀ i : Fin 32,Valid (mask 14 4 i) := by decide +kernel

theorem check_14_5 : ∀ i : Fin 32,Valid (mask 14 5 i) := by decide +kernel

theorem check_14_6 : ∀ i : Fin 32,Valid (mask 14 6 i) := by decide +kernel

theorem check_14_7 : ∀ i : Fin 32,Valid (mask 14 7 i) := by decide +kernel

theorem group_14 (b : Fin 8) : ∀ i : Fin 32,Valid (mask 14 b i) := by
  fin_cases b
  · exact check_14_0
  · exact check_14_1
  · exact check_14_2
  · exact check_14_3
  · exact check_14_4
  · exact check_14_5
  · exact check_14_6
  · exact check_14_7

end DagMixedFour
