import DagMixedFourData
namespace DagMixedFour
set_option maxHeartbeats 0
set_option maxRecDepth 25000

theorem check_10_0 : ∀ i : Fin 32,Valid (mask 10 0 i) := by decide +kernel

theorem check_10_1 : ∀ i : Fin 32,Valid (mask 10 1 i) := by decide +kernel

theorem check_10_2 : ∀ i : Fin 32,Valid (mask 10 2 i) := by decide +kernel

theorem check_10_3 : ∀ i : Fin 32,Valid (mask 10 3 i) := by decide +kernel

theorem check_10_4 : ∀ i : Fin 32,Valid (mask 10 4 i) := by decide +kernel

theorem check_10_5 : ∀ i : Fin 32,Valid (mask 10 5 i) := by decide +kernel

theorem check_10_6 : ∀ i : Fin 32,Valid (mask 10 6 i) := by decide +kernel

theorem check_10_7 : ∀ i : Fin 32,Valid (mask 10 7 i) := by decide +kernel

theorem group_10 (b : Fin 8) : ∀ i : Fin 32,Valid (mask 10 b i) := by
  fin_cases b
  · exact check_10_0
  · exact check_10_1
  · exact check_10_2
  · exact check_10_3
  · exact check_10_4
  · exact check_10_5
  · exact check_10_6
  · exact check_10_7

end DagMixedFour
