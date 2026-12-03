import DagMixedFourData
namespace DagMixedFour
set_option maxHeartbeats 0
set_option maxRecDepth 25000

theorem check_11_0 : ∀ i : Fin 32,Valid (mask 11 0 i) := by decide +kernel

theorem check_11_1 : ∀ i : Fin 32,Valid (mask 11 1 i) := by decide +kernel

theorem check_11_2 : ∀ i : Fin 32,Valid (mask 11 2 i) := by decide +kernel

theorem check_11_3 : ∀ i : Fin 32,Valid (mask 11 3 i) := by decide +kernel

theorem check_11_4 : ∀ i : Fin 32,Valid (mask 11 4 i) := by decide +kernel

theorem check_11_5 : ∀ i : Fin 32,Valid (mask 11 5 i) := by decide +kernel

theorem check_11_6 : ∀ i : Fin 32,Valid (mask 11 6 i) := by decide +kernel

theorem check_11_7 : ∀ i : Fin 32,Valid (mask 11 7 i) := by decide +kernel

theorem group_11 (b : Fin 8) : ∀ i : Fin 32,Valid (mask 11 b i) := by
  fin_cases b
  · exact check_11_0
  · exact check_11_1
  · exact check_11_2
  · exact check_11_3
  · exact check_11_4
  · exact check_11_5
  · exact check_11_6
  · exact check_11_7

end DagMixedFour
