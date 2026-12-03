import DagMixedFourData
namespace DagMixedFour
set_option maxHeartbeats 0
set_option maxRecDepth 25000

theorem check_08_0 : ∀ i : Fin 32,Valid (mask 8 0 i) := by decide +kernel

theorem check_08_1 : ∀ i : Fin 32,Valid (mask 8 1 i) := by decide +kernel

theorem check_08_2 : ∀ i : Fin 32,Valid (mask 8 2 i) := by decide +kernel

theorem check_08_3 : ∀ i : Fin 32,Valid (mask 8 3 i) := by decide +kernel

theorem check_08_4 : ∀ i : Fin 32,Valid (mask 8 4 i) := by decide +kernel

theorem check_08_5 : ∀ i : Fin 32,Valid (mask 8 5 i) := by decide +kernel

theorem check_08_6 : ∀ i : Fin 32,Valid (mask 8 6 i) := by decide +kernel

theorem check_08_7 : ∀ i : Fin 32,Valid (mask 8 7 i) := by decide +kernel

theorem group_08 (b : Fin 8) : ∀ i : Fin 32,Valid (mask 8 b i) := by
  fin_cases b
  · exact check_08_0
  · exact check_08_1
  · exact check_08_2
  · exact check_08_3
  · exact check_08_4
  · exact check_08_5
  · exact check_08_6
  · exact check_08_7

end DagMixedFour
