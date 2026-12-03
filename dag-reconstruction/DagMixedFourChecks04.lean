import DagMixedFourData
namespace DagMixedFour
set_option maxHeartbeats 0
set_option maxRecDepth 25000

theorem check_04_0 : ∀ i : Fin 32,Valid (mask 4 0 i) := by decide +kernel

theorem check_04_1 : ∀ i : Fin 32,Valid (mask 4 1 i) := by decide +kernel

theorem check_04_2 : ∀ i : Fin 32,Valid (mask 4 2 i) := by decide +kernel

theorem check_04_3 : ∀ i : Fin 32,Valid (mask 4 3 i) := by decide +kernel

theorem check_04_4 : ∀ i : Fin 32,Valid (mask 4 4 i) := by decide +kernel

theorem check_04_5 : ∀ i : Fin 32,Valid (mask 4 5 i) := by decide +kernel

theorem check_04_6 : ∀ i : Fin 32,Valid (mask 4 6 i) := by decide +kernel

theorem check_04_7 : ∀ i : Fin 32,Valid (mask 4 7 i) := by decide +kernel

theorem group_04 (b : Fin 8) : ∀ i : Fin 32,Valid (mask 4 b i) := by
  fin_cases b
  · exact check_04_0
  · exact check_04_1
  · exact check_04_2
  · exact check_04_3
  · exact check_04_4
  · exact check_04_5
  · exact check_04_6
  · exact check_04_7

end DagMixedFour
