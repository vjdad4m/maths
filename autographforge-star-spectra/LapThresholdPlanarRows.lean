import LapThresholdPlanarity
import LapDegreeThresholdClique

open Matrix Polynomial SimpleGraph
namespace LapComplement

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem row5024 (h : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a<4) :
    G.CliqueFree 4 := (row5025 G h).1

theorem row5026 (h : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a<4) :
    Planar G ∧ G.CliqueFree 4 := ⟨planar_of_lap_lt_four G h,row5024 G h⟩

theorem row5027 (h : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a<4) :
    Planar G ∧ ClawFreeTree.ClawFree G := ⟨planar_of_lap_lt_four G h,(row5025 G h).2⟩

theorem row5028 (h : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a<4) :
    G.maxDegree≤3 ∧ G.CliqueFree 4 := ⟨(row5029 G h).1,row5024 G h⟩

theorem row5030 [Nonempty V]
    (h : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a<4) :
    ¬G.IsRegularOfDegree 3 := by
  intro reg
  obtain ⟨v⟩ := ‹Nonempty V›
  exact (by have bound := degree_le_two_of_lap_lt_four G h v
            rw [reg v] at bound
            omega)

#print axioms row5026
#print axioms row5027
#print axioms row5030
end LapComplement
