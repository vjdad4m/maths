import CographSpectralOrder
import LapRayleighSubgraph

open Finset Matrix Polynomial SimpleGraph
namespace CographSpectrum
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def pathFour : SimpleGraph (Fin 4) where
  Adj i j := CographStructure1816.Consecutive i j
  symm := by
    constructor
    intro i j h
    exact h.symm
  loopless := by
    constructor
    intro i h
    change i.val+1=i.val ∨ i.val+1=i.val at h
    omega

instance : DecidableRel pathFour.Adj := fun i j=>by
  change Decidable (i.val+1=j.val ∨ j.val+1=i.val)
  infer_instance

def pathFourProbe (i : Fin 4) : ℝ := ![1,-2,2,-1] i

theorem path_four_probe_norm : pathFourProbe ⬝ᵥ pathFourProbe=10 := by
  norm_num [dotProduct,Fin.sum_univ_succ,pathFourProbe]

theorem path_four_probe_energy :
    pathFourProbe ⬝ᵥ ((pathFour.lapMatrix ℝ).mulVec pathFourProbe)=34 := by
  rw [←Matrix.toLinearMap₂'_apply',pathFour.lapMatrix_toLinearMap₂' ℝ]
  norm_num [Fin.sum_univ_succ,pathFour,pathFourProbe,CographStructure1816.Consecutive]

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem lap_bound_of_four_path (e : Fin 4 ↪ V)
    (edges : ∀ i j,pathFour.Adj i j → G.Adj (e i) (e j))
    (s : ℝ) (upper : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤s) : (17/5:ℝ)≤s := by
  have b := LapComplement.rayleigh_bound_subgraph pathFour G e edges s upper pathFourProbe
  rw [path_four_probe_norm,path_four_probe_energy] at b
  linarith

theorem lap_le_three_is_cograph
    (upper : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤3) :
    IsCograph G := by
  rintro ⟨e,he⟩
  have p := lap_bound_of_four_path G e (fun i j h=>(he i j).mpr h) 3 upper
  norm_num at p

#print axioms lap_le_three_is_cograph
end CographSpectrum
