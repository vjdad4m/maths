import EulerianGridGraph
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset

namespace EulerianGrid
open Finset SimpleGraph
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

private def tips : Fin 8→(Fin 6×Fin 6)×(Fin 6×Fin 6) :=
  ![((0,1),(0,2)),((0,3),(0,4)),((5,1),(5,2)),((5,3),(5,4)),
    ((1,0),(2,0)),((3,0),(4,0)),((1,5),(2,5)),((3,5),(4,5))]

def attachment (i : Fin 8) (b : Bool) : Fin 6×Fin 6 := if b then (tips i).2 else (tips i).1

def extra (i : Fin 8) (b : Bool) : V :=
  ⟨36+2*i.val+b.toNat,by have h := i.isLt; cases b <;> simp <;> omega⟩

theorem extra_inj : Function.Injective (fun q : Fin 8×Bool=>extra q.1 q.2) := by decide +kernel
theorem extra_outside (i : Fin 8) (b : Bool) : 36≤(extra i b).val := by
  change 36≤36+2*i.val+b.toNat
  omega
theorem grid_inside (r c : Fin 6) : (grid r c).val<36 := by
  change 6*r.val+c.val<36
  have h := r.isLt
  have q := c.isLt
  omega

theorem attached : ∀ i b,G.Adj (grid (attachment i b).1 (attachment i b).2) (extra i b) := by
  decide +kernel
theorem extra_adj : ∀ i,G.Adj (extra i false) (extra i true) := by decide +kernel

def working (R C : Finset (Fin 6)) : Finset (Fin 8) :=
  univ.filter fun i=>∃ b : Bool,attachment i b∉(R×ˢ C)

private def mask (m : Fin 64) : Finset (Fin 6) :=
  univ.filter fun i=>m.val.testBit i.val

private theorem all_masks : ∀ S : Finset (Fin 6),∃ m : Fin 64,mask m=S := by
  decide +kernel

private theorem masks_work : ∀ r c : Fin 64,(mask r).card≤4 → (mask c).card≤4 →
    4≤(working (mask r) (mask c)).card := by
  intro r
  fin_cases r <;> decide +kernel

theorem at_least_four_paths (R C : Finset (Fin 6)) (r : R.card≤4) (c : C.card≤4) :
    4≤(working R C).card := by
  obtain ⟨i,hi⟩ := all_masks R
  obtain ⟨j,hj⟩ := all_masks C
  rw [←hi,←hj]
  exact masks_work i j (hi.symm ▸ r) (hj.symm ▸ c)

#print axioms at_least_four_paths
end EulerianGrid
