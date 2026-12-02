import OrientationSemantics

namespace PlanarObstructionData
open Finset
open Std.Sat Std.Tactic.BVDecide.LRAT.Internal
open PlanarCertificates
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def ruleIdx (i : Fin 1854) : Fin 166 :=
  if h : i.val<1680 then ⟨i.val/16,by omega⟩
  else if h' : i.val<1750 then ⟨105+(i.val-1680)/2,by omega⟩
  else ⟨140+(i.val-1750)/4,by have p := i.isLt; omega⟩

def clauseIdx (i : Fin 1854) : ℕ :=
  if i.val<1680 then i.val%16
  else if i.val<1750 then (i.val-1680)%2
  else (i.val-1750)%4

private theorem rule_size : ∀ i : Fin 166,
    (ruleClauses (rules i)).length=(if i.val<105 then 16 else if i.val<140 then 2 else 4) := by decide

private theorem clause_ok (i : Fin 1854) :
    clauseIdx i<(ruleClauses (rules (ruleIdx i))).length := by
  rw [rule_size]
  by_cases h : i.val<1680
  · have D : i.val/16<105 := by omega
    simpa [clauseIdx,ruleIdx,h,D] using Nat.mod_lt i.val (by decide : 0<16)
  · by_cases j : i.val<1750
    · have h1 : ¬105+(i.val-1680)/2 <105 := by omega
      have h2 : 105+(i.val-1680)/2 <140 := by omega
      simpa [clauseIdx,ruleIdx,h,j,h1,h2] using Nat.mod_lt (i.val-1680) (by decide : 0<2)
    · have h1 : ¬140+(i.val-1750)/4 <105 := by omega
      have h2 : ¬140+(i.val-1750)/4 <140 := by omega
      simpa [clauseIdx,ruleIdx,h,j,h1,h2] using Nat.mod_lt (i.val-1750) (by decide : 0<4)

def indexedInput (i : ℕ) : List (Literal (PosFin 36)) :=
  if h : i<1854 then
    let j : Fin 1854 := ⟨i,h⟩
    ((ruleClauses (rules (ruleIdx j)))[clauseIdx j]'(clause_ok j)).map intLit
  else []

theorem indexedSat (p : V→Point) (hp : Generic p) (nc : NoCross p) :
    ∀ i<1854,CNF.Clause.eval (assign p) (indexedInput i)=true := by
  intro i hi
  unfold indexedInput
  rw [dif_pos hi]
  dsimp only
  exact clause_valid p hp nc _ _ (List.getElem_mem (clause_ok ⟨i,hi⟩))

#print axioms indexedSat
end PlanarObstructionData
