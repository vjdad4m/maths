import CardinalitySignedImageBudget

namespace UnionClosedBoundary
open Finset

def squareModuleGates : Finset (Fin 8) := {0,1,2,3}
def squareModuleCore : Finset (Fin 8) := {4,5,6,7}

def squareModuleSingle : Fin 4→Finset (Fin 8)
  | 0 => {0,4,7}
  | 1 => {1,4,5}
  | 2 => {2,5,6}
  | _ => {3,6,7}

def squareModuleAdjacent (i : Fin 4) : Finset (Fin 8) :=
  squareModuleSingle i ∪ squareModuleSingle (i+1)

def squareModuleDense : Finset (Finset (Fin 8)) :=
  {{0,2,4,5,6,7},{1,3,4,5,6,7},{0,1,2,4,5,6,7},{0,1,3,4,5,6,7},
    {0,2,3,4,5,6,7},{1,2,3,4,5,6,7},univ}

def squareModuleGenerators : Finset (Finset (Fin 8)) :=
  (univ:Finset (Fin 4)).image squareModuleSingle

theorem square_module_generator_decomposition :
    generatedFamily squareModuleGenerators =
      ({∅}:Finset (Finset (Fin 8)))∪(univ.image squareModuleSingle)∪
        (univ.image squareModuleAdjacent)∪squareModuleDense := by decide

set_option maxRecDepth 16000 in
theorem square_module_trace_shapes :
    (squareModuleGates.card=4) ∧
    (squareModuleCore.card=4) ∧
    (squareModuleGates∩squareModuleCore=∅) ∧
    (∀ i : Fin 4,
      (squareModuleSingle i∩squareModuleGates).card=1 ∧
      (squareModuleAdjacent i∩squareModuleGates).card=2 ∧
      (squareModuleSingle i∩squareModuleCore).card=2 ∧
      (squareModuleAdjacent i∩squareModuleCore).card=3) ∧
    (∀ i j : Fin 4,i≠j →
      (squareModuleSingle i∩squareModuleCore≠squareModuleSingle j∩squareModuleCore) ∧
      (squareModuleAdjacent i∩squareModuleCore≠squareModuleAdjacent j∩squareModuleCore)) ∧
    (∀ C∈squareModuleDense,C∩squareModuleCore=squareModuleCore) ∧
    (univ:Finset (Fin 8))∈squareModuleDense := by decide

def squareOrdinary (P : Finset (Fin 8)) : ℤ :=
  gateImbalance (univ:Finset (Fin 8)) P

def squareWeighted (P : Finset (Fin 8)) : ℤ :=
  memberBlockScore (univ:Finset (Fin 8)) P

def squareLocalBase (w : Finset (Fin 8)→ℤ) (Q : Finset (Fin 8)) : ℤ :=
  4*w Q+2*(∑ i:(Fin 4),w (Q∪squareModuleSingle i))+
    (∑ i:(Fin 4),w (Q∪squareModuleAdjacent i))

/-- Local bounds on a score function to be combined with the
signed-image multiplicity lemma. The input trace families are
never enumerated by these checks. -/
structure SquareModuleBudget (w : Finset (Fin 8)→ℤ) where
  emptyDeficit : ℤ
  singletonDeficit : ℤ
  imageDeficit : ℤ
  imageDeficitLarge : ℤ
  denseCreditTiny : ℤ
  fullCredit : ℤ
  emptyPos : 0≤emptyDeficit
  singlePos : 0≤singletonDeficit
  localBase : ∀ Q∈squareModuleGates.powerset,
    -(if Q=∅ then emptyDeficit else if Q.card=1 then singletonDeficit else 0)≤squareLocalBase w Q
  negative1 : ∀ i : Fin 4,
    (∑ P∈squareModuleGates.powerset.image (fun Q => Q∪squareModuleSingle i),
      signedImageDeficit (w P))≤imageDeficit
  negative1Large : ∀ i : Fin 4,
    (∑ P∈(squareModuleGates.powerset.filter (fun Q => 2≤Q.card)).image (fun Q => Q∪squareModuleSingle i),
      signedImageDeficit (w P))≤imageDeficitLarge
  positive2 : ∀ i : Fin 4,∀ Q∈squareModuleGates.powerset,0≤w (Q∪squareModuleAdjacent i)
  positiveDense : ∀ C∈squareModuleDense,∀ Q∈squareModuleGates.powerset,0≤w (Q∪C)
  tiny : ∀ Q∈squareModuleGates.powerset, Q.card≤1 →
    denseCreditTiny≤∑ P∈squareModuleDense.filter (fun C => Q⊆C),w P
  full : fullCredit≤w univ
  tinyBudget : emptyDeficit+4*singletonDeficit+8*imageDeficit≤4*denseCreditTiny
  largeBudget : 8*imageDeficitLarge≤4*fullCredit

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
def squareOrdinaryBudget : SquareModuleBudget squareOrdinary where
  emptyDeficit := 40
  singletonDeficit := 16
  imageDeficit := 2
  imageDeficitLarge := 0
  denseCreditTiny := 30
  fullCredit := 8
  emptyPos := by decide
  singlePos := by decide
  localBase := by decide
  negative1 := by decide
  negative1Large := by decide
  positive2 := by decide
  positiveDense := by decide
  tiny := by decide
  full := by decide
  tinyBudget := by decide
  largeBudget := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
def squareWeightedBudget : SquareModuleBudget squareWeighted where
  emptyDeficit := 92
  singletonDeficit := 40
  imageDeficit := 23
  imageDeficitLarge := 23
  denseCreditTiny := 209
  fullCredit := 64
  emptyPos := by decide
  singlePos := by decide
  localBase := by decide
  negative1 := by decide
  negative1Large := by decide
  positive2 := by decide
  positiveDense := by decide
  tiny := by decide
  full := by decide
  tinyBudget := by decide
  largeBudget := by decide

#print axioms squareOrdinaryBudget
#print axioms squareWeightedBudget
end UnionClosedBoundary
