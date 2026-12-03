import ForkBridgeCertificates
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-! The explicit twenty-one-vertex two-bridge splice witnesses. -/
namespace CubicAttachment.TwentyOneTwoBridge
open Finset SimpleGraph
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000


abbrev W := Fin 21
abbrev Model := Fin 4

private def masks : Model→W→ℕ := ![![280,292,74,133,161,82,164,88,8195,7168,541184,25088,25088,6400,7168,458752,1081344,1605632,1605632,394240,458752],![280,292,74,133,161,82,164,88,1048579,530432,534528,17920,98816,164864,198656,274432,282624,286720,229376,1050112,524544],![280,292,74,133,161,82,164,88,1048579,530432,548864,41472,82432,134144,267264,198656,299008,303104,212992,1050112,524544],![280,292,74,133,161,82,164,88,1048579,530432,565248,25088,82432,134144,268288,197632,299008,303104,212992,1050112,524544]]
def root : Model→W := ![16,20,20,20]
def bit (m : Model) (a b : W) : Bool := (masks m a).testBit b.val

def model (m : Model) : SimpleGraph W where
  Adj a b := bit m a b=true
  symm := ⟨by have e : ∀ a b,bit m a b=bit m b a := by fin_cases m <;> decide
              intro a b h; exact e a b ▸ h⟩
  loopless := ⟨by have e : ∀ a,bit m a a=false := by fin_cases m <;> decide
                  intro a h; rw [e a] at h; contradiction⟩

instance (m : Model) : DecidableRel (model m).Adj :=
  fun a b => inferInstanceAs (Decidable (bit m a b=true))

theorem model_degree (m : Model) : ∀ v : W,(model m).degree v=if v=root m then 2 else 3 := by
  fin_cases m <;> decide


def connectors (m : Model) : Fin 2→W×W := ![![(8, 13),(10, 19)],![(8, 20),(19, 20)],![(8, 20),(19, 20)],![(8, 20),(19, 20)]] m

private def cutOrder (m : Model) : Fin 2→ℕ := ![![9,15],![9,20],![9,20],![9,20]] m

private def cutColor (m : Model) (i : Fin 2) (x : W) : Bool :=
  if m=0 then decide (x.val<cutOrder m i)
  else if i=0 then decide (x.val<9) else decide (9≤x.val ∧ x.val<20)

theorem connector_adj (m : Model) (i : Fin 2) :
    (model m).Adj (connectors m i).1 (connectors m i).2 := by fin_cases m <;> fin_cases i <;> decide

theorem connector_bridge (m : Model) (i : Fin 2) :
    (model m).IsBridge s((connectors m i).1,(connectors m i).2) := by
  apply BranchAssembly.cut_isBridge (cutColor m i)
  · fin_cases m <;> fin_cases i <;> decide
  · fin_cases m <;> fin_cases i <;> decide

theorem connectors_distinct (m : Model) :
    s((connectors m 0).1,(connectors m 0).2)≠s((connectors m 1).1,(connectors m 1).2) := by
  fin_cases m <;> decide

#print axioms connector_bridge
end CubicAttachment.TwentyOneTwoBridge
