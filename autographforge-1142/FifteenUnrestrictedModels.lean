import CommonNeighborFingerprint
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Tactic.FinCases

namespace CubicAttachment.FifteenUnrestricted
open Finset SimpleGraph
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

/-! Ten canonical fifteen-vertex bridge-bearing one-exit pieces. -/
abbrev W := Fin 15
abbrev Model := Fin 10

private def masks : Model→W→ℕ := ![![268,276,35,193,194,196,56,56,8195,7168,16896,25088,25088,6400,7168],![268,304,81,97,134,138,140,112,8195,7168,16896,25088,25088,6400,7168],![268,304,81,161,134,74,164,88,8195,7168,16896,25088,25088,6400,7168],![268,304,81,193,134,194,44,56,8195,7168,16896,25088,25088,6400,7168],![112,56,56,70,7,7,8201,1792,6272,6272,24704,8960,17152,3136,5120],![112,56,56,70,7,7,4105,1792,6272,20608,24704,24832,832,3072,3584],![112,56,56,70,7,7,2057,1792,6272,20608,24704,16704,8960,5120,3584],![112,56,56,70,7,7,1033,1792,12416,12416,16576,28672,2816,2816,3072],![112,56,56,70,7,7,2057,1792,12416,20608,24704,12352,2816,3328,1536],![112,56,56,70,7,7,16393,14336,7168,7168,8960,896,896,17536,8256]]
def root : Model→W := ![10,10,10,10,14,13,13,14,14,14]
def sideSize : Model→ℕ := ![9,9,9,9,7,7,7,7,7,7]
def bridgeLeft : Model→W := ![8,8,8,8,6,6,6,6,6,6]
def bridgeRight : Model→W := ![13,13,13,13,13,12,11,10,11,14]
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

private def shore (m : Model) (v : W) : Bool := decide (v.val<sideSize m)

private theorem ordinary_edge_stays (m : Model) : ∀ a b : W,(model m).Adj a b→
    s(a,b)≠s(bridgeLeft m,bridgeRight m)→shore m a=shore m b := by fin_cases m <;> decide

theorem internal_bridge_adj (m : Model) : (model m).Adj (bridgeLeft m) (bridgeRight m) := by
  fin_cases m <;> decide

theorem internal_bridge (m : Model) : (model m).IsBridge s(bridgeLeft m,bridgeRight m) := by
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨w⟩
  have stay {a b : W} (p : ((model m).deleteEdges {s(bridgeLeft m,bridgeRight m)}).Walk a b) :
      shore m a=shore m b := by
    induction p with
    | nil => rfl
    | cons h p ih =>
      have e := SimpleGraph.deleteEdges_adj.mp h
      exact (ordinary_edge_stays m _ _ e.1 (by simpa using e.2)).trans ih
  have ne : shore m (bridgeLeft m)≠shore m (bridgeRight m) := by fin_cases m <;> decide
  exact ne (stay w)

private def key (m : Model) : ℕ×ℕ×ℕ :=
  ((CommonNeighbor.signature (model m)).1,(CommonNeighbor.signature (model m)).2,
    CommonNeighbor.localScore (model m) (root m))
private def keys : Model→ℕ×ℕ×ℕ := ![(288, 0, 12),(288, 1, 12),(272, 3, 12),(280, 1, 12),(280, 2, 8),(280, 1, 10),(272, 2, 8),(296, 1, 8),(288, 1, 10),(296, 0, 8)]

private theorem key_values (m : Model) : key m=keys m := by fin_cases m <;> decide

private theorem iso_root {m n : Model} (F : model m ≃g model n) : F (root m)=root n := by
  have d := F.degree_eq (root m)
  rw [model_degree,model_degree,if_pos rfl] at d
  by_contra hn
  simp [hn] at d

theorem distinct_models {m n : Model} (ne : m≠n) : IsEmpty (model m ≃g model n) := by
  constructor
  intro F
  have E := CommonNeighbor.signature_iso F
  have V := CommonNeighbor.localScore_iso F (root m)
  rw [iso_root F] at V
  have K : key m=key n := by simp only [key,E,V]
  rw [key_values,key_values] at K
  exact ne ((by decide : Function.Injective keys) K)

#print axioms internal_bridge
#print axioms distinct_models

end CubicAttachment.FifteenUnrestricted
