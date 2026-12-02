import FifteenUnrestrictedModels
import CubicLocalCut

/-! Explicit connected, cubic, triangle-free ambient witnesses for all ten types. -/
namespace CubicAttachment.FifteenUnrestricted
open Finset SimpleGraph CubicLocalCut
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

abbrev X := Fin 22

private def ambMasks : Model→X→ℕ := ![![268,276,35,193,194,196,56,56,8195,7168,2114048,25088,25088,6400,7168,3670016,1835008,1835008,2293760,229376,229376,295936],![268,304,81,97,134,138,140,112,8195,7168,2114048,25088,25088,6400,7168,3670016,1835008,1835008,2293760,229376,229376,295936],![268,304,81,161,134,74,164,88,8195,7168,2114048,25088,25088,6400,7168,3670016,1835008,1835008,2293760,229376,229376,295936],![268,304,81,193,134,194,44,56,8195,7168,2114048,25088,25088,6400,7168,3670016,1835008,1835008,2293760,229376,229376,295936],![112,56,56,70,7,7,8201,1792,6272,6272,24704,8960,17152,3136,2102272,3670016,1835008,1835008,2293760,229376,229376,311296],![112,56,56,70,7,7,4105,1792,6272,20608,24704,24832,832,2100224,3584,3670016,1835008,1835008,2293760,229376,229376,303104],![112,56,56,70,7,7,2057,1792,6272,20608,24704,16704,8960,2102272,3584,3670016,1835008,1835008,2293760,229376,229376,303104],![112,56,56,70,7,7,1033,1792,12416,12416,16576,28672,2816,2816,2100224,3670016,1835008,1835008,2293760,229376,229376,311296],![112,56,56,70,7,7,2057,1792,12416,20608,24704,12352,2816,3328,2098688,3670016,1835008,1835008,2293760,229376,229376,311296],![112,56,56,70,7,7,16393,14336,7168,7168,8960,896,896,17536,2105408,3670016,1835008,1835008,2293760,229376,229376,311296]]
private def ambParent : Model→X→X := ![![0,2,0,0,1,2,3,3,0,11,9,13,13,8,11,21,18,18,21,15,15,10],![0,8,0,0,2,3,2,4,0,11,9,13,13,8,11,21,18,18,21,15,15,10],![0,8,0,0,2,3,2,3,0,11,9,13,13,8,11,21,18,18,21,15,15,10],![0,8,0,0,2,6,2,3,0,11,9,13,13,8,11,21,18,18,21,15,15,10],![0,4,4,6,0,0,0,10,11,11,13,13,14,6,10,21,18,18,21,15,15,14],![0,4,4,6,0,0,0,8,12,12,7,8,6,11,9,21,18,18,21,15,15,13],![0,4,4,6,0,0,0,8,11,14,14,6,8,12,11,21,18,18,21,15,15,13],![0,4,4,6,0,0,0,10,7,7,6,14,8,8,10,21,18,18,21,15,15,14],![0,4,4,6,0,0,0,8,12,12,13,6,11,11,9,21,18,18,21,15,15,14],![0,4,4,6,0,0,0,13,10,10,13,7,7,14,6,21,18,18,21,15,15,14]]
private def ambLevel : Model→X→ℕ := ![![0,2,1,1,3,2,2,2,1,4,5,3,3,2,4,7,8,8,7,8,8,6],![0,2,1,1,2,2,2,3,1,4,5,3,3,2,4,7,8,8,7,8,8,6],![0,2,1,1,2,2,2,2,1,4,5,3,3,2,4,7,8,8,7,8,8,6],![0,2,1,1,2,3,2,2,1,4,5,3,3,2,4,7,8,8,7,8,8,6],![0,2,2,2,1,1,1,4,4,4,3,3,5,2,4,6,7,7,6,7,7,5],![0,2,2,2,1,1,1,4,3,3,5,4,2,5,4,7,8,8,7,8,8,6],![0,2,2,2,1,1,1,4,3,4,4,2,4,5,3,7,8,8,7,8,8,6],![0,2,2,2,1,1,1,3,4,4,2,4,5,5,3,5,6,6,5,6,6,4],![0,2,2,2,1,1,1,5,4,4,4,2,3,3,5,7,8,8,7,8,8,6],![0,2,2,2,1,1,1,4,5,5,4,5,5,3,2,4,5,5,4,5,5,3]]
private def ambBit (m : Model) (a b : X) : Bool := (ambMasks m a).testBit b.val

def ambient (m : Model) : SimpleGraph X where
  Adj a b := ambBit m a b=true
  symm := ⟨by have e : ∀ a b,ambBit m a b=ambBit m b a := by fin_cases m <;> decide
              intro a b h; exact e a b ▸ h⟩
  loopless := ⟨by have e : ∀ a,ambBit m a a=false := by fin_cases m <;> decide
                  intro a h; rw [e a] at h; contradiction⟩

instance (m : Model) : DecidableRel (ambient m).Adj :=
  fun a b => inferInstanceAs (Decidable (ambBit m a b=true))

theorem ambient_cubic (m : Model) : ∀ w,(ambient m).degree w=3 := by fin_cases m <;> decide
theorem ambient_tri (m : Model) : ∀ a b c,(ambient m).Adj a b→(ambient m).Adj a c→¬(ambient m).Adj b c := by
  fin_cases m <;> decide

private theorem parent_ok (m : Model) : ∀ a : X,a≠0→
    (ambient m).Adj a (ambParent m a) ∧ ambLevel m (ambParent m a)<ambLevel m a := by
  fin_cases m <;> decide

private theorem reach_zero (m : Model) (a : X) : (ambient m).Reachable a 0 := by
  induction n : ambLevel m a using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases q : a=0
    · subst a; exact SimpleGraph.Reachable.rfl
    · obtain ⟨ad,lt⟩ := parent_ok m a q
      exact ad.reachable.trans (ih _ (n ▸ lt) _ rfl)

theorem ambient_connected (m : Model) : (ambient m).Connected := by
  constructor
  intro a b
  exact (reach_zero m a).trans (reach_zero m b).symm

def piece : Finset X := univ.filter (fun v=>v.val<15)
theorem piece_size : piece.card=15 := by decide
theorem piece_single_exit (m : Model) : crossing (ambient m) piece=1 := by fin_cases m <;> decide

private def inside (a : W) : (piece : Set X) := ⟨⟨a.val,by omega⟩,by simp [piece,a.isLt]⟩

private def insideEquiv : W ≃ (piece : Set X) where
  toFun := inside
  invFun x := ⟨x.val.val,by simpa [piece] using x.property⟩
  left_inv a := Fin.ext rfl
  right_inv a := Subtype.ext (Fin.ext rfl)

private theorem same_internal_edges (m : Model) : ∀ a b : W,
    (ambient m).Adj (inside a).val (inside b).val ↔ (model m).Adj a b := by fin_cases m <;> decide

def piece_iso (m : Model) : model m ≃g (ambient m).induce (piece : Set X) where
  toEquiv := insideEquiv
  map_rel_iff' := same_internal_edges m _ _

theorem piece_internal_bridge (m : Model) :
    ((ambient m).induce (piece : Set X)).IsBridge
      s(piece_iso m (bridgeLeft m),piece_iso m (bridgeRight m)) := by
  apply SimpleGraph.isBridge_iff_forall_walk_mem_edges.mpr
  intro p
  let q := p.map (piece_iso m).symm.toHom
  let q' : (model m).Walk (bridgeLeft m) (bridgeRight m) := q.copy (by simp) (by simp)
  have E := SimpleGraph.isBridge_iff_forall_walk_mem_edges.mp (internal_bridge m) q'
  change s(bridgeLeft m,bridgeRight m) ∈ (q.copy _ _).edges at E
  rw [SimpleGraph.Walk.edges_copy] at E
  change s(bridgeLeft m,bridgeRight m) ∈ (p.map (piece_iso m).symm.toHom).edges at E
  rw [SimpleGraph.Walk.edges_map] at E
  obtain ⟨e,he,eq⟩ := List.mem_map.mp E
  have K : Sym2.map (piece_iso m).symm.toHom e =
      Sym2.map (piece_iso m).symm.toHom s(piece_iso m (bridgeLeft m),piece_iso m (bridgeRight m)) := by
    simpa using eq
  have eq' := (Sym2.map.injective (piece_iso m).symm.injective) K
  exact eq' ▸ he

theorem piece_internal_bridge_adj (m : Model) :
    ((ambient m).induce (piece : Set X)).Adj (piece_iso m (bridgeLeft m)) (piece_iso m (bridgeRight m)) :=
  (piece_iso m).map_rel_iff.mpr (internal_bridge_adj m)

#print axioms ambient_connected
#print axioms piece_iso
#print axioms piece_single_exit
#print axioms piece_internal_bridge
end CubicAttachment.FifteenUnrestricted
