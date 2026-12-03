import NineteenBridgeAmbientCheck0
import NineteenBridgeAmbientCheck1
import NineteenBridgeAmbientCheck2
import NineteenBridgeAmbientCheck3
import NineteenBridgeAmbientCheck4
import NineteenBridgeAmbientCheck5
import NineteenBridgeAmbientCheck6
import NineteenBridgeAmbientCheck7
import NineteenBridgeAmbientCheck8
import NineteenBridgeAmbientCheck9

namespace CubicAttachment.NineteenBridge
open Finset SimpleGraph CubicLocalCut
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem ambient_cubic (m : Model) : ∀ w,(ambient m).degree w=3 := by
  fin_cases m
  · exact check_cubic0
  · exact check_cubic1
  · exact check_cubic2
  · exact check_cubic3
  · exact check_cubic4
  · exact check_cubic5
  · exact check_cubic6
  · exact check_cubic7
  · exact check_cubic8
  · exact check_cubic9
  · exact check_cubic10
  · exact check_cubic11
  · exact check_cubic12
  · exact check_cubic13
  · exact check_cubic14
  · exact check_cubic15
  · exact check_cubic16
  · exact check_cubic17
  · exact check_cubic18
  · exact check_cubic19
  · exact check_cubic20
  · exact check_cubic21
  · exact check_cubic22
  · exact check_cubic23
  · exact check_cubic24
  · exact check_cubic25
  · exact check_cubic26
  · exact check_cubic27
  · exact check_cubic28

private theorem tri_check (m : Model) : ∀ a b : X,(ambient m).Adj a b→(ambMasks m a &&& ambMasks m b)=0 := by
  fin_cases m
  · exact check_tri0
  · exact check_tri1
  · exact check_tri2
  · exact check_tri3
  · exact check_tri4
  · exact check_tri5
  · exact check_tri6
  · exact check_tri7
  · exact check_tri8
  · exact check_tri9
  · exact check_tri10
  · exact check_tri11
  · exact check_tri12
  · exact check_tri13
  · exact check_tri14
  · exact check_tri15
  · exact check_tri16
  · exact check_tri17
  · exact check_tri18
  · exact check_tri19
  · exact check_tri20
  · exact check_tri21
  · exact check_tri22
  · exact check_tri23
  · exact check_tri24
  · exact check_tri25
  · exact check_tri26
  · exact check_tri27
  · exact check_tri28

private theorem parent_ok (m : Model) : ∀ a : X,a≠0→(ambient m).Adj a (ambParent m a) ∧ ambLevel m (ambParent m a)<ambLevel m a := by
  fin_cases m
  · exact check_parent0
  · exact check_parent1
  · exact check_parent2
  · exact check_parent3
  · exact check_parent4
  · exact check_parent5
  · exact check_parent6
  · exact check_parent7
  · exact check_parent8
  · exact check_parent9
  · exact check_parent10
  · exact check_parent11
  · exact check_parent12
  · exact check_parent13
  · exact check_parent14
  · exact check_parent15
  · exact check_parent16
  · exact check_parent17
  · exact check_parent18
  · exact check_parent19
  · exact check_parent20
  · exact check_parent21
  · exact check_parent22
  · exact check_parent23
  · exact check_parent24
  · exact check_parent25
  · exact check_parent26
  · exact check_parent27
  · exact check_parent28

theorem piece_single_exit (m : Model) : crossing (ambient m) piece=1 := by
  fin_cases m
  · exact check_exit0
  · exact check_exit1
  · exact check_exit2
  · exact check_exit3
  · exact check_exit4
  · exact check_exit5
  · exact check_exit6
  · exact check_exit7
  · exact check_exit8
  · exact check_exit9
  · exact check_exit10
  · exact check_exit11
  · exact check_exit12
  · exact check_exit13
  · exact check_exit14
  · exact check_exit15
  · exact check_exit16
  · exact check_exit17
  · exact check_exit18
  · exact check_exit19
  · exact check_exit20
  · exact check_exit21
  · exact check_exit22
  · exact check_exit23
  · exact check_exit24
  · exact check_exit25
  · exact check_exit26
  · exact check_exit27
  · exact check_exit28

private theorem same_internal_edges (m : Model) : ∀ a b : W,(ambient m).Adj (inside a).val (inside b).val ↔ (model m).Adj a b := by
  fin_cases m
  · exact check_inside0
  · exact check_inside1
  · exact check_inside2
  · exact check_inside3
  · exact check_inside4
  · exact check_inside5
  · exact check_inside6
  · exact check_inside7
  · exact check_inside8
  · exact check_inside9
  · exact check_inside10
  · exact check_inside11
  · exact check_inside12
  · exact check_inside13
  · exact check_inside14
  · exact check_inside15
  · exact check_inside16
  · exact check_inside17
  · exact check_inside18
  · exact check_inside19
  · exact check_inside20
  · exact check_inside21
  · exact check_inside22
  · exact check_inside23
  · exact check_inside24
  · exact check_inside25
  · exact check_inside26
  · exact check_inside27
  · exact check_inside28

theorem ambient_tri (m : Model) : ∀ a b c,(ambient m).Adj a b→(ambient m).Adj a c→¬(ambient m).Adj b c := by
  intro a b c ab ac bc
  have h := congrArg (fun x : ℕ=>x.testBit c.val) (tri_check m a b ab)
  rw [Nat.testBit_and,raw_of_adj m a c ac,raw_of_adj m b c bc] at h
  simp at h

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
end CubicAttachment.NineteenBridge
