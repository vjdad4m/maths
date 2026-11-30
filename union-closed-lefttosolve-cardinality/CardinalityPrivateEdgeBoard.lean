import CardinalityPrivateBipartiteArithmetic
import CardinalityThreeGateFiberObstructions
import Mathlib.Data.Finset.Sum

namespace UnionClosedBoundary
open Finset

variable {X E : Type*} [Fintype X] [Fintype E] [DecidableEq X] [DecidableEq E]

abbrev PrivateEdgeCoordinate (X E : Type*) := X ⊕ E

def privateEdgeTouched (edge : E→Finset X) (S : Finset (X)) : Finset (E) :=
  univ.filter (fun e => (edge e∩S).Nonempty)

def privateEdgeState (edge : E→Finset X) (S U : Finset (X)) : Finset (PrivateEdgeCoordinate X E) :=
  U.disjSum (privateEdgeTouched edge S)

def privateEdgePrivateSet (X E : Type*) [Fintype E] : Finset (PrivateEdgeCoordinate X E) :=
  (∅ : Finset (X)).disjSum (univ : Finset (E))

def privateEdgeGateSet (X E : Type*) [Fintype X] : Finset (PrivateEdgeCoordinate X E) :=
  (univ : Finset (X)).disjSum (∅ : Finset (E))

def privateEdgeGenerator (edge : E→Finset X) (i : X) : Finset (PrivateEdgeCoordinate X E) :=
  privateEdgeState edge {i} {i}

def privateEdgeModule (edge : E→Finset X) : Finset (Finset (PrivateEdgeCoordinate X E)) :=
  (univ : Finset (X)).image (privateEdgeGenerator edge)

def privateEdgeBoard (edge : E→Finset X) : Finset (Finset (PrivateEdgeCoordinate X E)) :=
  (((univ : Finset (X)).powerset).sigma (fun S =>
    (univ : Finset (X)).powerset.filter (S⊆·))).image
      (fun p => privateEdgeState edge p.1 p.2)

omit [Fintype X] [DecidableEq E] in
@[simp] theorem private_edge_state_gate (edge : E→Finset X) (S U : Finset (X)) (i : X) :
    Sum.inl i∈privateEdgeState edge S U ↔ i∈U := by simp [privateEdgeState]

omit [Fintype X] [DecidableEq E] in
@[simp] theorem private_edge_state_edge (edge : E→Finset X) (S U : Finset (X)) (e : E) :
    Sum.inr e∈privateEdgeState edge S U ↔ (edge e∩S).Nonempty := by simp [privateEdgeState,privateEdgeTouched]

omit [Fintype X] in
theorem private_edge_state_union (edge : E→Finset X) (S U P Q : Finset (X)) :
    privateEdgeState edge S U∪privateEdgeState edge P Q=privateEdgeState edge (S∪P) (U∪Q) := by
  ext z
  cases z with
  | inl i => simp
  | inr e =>
    simp only [mem_union,private_edge_state_edge,Finset.Nonempty,mem_inter]
    constructor
    · rintro (⟨x,xe,xs⟩|⟨x,xe,xp⟩)
      · exact ⟨x,xe,Or.inl xs⟩
      · exact ⟨x,xe,Or.inr xp⟩
    · rintro ⟨x,xe,xm⟩
      rcases xm with m|m
      · exact Or.inl ⟨x,xe,m⟩
      · exact Or.inr ⟨x,xe,m⟩

theorem private_edge_mem_board (edge : E→Finset X) (A : Finset (PrivateEdgeCoordinate X E)) :
    A∈privateEdgeBoard edge ↔ ∃ S U : Finset (X),S⊆U ∧ privateEdgeState edge S U=A := by
  constructor
  · intro a
    obtain ⟨p,h,e⟩ := mem_image.mp a
    exact ⟨p.1,p.2,(mem_filter.mp (mem_sigma.mp h).2).2,e⟩
  · rintro ⟨S,U,s,e⟩
    exact mem_image.mpr ⟨⟨S,U⟩,mem_sigma.mpr ⟨mem_powerset.mpr (subset_univ _),
      mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),s⟩⟩,e⟩

omit [Fintype X] [DecidableEq X] [DecidableEq E] in
theorem private_edge_private_card : (privateEdgePrivateSet X E).card=Fintype.card E := by
  simp [privateEdgePrivateSet]

omit [Fintype X] in
theorem private_edge_state_inter (edge : E→Finset X) (S U : Finset X) :
    privateEdgeState edge S U ∩ privateEdgePrivateSet X E =
      (∅ : Finset X).disjSum (privateEdgeTouched edge S) := by
  ext z
  cases z <;> simp [privateEdgeState,privateEdgePrivateSet]

/-- Each edge is counted in the imbalance if its endpoint set meets S. -/
def privateEdgeImbalance (edge : E→Finset X) (S : Finset X) : ℤ :=
  2*((privateEdgeTouched edge S).card:ℤ)-(Fintype.card E:ℤ)

omit [Fintype X] in
theorem private_edge_state_ordinary (edge : E→Finset X) (S U : Finset X) :
    gateImbalance (privateEdgePrivateSet X E) (privateEdgeState edge S U) =
      privateEdgeImbalance edge S := by
  simp [gateImbalance,private_edge_state_inter,private_edge_private_card,privateEdgeImbalance]

omit [Fintype X] in
theorem private_edge_state_score (edge : E→Finset X) (S U : Finset X) :
    memberBlockScore (privateEdgePrivateSet X E) (privateEdgeState edge S U) =
      privateEdgeImbalance edge S * (((privateEdgeTouched edge S).card:ℤ)+U.card) -
        ((Fintype.card E:ℤ)-(privateEdgeTouched edge S).card) := by
  rw [memberBlockScore_formula,private_edge_state_inter]
  simp only [card_disjSum,card_empty,zero_add,private_edge_private_card,privateEdgeState,Nat.cast_add]
  unfold privateEdgeImbalance
  ring

theorem private_edge_state_affine (edge : E→Finset X) (S U : Finset X) :
    4*((Fintype.card E:ℤ)+1+Fintype.card X)*privateEdgeImbalance edge S -
      4*(Fintype.card E:ℤ)-(Fintype.card X:ℤ)^2 ≤
      8*memberBlockScore (privateEdgePrivateSet X E) (privateEdgeState edge S U) := by
  have sz : U.card≤Fintype.card X := by simpa using card_le_card (subset_univ U)
  have hi : (U.card:ℤ)≤Fintype.card X := by exact_mod_cast sz
  rw [private_edge_state_score]
  exact private_score_affine_bound (Fintype.card E) (privateEdgeTouched edge S).card
    U.card (Fintype.card X) hi (Int.natCast_nonneg _)

omit [Fintype X] in
theorem private_edge_state_nonneg (edge : E→Finset X) (S U : Finset X)
    (pos : 0<privateEdgeImbalance edge S) :
    0≤memberBlockScore (privateEdgePrivateSet X E) (privateEdgeState edge S U) := by
  rw [private_edge_state_score]
  let D := privateEdgeImbalance edge S
  let T : ℤ := (privateEdgeTouched edge S).card
  have one : 1≤D := by omega
  have nn : 0≤T+(U.card:ℤ) := by unfold T; positivity
  have z := Int.mul_le_mul_of_nonneg_right one nn
  dsimp [D] at z
  change 0≤privateEdgeImbalance edge S*(T+(U.card:ℤ))-((Fintype.card E:ℤ)-T)
  unfold privateEdgeImbalance at z pos ⊢
  dsimp only [T] at z ⊢
  omega

/-- A selected subset is recovered when each unselected vertex
belongs to a wholly unselected private edge. -/
def privateEdgeRecoverable (edge : E→Finset X) (S : Finset X) : Prop :=
  ∀ x∉S,∃ e : E,x∈edge e ∧ Disjoint (edge e) S

omit [Fintype X] [DecidableEq E] in
theorem private_edge_state_recover (edge : E→Finset X) (S U T W : Finset X)
    (ss : privateEdgeRecoverable edge S) (tt : privateEdgeRecoverable edge T)
    (eq : privateEdgeState edge S U=privateEdgeState edge T W) : S=T ∧ U=W := by
  have gate : U=W := by
    ext i
    rw [←private_edge_state_gate edge S U i,eq,private_edge_state_gate]
  have h (A B C D : Finset X) (rb : privateEdgeRecoverable edge B)
      (same : privateEdgeState edge A C=privateEdgeState edge B D) : A⊆B := by
    intro i ia
    by_contra ib
    obtain ⟨e,ei,ds⟩ := rb i ib
    have on : Sum.inr e∈privateEdgeState edge A C :=
      (private_edge_state_edge edge A C e).mpr ⟨i,mem_inter.mpr ⟨ei,ia⟩⟩
    have z := (private_edge_state_edge edge B D e).mp (same ▸ on)
    rw [disjoint_iff_inter_eq_empty.mp ds] at z
    exact not_nonempty_empty z
  exact ⟨Subset.antisymm (h S T U W tt eq) (h T S W U ss eq.symm),gate⟩

#print axioms private_edge_state_affine
#print axioms private_edge_state_recover
end UnionClosedBoundary
