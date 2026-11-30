import CardinalityPrivateBipartiteArithmetic
import CardinalityPrivateCliqueGeometry

namespace UnionClosedBoundary
open Finset

abbrev BipVertex (a b : ℕ) := Fin a ⊕ Fin b
abbrev BipEdge (a b : ℕ) := Fin a × Fin b
abbrev BipCoordinate (a b : ℕ) := BipVertex a b ⊕ BipEdge a b

def bipTouched (a b : ℕ) (S : Finset (BipVertex a b)) : Finset (BipEdge a b) :=
  univ.filter (fun e => Sum.inl e.1∈S ∨ Sum.inr e.2∈S)

def bipState (a b : ℕ) (S U : Finset (BipVertex a b)) : Finset (BipCoordinate a b) :=
  U.disjSum (bipTouched a b S)

def bipPrivateSet (a b : ℕ) : Finset (BipCoordinate a b) :=
  (∅:Finset (BipVertex a b)).disjSum (univ:Finset (BipEdge a b))

def bipGateSet (a b : ℕ) : Finset (BipCoordinate a b) :=
  (univ:Finset (BipVertex a b)).disjSum (∅:Finset (BipEdge a b))

def bipGenerator (a b : ℕ) (i : BipVertex a b) : Finset (BipCoordinate a b) :=
  bipState a b {i} {i}

def bipModule (a b : ℕ) : Finset (Finset (BipCoordinate a b)) :=
  (univ:Finset (BipVertex a b)).image (bipGenerator a b)

def bipBoard (a b : ℕ) : Finset (Finset (BipCoordinate a b)) :=
  (((univ:Finset (BipVertex a b)).powerset).sigma (fun S =>
    (univ:Finset (BipVertex a b)).powerset.filter (S⊆·))).image (fun p => bipState a b p.1 p.2)

@[simp] theorem bip_state_gate (a b : ℕ) (S U : Finset (BipVertex a b)) (i : BipVertex a b) :
    Sum.inl i∈bipState a b S U↔ i∈U := by simp [bipState]

@[simp] theorem bip_state_edge (a b : ℕ) (S U : Finset (BipVertex a b)) (e : BipEdge a b) :
    Sum.inr e∈bipState a b S U↔ Sum.inl e.1∈S ∨ Sum.inr e.2∈S := by simp [bipState,bipTouched]

theorem bip_state_union (a b : ℕ) (S U P Q : Finset (BipVertex a b)) :
    bipState a b S U∪bipState a b P Q=bipState a b (S∪P) (U∪Q) := by
  ext z
  cases z with
  | inl i => simp
  | inr e => simp only [mem_union,bip_state_edge]; tauto

theorem bip_mem_board (a b : ℕ) (A : Finset (BipCoordinate a b)) :
    A∈bipBoard a b↔∃ S U : Finset (BipVertex a b),S⊆U ∧ bipState a b S U=A := by
  constructor
  · intro m
    obtain ⟨p,h,e⟩ := mem_image.mp m
    exact ⟨p.1,p.2,(mem_filter.mp (mem_sigma.mp h).2).2,e⟩
  · rintro ⟨S,U,s,e⟩
    exact mem_image.mpr ⟨⟨S,U⟩,mem_sigma.mpr ⟨mem_powerset.mpr (subset_univ _),
      mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),s⟩⟩,e⟩

theorem bip_private_card (a b : ℕ) : (bipPrivateSet a b).card=a*b := by
  simp [bipPrivateSet,BipEdge]

theorem bip_touched_card (a b : ℕ) (S : Finset (BipVertex a b)) :
    ((bipTouched a b S).card:ℤ)=(a:ℤ)*(b:ℤ)-bipPrivateMissing a b S.toLeft.card S.toRight.card := by
  classical
  let E := (univ:Finset (BipEdge a b)).filter (fun e => ¬(Sum.inl e.1∈S ∨ Sum.inr e.2∈S))
  have eq : E=((univ:Finset (Fin a))\S.toLeft) ×ˢ ((univ:Finset (Fin b))\S.toRight) := by
    ext e
    simp only [E,mem_filter,mem_univ,true_and,mem_product,mem_sdiff,mem_toLeft,mem_toRight]
    tauto
  have missing : E.card=(a-S.toLeft.card)*(b-S.toRight.card) := by
    rw [eq,card_product,card_sdiff_of_subset (subset_univ _),card_sdiff_of_subset (subset_univ _)]
    simp only [card_univ,Fintype.card_fin]
  have sumParts := card_filter_add_card_filter_not (s:=(univ:Finset (BipEdge a b)))
    (p:=fun e => Sum.inl e.1∈S ∨ Sum.inr e.2∈S)
  change (bipTouched a b S).card+E.card=(univ:Finset (BipEdge a b)).card at sumParts
  have p : (univ:Finset (BipEdge a b)).card=a*b := by simp [BipEdge]
  rw [missing,p] at sumParts
  have cast := congrArg (fun n : ℕ => (n:ℤ)) sumParts
  simp only [Nat.cast_add,Nat.cast_mul] at cast
  unfold bipPrivateMissing
  omega

theorem bip_state_private_inter (a b : ℕ) (S U : Finset (BipVertex a b)) :
    bipState a b S U∩bipPrivateSet a b =
      (∅:Finset (BipVertex a b)).disjSum (bipTouched a b S) := by
  ext z
  cases z <;> simp [bipState,bipPrivateSet]

theorem bip_state_ordinary (a b : ℕ) (S U : Finset (BipVertex a b)) :
    gateImbalance (bipPrivateSet a b) (bipState a b S U)=
      bipPrivateImbalance a b S.toLeft.card S.toRight.card := by
  simp only [gateImbalance,bip_state_private_inter,card_disjSum,card_empty,zero_add,
    bip_private_card,bip_touched_card,Nat.cast_mul,bipPrivateImbalance]
  ring

theorem bip_state_weighted_lower (a b : ℕ) (S U : Finset (BipVertex a b)) :
    bipAffineLower a b S.toLeft.card S.toRight.card≤
      8*memberBlockScore (bipPrivateSet a b) (bipState a b S U) := by
  let P : ℤ := (a:ℤ)*(b:ℤ)
  let M := bipPrivateMissing a b S.toLeft.card S.toRight.card
  let T := P-M
  let D := bipPrivateImbalance a b S.toLeft.card S.toRight.card
  have de : D=2*T-P := by unfold D T P M bipPrivateImbalance; ring
  have high : (U.card:ℤ)≤(a:ℤ)+(b:ℤ) := by
    have p : U.card≤a+b := by simpa [BipVertex] using card_le_card (subset_univ U)
    exact_mod_cast p
  have bound := private_score_affine_bound P T (U.card:ℤ) ((a:ℤ)+(b:ℤ)) high (Int.natCast_nonneg _)
  dsimp only at bound
  rw [←de] at bound
  have actual : memberBlockScore (bipPrivateSet a b) (bipState a b S U)=D*(T+(U.card:ℤ))-(P-T) := by
    rw [memberBlockScore_formula,bip_state_private_inter]
    simp only [card_disjSum,card_empty,zero_add,bip_private_card,bipState,Nat.cast_add,Nat.cast_mul,
      bip_touched_card]
    dsimp [T,D,P,M,bipPrivateImbalance]
    ring
  rw [actual]
  simpa only [bipAffineLower,D,P,sub_sub,add_assoc,mul_assoc] using bound

theorem bip_state_recover (a b : ℕ) (S U P Q : Finset (BipVertex a b))
    (sL : S.toLeft.card<a) (sR : S.toRight.card<b)
    (pL : P.toLeft.card<a) (pR : P.toRight.card<b)
    (eq : bipState a b S U=bipState a b P Q) : S=P ∧ U=Q := by
  classical
  have gates : U=Q := by
    ext i
    simpa only [bip_state_gate] using Iff.of_eq (congrArg (fun A => Sum.inl i∈A) eq)
  have hit (e : BipEdge a b) : (Sum.inl e.1∈S ∨ Sum.inr e.2∈S)↔
      (Sum.inl e.1∈P ∨ Sum.inr e.2∈P) := by
    simpa only [bip_state_edge] using Iff.of_eq (congrArg (fun A => Sum.inr e∈A) eq)
  have direction (X Y : Finset (BipVertex a b)) (yL : Y.toLeft.card<a) (yR : Y.toRight.card<b)
      (e : ∀ p : BipEdge a b,(Sum.inl p.1∈X ∨ Sum.inr p.2∈X)→
        (Sum.inl p.1∈Y ∨ Sum.inr p.2∈Y)) : X⊆Y := by
    have lN : ∃ x : Fin a,Sum.inl x∉Y := by
      have q : Y.toLeft.card<(univ:Finset (Fin a)).card := by simpa using yL
      obtain ⟨x,_,nx⟩ := exists_mem_notMem_of_card_lt_card q
      exact ⟨x,fun h => nx (mem_toLeft.mpr h)⟩
    have rN : ∃ y : Fin b,Sum.inr y∉Y := by
      have q : Y.toRight.card<(univ:Finset (Fin b)).card := by simpa using yR
      obtain ⟨x,_,nx⟩ := exists_mem_notMem_of_card_lt_card q
      exact ⟨x,fun h => nx (mem_toRight.mpr h)⟩
    intro v vx
    cases v with
    | inl x =>
      obtain ⟨y,yn⟩ := rN
      exact (e (x,y) (Or.inl vx)).resolve_right yn
    | inr y =>
      obtain ⟨x,xn⟩ := lN
      exact (e (x,y) (Or.inr vx)).resolve_left xn
  exact ⟨Subset.antisymm (direction S P pL pR (fun e => (hit e).mp))
    (direction P S sL sR (fun e => (hit e).mpr)),gates⟩

#print axioms bip_state_weighted_lower
#print axioms bip_state_recover
end UnionClosedBoundary
