import CardinalityPrivateEdgeBoard
import CardinalityWeightedRankComparison

namespace UnionClosedBoundary
open Finset

variable {X E : Type*} [Fintype X] [Fintype E] [DecidableEq X] [DecidableEq E]

def privateEdgeLayer (edge : E→Finset X) (J : Finset (Finset (PrivateEdgeCoordinate X E))) (S : Finset (X)) :
    Finset (Finset (X)) :=
  (univ : Finset (X)).powerset.filter (fun U => S⊆U ∧ privateEdgeState edge S U∈J)

def privateEdgeLayerCount (edge : E→Finset X) (J : Finset (Finset (PrivateEdgeCoordinate X E))) (s : ℕ) : ℕ :=
  ∑ S∈(univ : Finset (X)).powersetCard s,(privateEdgeLayer edge J S).card

def privateEdgeNormalizedLayer (edge : E→Finset X) (J : Finset (Finset (PrivateEdgeCoordinate X E))) (S : Finset (X)) : ℕ :=
  2^S.card*(privateEdgeLayer edge J S).card

private theorem card_le_twice_card_insert_image {V : Type*} [DecidableEq V]
    (J : Finset (Finset V)) (x : V) :
    J.card≤2*(J.image (insert x)).card := by
  classical
  let B := J.image (insert x)
  have sub : J⊆B∪B.image (fun S => S.erase x) := by
    intro A a
    by_cases h : x∈A
    · exact mem_union_left _ (mem_image.mpr ⟨A,a,insert_eq_of_mem h⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨insert x A,mem_image_of_mem _ a,
        by simp [h]⟩)
  have a := card_le_card sub
  have b := card_union_le B (B.image (fun S => S.erase x))
  have c := card_image_le (s:=B) (f:=fun S => S.erase x)
  change J.card≤2*B.card
  omega

private theorem private_edge_normalized_step (edge : E→Finset X) (J : Finset (Finset (PrivateEdgeCoordinate X E)))
    (stable : ∀ A∈J,∀ C∈privateEdgeModule edge,A∪C∈J)
    (S : Finset (X)) (v : X) (hv : v∉S) :
    privateEdgeNormalizedLayer edge J S≤privateEdgeNormalizedLayer edge J (insert v S) := by
  classical
  let f := fun U : Finset (X) => insert v U
  have map : (privateEdgeLayer edge J S).image f⊆privateEdgeLayer edge J (insert v S) := by
    intro V hv'
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hv'
    obtain ⟨s,j⟩ := (mem_filter.mp hu).2
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),insert_subset_insert v s,?_⟩
    have w := stable _ j _ (mem_image_of_mem _ (mem_univ v))
    unfold privateEdgeGenerator at w
    rw [private_edge_state_union] at w
    simpa only [f,union_singleton] using w
  have cnt := (card_le_twice_card_insert_image (privateEdgeLayer edge J S) v).trans
    (Nat.mul_le_mul_left 2 (card_le_card map))
  unfold privateEdgeNormalizedLayer
  rw [card_insert_of_notMem hv,pow_succ,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ cnt

theorem private_edge_normalized_layer_mono (edge : E→Finset X) (J : Finset (Finset (PrivateEdgeCoordinate X E)))
    (stable : ∀ A∈J,∀ C∈privateEdgeModule edge,A∪C∈J) :
    Monotone (privateEdgeNormalizedLayer edge J) := by
  classical
  intro S T st
  change S⊆T at st
  have heavy : ∀ P : Finset (X),Disjoint S P→
      privateEdgeNormalizedLayer edge J S≤privateEdgeNormalizedLayer edge J (S∪P) := by
    intro P
    induction P using Finset.induction_on with
    | empty =>
      intro _
      rw [union_empty]
    | insert x P xp prev =>
      intro sep
      have ds : Disjoint S P := sep.mono_right (subset_insert _ _)
      have nx : x∉S := fun h => disjoint_left.mp sep h (mem_insert_self _ _)
      have quiet : x∉S∪P := fun h => (mem_union.mp h).elim nx xp
      have w := private_edge_normalized_step edge J stable (S∪P) x quiet
      have cons : S∪insert x P=insert x (S∪P) := by
        ext y
        simp only [mem_union,mem_insert]
        tauto
      rw [cons]
      exact (prev ds).trans w
  have cover := heavy (T\S) disjoint_sdiff_self_right
  have same : S∪(T\S)=T := by
    rw [union_comm,sdiff_union_of_subset st]
  rwa [same] at cover

theorem private_edge_normalized_means_cross
    (edge : E→Finset X) (J : Finset (Finset (PrivateEdgeCoordinate X E)))
    (stable : ∀ A∈J,∀ C∈privateEdgeModule edge,A∪C∈J) (s t : ℕ) (st : s≤t) (tn : t≤Fintype.card X) :
    (privateEdgeLayerCount edge J s:ℤ)*cliqueRankMass (Fintype.card X) t≤
      (privateEdgeLayerCount edge J t:ℤ)*cliqueRankMass (Fintype.card X) s := by
  classical
  let n := Fintype.card X
  change (privateEdgeLayerCount edge J s:ℤ)*cliqueRankMass n t≤
    (privateEdgeLayerCount edge J t:ℤ)*cliqueRankMass n s
  let f := privateEdgeNormalizedLayer edge J
  have monotone := private_edge_normalized_layer_mono edge J stable
  have mean := powerset_layer_weight_density_le (univ : Finset (X)) f s t st
    (fun S _ T _ sub => monotone sub)
  have layer (a : ℕ) :
      (∑ S∈(univ : Finset (X)).powersetCard a,f S) = 2^a*privateEdgeLayerCount edge J a := by
    unfold privateEdgeLayerCount
    rw [mul_sum]
    apply sum_congr rfl
    intro S b
    simp only [f,privateEdgeNormalizedLayer,(mem_powersetCard.mp b).2]
  rw [layer,layer,card_powersetCard,card_powersetCard,card_univ] at mean
  have e : ((2:ℤ)^s*(privateEdgeLayerCount edge J s:ℤ))*(n.choose t:ℤ)≤
      ((2:ℤ)^t*(privateEdgeLayerCount edge J t:ℤ))*(n.choose s:ℤ) := by exact_mod_cast mean
  have pay := Int.mul_le_mul_of_nonneg_left e (show 0≤(2:ℤ)^(n-t) by positivity)
  have sl : (2:ℤ)^(n-s)*(2:ℤ)^s=(2:ℤ)^n := by rw [←pow_add,show n-s+s=n by omega]
  have tl : (2:ℤ)^(n-t)*(2:ℤ)^t=(2:ℤ)^n := by rw [←pow_add,Nat.sub_add_cancel tn]
  have b :
      (2:ℤ)^s*((privateEdgeLayerCount edge J s:ℤ)*cliqueRankMass n t) ≤
        (2:ℤ)^s*((privateEdgeLayerCount edge J t:ℤ)*cliqueRankMass n s) := by
    calc
      _ = (2:ℤ)^(n-t)*(((2:ℤ)^s*(privateEdgeLayerCount edge J s:ℤ))*(n.choose t:ℤ)) := by
        unfold cliqueRankMass
        ring
      _ ≤ (2:ℤ)^(n-t)*(((2:ℤ)^t*(privateEdgeLayerCount edge J t:ℤ))*(n.choose s:ℤ)) := pay
      _ = _ := by
        unfold cliqueRankMass
        calc
          _ = ((2:ℤ)^(n-t)*(2:ℤ)^t)*((privateEdgeLayerCount edge J t:ℤ)*(n.choose s:ℤ)) := by ring
          _ = ((2:ℤ)^(n-s)*(2:ℤ)^s)*((privateEdgeLayerCount edge J t:ℤ)*(n.choose s:ℤ)) := by rw [sl,tl]
          _ = _ := by ring
  exact Int.le_of_mul_le_mul_left b (by positivity)

/-- Pay each selected-set layer separately, provided it is recoverable.
Only nonnegative traces may be left outside the layer chart. -/
theorem private_edge_stable_score
    (edge : E→Finset X) (J : Finset (Finset (PrivateEdgeCoordinate X E)))
    (board : J⊆privateEdgeBoard edge) (Select : Finset (Finset X))
    (reconstruct : ∀ S∈Select,privateEdgeRecoverable edge S)
    (f : Finset (PrivateEdgeCoordinate X E)→ℤ) (w : Finset X→ℤ)
    (lower : ∀ S∈Select,∀ U,S⊆U→w S≤f (privateEdgeState edge S U))
    (other : ∀ S∉Select,∀ U,S⊆U→0≤f (privateEdgeState edge S U))
    (pay : 0≤∑ S∈Select,(privateEdgeLayer edge J S).card*w S) :
    0≤∑ A∈J,f A := by
  classical
  let Pack := Select.sigma (privateEdgeLayer edge J)
  let chart (p : Σ _ : Finset X,Finset X) := privateEdgeState edge p.1 p.2
  let Faces := Pack.image chart
  have info (p : Σ _ : Finset X,Finset X) (h : p∈Pack) :
      p.1∈Select ∧ p.1⊆p.2 ∧ chart p∈J := by
    obtain ⟨sel,layer⟩ := mem_sigma.mp h
    exact ⟨sel,(mem_filter.mp layer).2⟩
  have inj : Set.InjOn chart (↑Pack : Set (Σ _ : Finset X,Finset X)) := by
    rintro ⟨S,U⟩ s ⟨T,W⟩ t eq
    obtain ⟨rfl,rfl⟩ := private_edge_state_recover edge S U T W
      (reconstruct _ (info _ s).1) (reconstruct _ (info _ t).1) eq
    rfl
  have sub : Faces⊆J := by
    intro A a
    obtain ⟨p,pr,rfl⟩ := mem_image.mp a
    exact (info p pr).2.2
  have left (A : Finset (PrivateEdgeCoordinate X E)) (a : A∈J) (na : A∉Faces) : 0≤f A := by
    obtain ⟨S,U,su,rfl⟩ := (private_edge_mem_board edge A).mp (board a)
    by_cases h : S∈Select
    · exact False.elim (na (mem_image.mpr ⟨⟨S,U⟩,mem_sigma.mpr
        ⟨h,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),su,a⟩⟩,rfl⟩))
    · exact other S h U su
  have g : (∑ p∈Pack,w p.1)=∑ S∈Select,(privateEdgeLayer edge J S).card*w S := by
    rw [sum_sigma]
    apply sum_congr rfl
    intro S _
    change (∑ _U∈privateEdgeLayer edge J S,w S)=_
    rw [sum_const,nsmul_eq_mul]
  calc
    0 ≤ ∑ p∈Pack,w p.1 := by rwa [g]
    _ ≤ ∑ p∈Pack,f (chart p) := sum_le_sum (fun p h => lower p.1 (info p h).1 p.2 (info p h).2.1)
    _ = ∑ A∈Faces,f A := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub left

#print axioms private_edge_normalized_layer_mono
#print axioms private_edge_normalized_means_cross
#print axioms private_edge_stable_score
end UnionClosedBoundary
