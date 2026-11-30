import CardinalityPrivateCliqueGeometry
import CardinalityWeightedRankComparison

namespace UnionClosedBoundary
open Finset

def cliqueLayer (n : ℕ) (J : Finset (Finset (CliqueCoordinate n))) (S : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  (univ : Finset (Fin n)).powerset.filter (fun U => S⊆U ∧ cliqueState n S U∈J)

def cliqueLayerCount (n : ℕ) (J : Finset (Finset (CliqueCoordinate n))) (s : ℕ) : ℕ :=
  ∑ S∈(univ : Finset (Fin n)).powersetCard s,(cliqueLayer n J S).card

def cliqueNormalizedLayer (n : ℕ) (J : Finset (Finset (CliqueCoordinate n))) (S : Finset (Fin n)) : ℕ :=
  2^S.card*(cliqueLayer n J S).card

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

private theorem clique_normalized_step (n : ℕ) (J : Finset (Finset (CliqueCoordinate n)))
    (stable : ∀ A∈J,∀ C∈cliqueModule n,A∪C∈J)
    (S : Finset (Fin n)) (v : Fin n) (hv : v∉S) :
    cliqueNormalizedLayer n J S≤cliqueNormalizedLayer n J (insert v S) := by
  classical
  let f := fun U : Finset (Fin n) => insert v U
  have map : (cliqueLayer n J S).image f⊆cliqueLayer n J (insert v S) := by
    intro V hv'
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hv'
    obtain ⟨s,j⟩ := (mem_filter.mp hu).2
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),insert_subset_insert v s,?_⟩
    have w := stable _ j _ (mem_image_of_mem _ (mem_univ v))
    unfold cliqueGenerator at w
    rw [clique_state_union] at w
    simpa only [f,union_singleton] using w
  have cnt := (card_le_twice_card_insert_image (cliqueLayer n J S) v).trans
    (Nat.mul_le_mul_left 2 (card_le_card map))
  unfold cliqueNormalizedLayer
  rw [card_insert_of_notMem hv,pow_succ,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ cnt

theorem clique_normalized_layer_mono (n : ℕ) (J : Finset (Finset (CliqueCoordinate n)))
    (stable : ∀ A∈J,∀ C∈cliqueModule n,A∪C∈J) :
    Monotone (cliqueNormalizedLayer n J) := by
  classical
  intro S T st
  change S⊆T at st
  have heavy : ∀ P : Finset (Fin n),Disjoint S P→
      cliqueNormalizedLayer n J S≤cliqueNormalizedLayer n J (S∪P) := by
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
      have w := clique_normalized_step n J stable (S∪P) x quiet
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

theorem clique_normalized_means_cross
    (n : ℕ) (J : Finset (Finset (CliqueCoordinate n)))
    (stable : ∀ A∈J,∀ C∈cliqueModule n,A∪C∈J) (s t : ℕ) (st : s≤t) (tn : t≤n) :
    (cliqueLayerCount n J s:ℤ)*cliqueRankMass n t≤
      (cliqueLayerCount n J t:ℤ)*cliqueRankMass n s := by
  classical
  let f := cliqueNormalizedLayer n J
  have monotone := clique_normalized_layer_mono n J stable
  have mean := powerset_layer_weight_density_le (univ : Finset (Fin n)) f s t st
    (fun S _ T _ sub => monotone sub)
  have layer (a : ℕ) :
      (∑ S∈(univ : Finset (Fin n)).powersetCard a,f S) = 2^a*cliqueLayerCount n J a := by
    unfold cliqueLayerCount
    rw [mul_sum]
    apply sum_congr rfl
    intro S b
    simp only [f,cliqueNormalizedLayer,(mem_powersetCard.mp b).2]
  rw [layer,layer,card_powersetCard,card_powersetCard,card_univ,Fintype.card_fin] at mean
  have e : ((2:ℤ)^s*(cliqueLayerCount n J s:ℤ))*(n.choose t:ℤ)≤
      ((2:ℤ)^t*(cliqueLayerCount n J t:ℤ))*(n.choose s:ℤ) := by exact_mod_cast mean
  have pay := Int.mul_le_mul_of_nonneg_left e (show 0≤(2:ℤ)^(n-t) by positivity)
  have sl : (2:ℤ)^(n-s)*(2:ℤ)^s=(2:ℤ)^n := by rw [←pow_add,show n-s+s=n by omega]
  have tl : (2:ℤ)^(n-t)*(2:ℤ)^t=(2:ℤ)^n := by rw [←pow_add,Nat.sub_add_cancel tn]
  have b :
      (2:ℤ)^s*((cliqueLayerCount n J s:ℤ)*cliqueRankMass n t) ≤
        (2:ℤ)^s*((cliqueLayerCount n J t:ℤ)*cliqueRankMass n s) := by
    calc
      _ = (2:ℤ)^(n-t)*(((2:ℤ)^s*(cliqueLayerCount n J s:ℤ))*(n.choose t:ℤ)) := by
        unfold cliqueRankMass
        ring
      _ ≤ (2:ℤ)^(n-t)*(((2:ℤ)^t*(cliqueLayerCount n J t:ℤ))*(n.choose s:ℤ)) := pay
      _ = _ := by
        unfold cliqueRankMass
        calc
          _ = ((2:ℤ)^(n-t)*(2:ℤ)^t)*((cliqueLayerCount n J t:ℤ)*(n.choose s:ℤ)) := by ring
          _ = ((2:ℤ)^(n-s)*(2:ℤ)^s)*((cliqueLayerCount n J t:ℤ)*(n.choose s:ℤ)) := by rw [sl,tl]
          _ = _ := by ring
  exact Int.le_of_mul_le_mul_left b (by positivity)

#print axioms clique_normalized_layer_mono
#print axioms clique_normalized_means_cross
end UnionClosedBoundary
