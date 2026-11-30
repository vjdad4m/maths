import CardinalityPrivateBipartiteGeometry
import CardinalityWeightedRankComparison

namespace UnionClosedBoundary
open Finset

def bipLayer (a b : ℕ) (J : Finset (Finset (BipCoordinate a b))) (S : Finset (BipVertex a b)) :
    Finset (Finset (BipVertex a b)) :=
  (univ:Finset (BipVertex a b)).powerset.filter (fun U => S⊆U ∧ bipState a b S U∈J)

def bipNormalizedLayer (a b : ℕ) (J : Finset (Finset (BipCoordinate a b))) (S : Finset (BipVertex a b)) : ℕ :=
  2^S.card*(bipLayer a b J S).card

def bipLayerCount (a b : ℕ) (J : Finset (Finset (BipCoordinate a b))) (s t : ℕ) : ℕ :=
  ∑ S∈(univ:Finset (Fin a)).powersetCard s,∑ T∈(univ:Finset (Fin b)).powersetCard t,
    (bipLayer a b J (S.disjSum T)).card

private theorem bip_card_le_twice_insert_image {V : Type*} [DecidableEq V]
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

private theorem bip_normalized_step (a b : ℕ) (J : Finset (Finset (BipCoordinate a b)))
    (stable : ∀ A∈J,∀ C∈bipModule a b,A∪C∈J)
    (S : Finset (BipVertex a b)) (v : BipVertex a b) (hv : v∉S) :
    bipNormalizedLayer a b J S≤bipNormalizedLayer a b J (insert v S) := by
  classical
  let f := fun U : Finset (BipVertex a b) => insert v U
  have map : (bipLayer a b J S).image f⊆bipLayer a b J (insert v S) := by
    intro V hv'
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hv'
    obtain ⟨s,j⟩ := (mem_filter.mp hu).2
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),insert_subset_insert v s,?_⟩
    have w := stable _ j _ (mem_image_of_mem _ (mem_univ v))
    unfold bipGenerator at w
    rw [bip_state_union] at w
    simpa only [f,union_singleton] using w
  have cnt := (bip_card_le_twice_insert_image (bipLayer a b J S) v).trans
    (Nat.mul_le_mul_left 2 (card_le_card map))
  unfold bipNormalizedLayer
  rw [card_insert_of_notMem hv,pow_succ,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ cnt

theorem bip_normalized_layer_mono (a b : ℕ) (J : Finset (Finset (BipCoordinate a b)))
    (stable : ∀ A∈J,∀ C∈bipModule a b,A∪C∈J) :
    Monotone (bipNormalizedLayer a b J) := by
  classical
  intro S T st
  change S⊆T at st
  have heavy : ∀ P : Finset (BipVertex a b),Disjoint S P→
      bipNormalizedLayer a b J S≤bipNormalizedLayer a b J (S∪P) := by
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
      have w := bip_normalized_step a b J stable (S∪P) x quiet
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

private theorem bip_scaled_rank_cross
    (a s t r : ℕ) (st : s≤t) (ta : t≤a) (X Y : ℕ)
    (h : 2^(s+r)*X*a.choose t≤2^(t+r)*Y*a.choose s) :
    (X:ℤ)*cliqueRankMass a t≤(Y:ℤ)*cliqueRankMass a s := by
  have e : (2:ℤ)^(s+r)*(X:ℤ)*(a.choose t:ℤ)≤
      (2:ℤ)^(t+r)*(Y:ℤ)*(a.choose s:ℤ) := by exact_mod_cast h
  have step := Int.mul_le_mul_of_nonneg_left e (show 0≤(2:ℤ)^(a-t) by positivity)
  have sp : (2:ℤ)^(a-s)*(2:ℤ)^(s+r)=(2:ℤ)^(a+r) := by rw [←pow_add,show a-s+(s+r)=a+r by omega]
  have tp : (2:ℤ)^(a-t)*(2:ℤ)^(t+r)=(2:ℤ)^(a+r) := by rw [←pow_add,show a-t+(t+r)=a+r by omega]
  have pay :
      (2:ℤ)^(s+r)*((X:ℤ)*cliqueRankMass a t)≤(2:ℤ)^(s+r)*((Y:ℤ)*cliqueRankMass a s) := by
    calc
      _ = (2:ℤ)^(a-t)*((2:ℤ)^(s+r)*(X:ℤ)*(a.choose t:ℤ)) := by
        unfold cliqueRankMass
        ring
      _ ≤ (2:ℤ)^(a-t)*((2:ℤ)^(t+r)*(Y:ℤ)*(a.choose s:ℤ)) := step
      _ = _ := by
        unfold cliqueRankMass
        calc
          _ = ((2:ℤ)^(a-t)*(2:ℤ)^(t+r))*((Y:ℤ)*(a.choose s:ℤ)) := by ring
          _ = ((2:ℤ)^(a-s)*(2:ℤ)^(s+r))*((Y:ℤ)*(a.choose s:ℤ)) := by rw [sp,tp]
          _ = _ := by ring
  exact Int.le_of_mul_le_mul_left pay (by positivity)

theorem bip_normalized_left_cross
    (a b : ℕ) (J : Finset (Finset (BipCoordinate a b)))
    (stable : ∀ A∈J,∀ C∈bipModule a b,A∪C∈J) (s s' t : ℕ) (ss : s≤s') (sa : s'≤a) :
    (bipLayerCount a b J s t:ℤ)*cliqueRankMass a s'≤
      (bipLayerCount a b J s' t:ℤ)*cliqueRankMass a s := by
  classical
  let f (S : Finset (Fin a)) := ∑ T∈(univ:Finset (Fin b)).powersetCard t,
    bipNormalizedLayer a b J (S.disjSum T)
  have h := bip_normalized_layer_mono a b J stable
  have mono : Monotone f := by
    intro A C le
    unfold f
    exact sum_le_sum (fun T _ => h (disjSum_mono le Subset.rfl))
  have q := powerset_layer_weight_density_le (univ:Finset (Fin a)) f s s' ss
    (fun A _ C _ le => mono le)
  have fact (u : ℕ) :
      (∑ S∈(univ:Finset (Fin a)).powersetCard u,f S)=2^(u+t)*bipLayerCount a b J u t := by
    unfold bipLayerCount
    rw [mul_sum]
    apply sum_congr rfl
    intro S sS
    unfold f
    rw [mul_sum]
    apply sum_congr rfl
    intro T tT
    simp only [bipNormalizedLayer,card_disjSum,(mem_powersetCard.mp sS).2,(mem_powersetCard.mp tT).2]
  rw [fact,fact,card_powersetCard,card_powersetCard,card_univ,Fintype.card_fin] at q
  exact bip_scaled_rank_cross a s s' t ss sa _ _ q

theorem bip_normalized_right_cross
    (a b : ℕ) (J : Finset (Finset (BipCoordinate a b)))
    (stable : ∀ A∈J,∀ C∈bipModule a b,A∪C∈J) (s t t' : ℕ) (tt : t≤t') (tb : t'≤b) :
    (bipLayerCount a b J s t:ℤ)*cliqueRankMass b t'≤
      (bipLayerCount a b J s t':ℤ)*cliqueRankMass b t := by
  classical
  let f (T : Finset (Fin b)) := ∑ S∈(univ:Finset (Fin a)).powersetCard s,
    bipNormalizedLayer a b J (S.disjSum T)
  have h := bip_normalized_layer_mono a b J stable
  have mono : Monotone f := by
    intro A C le
    unfold f
    exact sum_le_sum (fun S _ => h (disjSum_mono Subset.rfl le))
  have q := powerset_layer_weight_density_le (univ:Finset (Fin b)) f t t' tt
    (fun A _ C _ le => mono le)
  have fact (u : ℕ) :
      (∑ T∈(univ:Finset (Fin b)).powersetCard u,f T)=2^(u+s)*bipLayerCount a b J s u := by
    unfold f bipLayerCount
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro S sS
    rw [mul_sum]
    apply sum_congr rfl
    intro T tT
    simp only [bipNormalizedLayer,card_disjSum,(mem_powersetCard.mp sS).2,(mem_powersetCard.mp tT).2]
    rw [Nat.add_comm s u]
  rw [fact,fact,card_powersetCard,card_powersetCard,card_univ,Fintype.card_fin] at q
  exact bip_scaled_rank_cross b t t' s tt tb _ _ q

#print axioms bip_normalized_layer_mono
#print axioms bip_normalized_left_cross
#print axioms bip_normalized_right_cross
end UnionClosedBoundary
