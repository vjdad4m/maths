import CardinalityLocalModuleTransfer
import Mathlib.Data.Finset.Powerset

namespace UnionClosedBoundary
open Finset

def triangleModuleGenerators : Finset (Finset (Fin 6)) :=
  {{0,3,5},{1,3,4},{2,4,5}}

def triangleModuleGates : Finset (Fin 6) := {0,1,2}

def triangleModuleCore : Finset (Fin 6) := {3,4,5}

private def triangleModuleSmall : Finset (Finset (Fin 6)) :=
  {∅,{0,3,5},{1,3,4},{2,4,5},{0,1,3,4,5},{0,2,3,4,5},{1,2,3,4,5},univ}

private theorem triangleModuleGenerated :
    generatedFamily triangleModuleGenerators=triangleModuleSmall := by decide

private def gateIndex (i : Fin 3) : Fin 6 := ⟨i.val,by omega⟩

private def triangleSingle (i : Fin 3) : Finset (Fin 6) :=
  if i=0 then {0,3,5} else if i=1 then {1,3,4} else {2,4,5}

private def trianglePair (i : Fin 3) : Finset (Fin 6) := univ.erase (gateIndex i)

private theorem triangle_local_data :
    triangleModuleGates.card=3 ∧ triangleModuleCore.card=3 ∧
    Disjoint triangleModuleGates triangleModuleCore ∧
    (univ:Finset (Fin 3)).image gateIndex=triangleModuleGates ∧
    ∅∈triangleModuleSmall ∧ (univ:Finset (Fin 6))∈triangleModuleSmall ∧
    (∀ i : Fin 3,
      triangleSingle i∈triangleModuleSmall ∧ trianglePair i∈triangleModuleSmall ∧
      (triangleSingle i)∩triangleModuleGates={gateIndex i} ∧
      ((triangleSingle i)∩triangleModuleCore).card=2 ∧
      (trianglePair i)∩triangleModuleCore=triangleModuleCore ∧
      (triangleModuleGates.erase (gateIndex i)).card=2) ∧
    (∀ i j : Fin 3, i≠j → (triangleSingle i)∩triangleModuleCore≠
      (triangleSingle j)∩triangleModuleCore) ∧
    (∀ i j : Fin 3, i≠j → trianglePair i≠trianglePair j) ∧
    (∀ Q∈triangleModuleGates.powerset,∀ C∈triangleModuleSmall, C=∅ ∨
      ((((Q∪C)∩triangleModuleCore).card=2) ∧ 3≤(Q∪C).card) ∨
      ((((Q∪C)∩triangleModuleCore).card=3) ∧ 5≤(Q∪C).card)) := by
  refine ⟨by decide,by decide,disjoint_iff_inter_eq_empty.mpr (by decide),by decide,by decide,by decide,
    by decide,by decide,by decide,by decide⟩

private theorem insert_images_are_half
    (J : Finset (Finset (Fin 6))) (x : Fin 6) :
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

private theorem proper_input_total_rank
    (J : Finset (Finset (Fin 6))) (j : ∀ Q∈J,Q⊆triangleModuleGates)
    (gc : triangleModuleGates.card=3) :
    (∑ Q∈J,(Q.card:ℤ))≤2*(J.card:ℤ)+1 := by
  classical
  have per (Q : Finset (Fin 6)) (q : Q∈J) :
      (Q.card:ℤ)≤2+if Q=triangleModuleGates then (1:ℤ) else 0 := by
    by_cases same : Q=triangleModuleGates
    · simp [same,gc]
    · have h := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨j Q q,same⟩)
      rw [gc] at h
      simp [same]
      omega
  have h := sum_le_sum per
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq'] at h
  split at h <;> omega

private theorem iff_eq_of_inter_union
    (Q A G K : Finset (Fin 6)) (q : Q⊆G) (sep : Disjoint G K) :
    (Q∪A)∩K=A∩K := by
  ext x
  simp only [mem_union,mem_inter]
  have n : x∈Q → x∉K := fun h => disjoint_left.mp sep (q h)
  tauto

private theorem gate_inter_union
    (Q A G : Finset (Fin 6)) (q : Q⊆G) :
    (Q∪A)∩G=Q∪(A∩G) := by
  ext x
  simp only [mem_union,mem_inter]
  have t : x∈Q → x∈G := fun h => q h
  tauto


set_option maxHeartbeats 1000000 in
/-- A triangle of private inner edges has nonnegative weighted and
ordinary core aggregate for every collection of gate traces. -/
theorem triangle_module_local_certificate :
    ∀ J∈triangleModuleGates.powerset.powerset,
      let P := disjointFamilyProduct J (generatedFamily triangleModuleGenerators)
      (0≤∑ A∈P,memberBlockScore triangleModuleCore A) ∧
      (0≤∑ A∈P,gateImbalance triangleModuleCore A) := by
  classical
  intro J hj
  dsimp only
  rw [triangleModuleGenerated]
  obtain ⟨gc,kc,sep,gImage,m0,mFull,singles,differ,pairDifferent,shape⟩ := triangle_local_data
  let G := triangleModuleGates
  let K := triangleModuleCore
  let P := disjointFamilyProduct J triangleModuleSmall
  let L := P.filter (fun A => (A∩K).card=2)
  let H := P.filter (fun A => (A∩K).card=3)
  change (0≤∑ A∈P,memberBlockScore K A) ∧ (0≤∑ A∈P,gateImbalance K A)
  have jG (A : Finset (Fin 6)) (a : A∈J) : A⊆G :=
    mem_powerset.mp ((mem_powerset.mp hj) a)
  by_cases eJ : J=∅
  · simp [P,disjointFamilyProduct,eJ]
  have jN := nonempty_iff_ne_empty.mpr eJ
  have jpos := card_pos.mpr jN
  obtain ⟨Q₀,q₀⟩ := jN
  have jcap : J.card≤8 := by
    have h := card_le_card (show J⊆G.powerset from mem_powerset.mp hj)
    rw [card_powerset,gc] at h
    exact h
  have zeroCore (Q : Finset (Fin 6)) (q : Q∈J) : Q∩K=∅ :=
    disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left (jG Q q) sep)
  have unionCover : P=J∪L∪H := by
    ext A
    constructor
    · intro a
      obtain ⟨Q,q,B,b,rfl⟩ := mem_familyUnionProduct.mp a
      rcases shape Q (mem_powerset.mpr (jG Q q)) B b with rfl|h|h
      · simpa only [union_empty] using mem_union_left H (mem_union_left L q)
      · exact mem_union_left H (mem_union_right J (mem_filter.mpr ⟨a,h.1⟩))
      · exact mem_union_right (J∪L) (mem_filter.mpr ⟨a,h.1⟩)
    · intro a
      rcases mem_union.mp a with a|a
      · rcases mem_union.mp a with h|h
        · exact mem_familyUnionProduct.mpr ⟨A,h,∅,m0,union_empty _⟩
        · exact (mem_filter.mp h).1
      · exact (mem_filter.mp a).1
  have dJL : Disjoint J L := by
    apply disjoint_left.mpr
    intro A a b
    have z := (mem_filter.mp b).2
    rw [zeroCore A a,card_empty] at z
    omega
  have dH : Disjoint (J∪L) H := by
    apply disjoint_left.mpr
    intro A a b
    have z := (mem_filter.mp b).2
    rcases mem_union.mp a with h|h
    · rw [zeroCore A h,card_empty] at z
      omega
    · have h2 := (mem_filter.mp h).2
      omega
  have lowSizes (A : Finset (Fin 6)) (a : A∈L) : 3≤A.card := by
    obtain ⟨p,rank⟩ := mem_filter.mp a
    obtain ⟨Q,q,B,b,rfl⟩ := mem_familyUnionProduct.mp p
    rcases shape Q (mem_powerset.mpr (jG Q q)) B b with rfl|r|r
    · rw [union_empty,zeroCore Q q,card_empty] at rank
      omega
    · exact r.2
    · change ((Q∪B)∩triangleModuleCore).card=2 at rank
      omega
  have highSizes (A : Finset (Fin 6)) (a : A∈H) : 5≤A.card := by
    obtain ⟨p,rank⟩ := mem_filter.mp a
    obtain ⟨Q,q,B,b,rfl⟩ := mem_familyUnionProduct.mp p
    rcases shape Q (mem_powerset.mpr (jG Q q)) B b with rfl|r|r
    · rw [union_empty,zeroCore Q q,card_empty] at rank
      omega
    · change ((Q∪B)∩triangleModuleCore).card=3 at rank
      omega
    · exact r.2
  have Llarge : 3*((J.card+1)/2)≤L.card := by
    let X (i : Fin 3) := J.image (fun Q => Q∪triangleSingle i)
    have into (i : Fin 3) : X i⊆L := by
      intro A a
      obtain ⟨Q,q,rfl⟩ := mem_image.mp a
      refine mem_filter.mpr ⟨mem_familyUnionProduct.mpr
        ⟨Q,q,triangleSingle i,(singles i).1,rfl⟩,?_⟩
      rw [iff_eq_of_inter_union Q _ G K (jG Q q) sep]
      exact (singles i).2.2.2.1
    have big (i : Fin 3) : (J.card+1)/2≤(X i).card := by
      have eq : (X i).image (fun A => A∩G)=J.image (insert (gateIndex i)) := by
        rw [show X i=J.image (fun Q => Q∪triangleSingle i) from rfl,image_image]
        apply image_congr
        intro A a
        change (A∪triangleSingle i)∩G=insert (gateIndex i) A
        rw [gate_inter_union A _ G (jG A a),(singles i).2.2.1]
        ext w
        simp [or_comm]
      have d := insert_images_are_half J (gateIndex i)
      rw [←eq] at d
      have dd := card_image_le (s:=X i) (f:=fun A => A∩G)
      omega
    have hd : ∀ i∈(univ:Finset (Fin 3)),∀ j∈(univ:Finset (Fin 3)), i≠j → Disjoint (X i) (X j) := by
      intro i _ j _ ne
      apply disjoint_left.mpr
      intro A ai aj
      obtain ⟨B,b,be⟩ := mem_image.mp ai
      obtain ⟨C,c,ce⟩ := mem_image.mp aj
      apply differ i j ne
      calc
        triangleSingle i∩K = (B∪triangleSingle i)∩K :=
          (iff_eq_of_inter_union B _ G K (jG B b) sep).symm
        _ = (C∪triangleSingle j)∩K := by rw [be,ce]
        _ = triangleSingle j∩K := iff_eq_of_inter_union C _ G K (jG C c) sep
    have sub : (univ:Finset (Fin 3)).biUnion X⊆L := by
      intro A a
      obtain ⟨i,_,ai⟩ := mem_biUnion.mp a
      exact into i ai
    have minS : (∑ i∈(univ:Finset (Fin 3)),(J.card+1)/2)≤∑ i∈(univ:Finset (Fin 3)),(X i).card :=
      sum_le_sum fun i _ => big i
    have h := card_le_card sub
    rw [card_biUnion hd] at h
    simpa using minS.trans h
  have full : (univ:Finset (Fin 6))∈H := by
    refine mem_filter.mpr ⟨mem_familyUnionProduct.mpr ⟨Q₀,q₀,univ,mFull,by ext x; simp⟩,?_⟩
    rw [univ_inter,kc]
  have canPair (i : Fin 3) (h : ∃ Q∈J,gateIndex i∉Q) : trianglePair i∈H := by
    obtain ⟨Q,q,abs⟩ := h
    have sub : Q⊆trianglePair i := fun x xq =>
      mem_erase.mpr ⟨fun e => abs (e ▸ xq),mem_univ _⟩
    exact mem_filter.mpr ⟨mem_familyUnionProduct.mpr
      ⟨Q,q,trianglePair i,(singles i).2.1,union_eq_right.mpr sub⟩,
      by rw [(singles i).2.2.2.2.1,kc]⟩
  have pairNotFull (i : Fin 3) : trianglePair i≠(univ : Finset (Fin 6)) := by
    intro e
    exact notMem_erase _ _ (e.symm ▸ mem_univ (gateIndex i))
  have Hpos : 1≤H.card := card_pos.mpr ⟨univ,full⟩
  have Hlarge : J.card/2≤H.card := by
    by_cases jl : J.card≤1
    · omega
    by_cases jm : J.card≤4
    · have qProper : ∃ Q∈J,Q≠G := by
        by_contra! h
        have s : J⊆({G}:Finset (Finset (Fin 6))) := fun Q q => mem_singleton.mpr (h Q q)
        have c := card_le_card s
        rw [card_singleton] at c
        omega
      obtain ⟨Q,q,neq⟩ := qProper
      have miss : ∃ x∈G,x∉Q := by
        by_contra! no
        exact neq ((jG Q q).antisymm no)
      obtain ⟨x,gx,nq⟩ := miss
      have xx : x∈(univ:Finset (Fin 3)).image gateIndex := gImage.symm ▸ gx
      obtain ⟨i,_,rfl⟩ := mem_image.mp xx
      have sub : ({univ,trianglePair i}:Finset (Finset (Fin 6)))⊆H := by
        intro A a
        rcases mem_insert.mp a with rfl|a
        · exact full
        · rw [mem_singleton.mp a]
          exact canPair i ⟨Q,q,nq⟩
      have h := card_le_card sub
      have two : ({univ,trianglePair i}:Finset (Finset (Fin 6))).card=2 := by
        simp [card_insert_of_notMem,(pairNotFull i).symm]
      rw [two] at h
      omega
    · have everyPair (i : Fin 3) : trianglePair i∈H := by
        apply canPair
        by_contra! no
        let W := (G.erase (gateIndex i)).powerset.image (insert (gateIndex i))
        have sub : J⊆W := by
          intro Q q
          have g := no Q q
          refine mem_image.mpr ⟨Q.erase (gateIndex i),mem_powerset.mpr ?_,insert_erase g⟩
          intro x xq
          obtain ⟨n,m⟩ := mem_erase.mp xq
          exact mem_erase.mpr ⟨n,jG Q q m⟩
        have h := card_le_card sub
        have w : W.card≤4 := by
          have r := card_image_le (s:=(G.erase (gateIndex i)).powerset) (f:=insert (gateIndex i))
          rw [card_powerset,(singles i).2.2.2.2.2] at r
          exact r
        omega
      let S := (univ:Finset (Fin 3)).image trianglePair
      have inc : insert (univ:Finset (Fin 6)) S⊆H := by
        intro A a
        rcases mem_insert.mp a with rfl|a
        · exact full
        · obtain ⟨i,_,rfl⟩ := mem_image.mp a
          exact everyPair i
      have sc : S.card=3 := by
        rw [card_image_of_injective]
        · decide
        · intro i j h
          by_contra n
          exact pairDifferent i j n h
      have n : (univ:Finset (Fin 6))∉S := by
        intro a
        obtain ⟨i,_,h⟩ := mem_image.mp a
        exact pairNotFull i h
      have c := card_le_card inc
      rw [card_insert_of_notMem n,sc] at c
      omega
  have start : 0≤(J.card:ℤ) := by omega
  have three : K.card=3 := kc
  have jW : -(9*(J.card:ℤ)+3)≤∑ A∈J,memberBlockScore K A := by
    have calcJ :
        (∑ A∈J,memberBlockScore K A) = -3*(∑ A∈J,(A.card:ℤ))-3*(J.card:ℤ) := by
      calc
        _ = ∑ A∈J,(-3*(A.card:ℤ)-3) := by
          apply sum_congr rfl
          intro A a
          rw [memberBlockScore_formula,zeroCore A a,card_empty,three]
          ring
        _ = _ := by rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul]; ring
    rw [calcJ]
    have r := proper_input_total_rank J jG gc
    omega
  have lW : 2*(L.card:ℤ)≤∑ A∈L,memberBlockScore K A := by
    calc
      _ = ∑ _∈L,(2:ℤ) := by simp [mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro A a
        have c := lowSizes A a
        rw [memberBlockScore_formula,(mem_filter.mp a).2,three]
        omega
  have hW : 15*(H.card:ℤ)+3≤∑ A∈H,memberBlockScore K A := by
    have topW : memberBlockScore K (univ:Finset (Fin 6))=18 := by decide
    have b : 15*((H.erase univ).card:ℤ)≤∑ A∈H.erase univ,memberBlockScore K A := by
      calc
        _ = ∑ _∈H.erase univ,(15:ℤ) := by simp [mul_comm]
        _ ≤ _ := by
          apply sum_le_sum
          intro A a
          have p := (mem_erase.mp a).2
          have d := highSizes A p
          rw [memberBlockScore_formula,(mem_filter.mp p).2,three]
          omega
    rw [←sum_erase_add H _ full,topW]
    have c := card_erase_add_one full
    omega
  have jo : (∑ A∈J,gateImbalance K A) = -3*(J.card:ℤ) := by
    rw [show (∑ A∈J,gateImbalance K A)=∑ _∈J,(-3:ℤ) by
      apply sum_congr rfl
      intro A a
      rw [gateImbalance,zeroCore A a,card_empty,three]
      decide]
    simp [mul_comm]
  have lo : (∑ A∈L,gateImbalance K A)=(L.card:ℤ) := by
    rw [show (∑ A∈L,gateImbalance K A)=∑ _∈L,(1:ℤ) by
      apply sum_congr rfl
      intro A a
      rw [gateImbalance,(mem_filter.mp a).2,three]
      decide]
    simp
  have ho : (∑ A∈H,gateImbalance K A)=3*(H.card:ℤ) := by
    rw [show (∑ A∈H,gateImbalance K A)=∑ _∈H,(3:ℤ) by
      apply sum_congr rfl
      intro A a
      rw [gateImbalance,(mem_filter.mp a).2,three]
      decide]
    simp [mul_comm]
  constructor
  · rw [unionCover,sum_union dH,sum_union dJL]
    by_cases h : J.card=1
    · omega
    · omega
  · rw [unionCover,sum_union dH,sum_union dJL,jo,lo,ho]
    omega

#print axioms triangle_module_local_certificate
end UnionClosedBoundary
