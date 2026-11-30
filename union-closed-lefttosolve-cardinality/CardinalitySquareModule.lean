import CardinalitySquareModuleData

namespace UnionClosedBoundary
open Finset

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
/-- Separate square modules by their private core signature. Signed
image bounds account for every possible collapse of gate inputs. -/
theorem square_module_local_aggregate (w : Finset (Fin 8)→ℤ)
    (cert : SquareModuleBudget w) (J : Finset (Finset (Fin 8)))
    (jG : ∀ Q∈J,Q⊆squareModuleGates) :
    0≤∑ A∈disjointFamilyProduct J (generatedFamily squareModuleGenerators),w A := by
  classical
  rw [square_module_generator_decomposition]
  let G := squareModuleGates
  let K := squareModuleCore
  let I : Finset (Fin 4) := univ
  let X (i : Fin 4) := J.image (fun Q => Q∪squareModuleSingle i)
  let Y (i : Fin 4) := J.image (fun Q => Q∪squareModuleAdjacent i)
  let Z := disjointFamilyProduct J squareModuleDense
  let M := ({∅}:Finset (Finset (Fin 8)))∪(I.image squareModuleSingle)∪
    (I.image squareModuleAdjacent)∪squareModuleDense
  let P := disjointFamilyProduct J M
  change 0≤∑ A∈P,w A
  obtain ⟨gc,kc,sep,shapes,apart,dense,full⟩ := square_module_trace_shapes
  have sub (Q : Finset (Fin 8)) (q : Q∈J) : Q∈G.powerset := mem_powerset.mpr (jG Q q)
  by_cases je : J=∅
  · simp [P,disjointFamilyProduct,je]
  have je' := nonempty_iff_ne_empty.mpr je
  obtain ⟨Q₀,q₀⟩ := je'
  have split : P=J∪I.biUnion X∪I.biUnion Y∪Z := by
    ext A
    constructor
    · intro a
      obtain ⟨B,b,C,c,rfl⟩ := mem_familyUnionProduct.mp a
      rcases mem_union.mp c with c|c
      · rcases mem_union.mp c with c|c
        · rcases mem_union.mp c with c|c
          · rw [mem_singleton.mp c,union_empty]
            exact mem_union_left Z (mem_union_left _ (mem_union_left _ b))
          · obtain ⟨i,ii,rfl⟩ := mem_image.mp c
            exact mem_union_left Z (mem_union_left _
              (mem_union_right _ (mem_biUnion.mpr ⟨i,ii,mem_image_of_mem _ b⟩)))
        · obtain ⟨i,ii,rfl⟩ := mem_image.mp c
          exact mem_union_left Z (mem_union_right _ (mem_biUnion.mpr ⟨i,ii,mem_image_of_mem _ b⟩))
      · exact mem_union_right _ (mem_familyUnionProduct.mpr ⟨B,b,C,c,rfl⟩)
    · intro a
      rcases mem_union.mp a with a|a
      · rcases mem_union.mp a with a|a
        · rcases mem_union.mp a with a|a
          · exact mem_familyUnionProduct.mpr ⟨A,a,∅,by simp [M],union_empty _⟩
          · obtain ⟨i,ii,h⟩ := mem_biUnion.mp a
            obtain ⟨Q,q,rfl⟩ := mem_image.mp h
            exact mem_familyUnionProduct.mpr ⟨Q,q,squareModuleSingle i,
              mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ ii))),rfl⟩
        · obtain ⟨i,ii,h⟩ := mem_biUnion.mp a
          obtain ⟨Q,q,rfl⟩ := mem_image.mp h
          exact mem_familyUnionProduct.mpr ⟨Q,q,squareModuleAdjacent i,
            mem_union_left _ (mem_union_right _ (mem_image_of_mem _ ii)),rfl⟩
      · obtain ⟨Q,q,C,c,rfl⟩ := mem_familyUnionProduct.mp a
        exact mem_familyUnionProduct.mpr ⟨Q,q,C,mem_union_right _ c,rfl⟩
  have jDis (Q : Finset (Fin 8)) (q : Q∈J) : Q∩K=∅ := by
    have qk := inter_subset_inter (jG Q q) (Subset.rfl : K⊆K)
    exact Subset.antisymm (sep ▸ qk) (empty_subset _)
  have coreEq (Q C : Finset (Fin 8)) (q : Q∈J) : (Q∪C)∩K=C∩K := by
    ext v
    constructor
    · intro hv
      obtain ⟨part,inside⟩ := mem_inter.mp hv
      rcases mem_union.mp part with hh|hh
      · have j := mem_inter.mpr ⟨hh,inside⟩
        rw [jDis Q q] at j
        exact False.elim (notMem_empty v j)
      · exact mem_inter.mpr ⟨hh,inside⟩
    · intro hv
      obtain ⟨vc,vk⟩ := mem_inter.mp hv
      exact mem_inter.mpr ⟨mem_union_right _ vc,vk⟩
  have xShape (i : Fin 4) (A : Finset (Fin 8)) (h : A∈X i) :
      A∩K=squareModuleSingle i∩K := by
    obtain ⟨Q,q,rfl⟩ := mem_image.mp h
    exact coreEq Q _ q
  have yShape (i : Fin 4) (A : Finset (Fin 8)) (h : A∈Y i) :
      A∩K=squareModuleAdjacent i∩K := by
    obtain ⟨Q,q,rfl⟩ := mem_image.mp h
    exact coreEq Q _ q
  have jRank (A : Finset (Fin 8)) (a : A∈J) : (A∩K).card=0 := by rw [jDis A a,card_empty]
  have xRank (A : Finset (Fin 8)) (a : A∈I.biUnion X) : (A∩K).card=2 := by
    obtain ⟨i,_,h⟩ := mem_biUnion.mp a
    rw [xShape i A h]
    exact (shapes i).2.2.1
  have yRank (A : Finset (Fin 8)) (a : A∈I.biUnion Y) : (A∩K).card=3 := by
    obtain ⟨i,_,h⟩ := mem_biUnion.mp a
    rw [yShape i A h]
    exact (shapes i).2.2.2
  have zRank (A : Finset (Fin 8)) (a : A∈Z) : (A∩K).card=4 := by
    obtain ⟨Q,q,C,c,rfl⟩ := mem_familyUnionProduct.mp a
    rw [coreEq Q C q,dense C c,kc]
  have dx : ∀ i∈I,∀ j∈I,i≠j → Disjoint (X i) (X j) := by
    intro i _ j _ n
    exact disjoint_left.mpr (fun A a b => (apart i j n).1 ((xShape i A a).symm.trans (xShape j A b)))
  have dy : ∀ i∈I,∀ j∈I,i≠j → Disjoint (Y i) (Y j) := by
    intro i _ j _ n
    exact disjoint_left.mpr (fun A a b => (apart i j n).2 ((yShape i A a).symm.trans (yShape j A b)))
  have d1 : Disjoint J (I.biUnion X) := disjoint_left.mpr (fun A a b => by
    have e := jRank A a
    have f := xRank A b
    omega)
  have d2 : Disjoint (J∪I.biUnion X) (I.biUnion Y) := disjoint_left.mpr (fun A a b => by
    have f := yRank A b
    rcases mem_union.mp a with a|a
    · have e := jRank A a
      omega
    · have e := xRank A a
      omega)
  have d3 : Disjoint (J∪I.biUnion X∪I.biUnion Y) Z := disjoint_left.mpr (fun A a b => by
    have f := zRank A b
    rcases mem_union.mp a with a|a
    · rcases mem_union.mp a with a|a
      · have e := jRank A a
        omega
      · have e := xRank A a
        omega
    · have e := yRank A a
      omega)
  have zPos (A : Finset (Fin 8)) (a : A∈Z) : 0≤w A := by
    obtain ⟨Q,q,C,c,rfl⟩ := mem_familyUnionProduct.mp a
    exact cert.positiveDense C c Q (sub Q q)
  have denseFull : (univ:Finset (Fin 8))∈Z :=
    mem_familyUnionProduct.mpr ⟨Q₀,q₀,univ,full,by ext x; simp⟩
  have rawB :
      (∑ Q∈J,squareLocalBase w Q) =
        4*(∑ Q∈J,w Q) +
        2*(∑ i∈I,∑ Q∈J,w (Q∪squareModuleSingle i)) +
        (∑ i∈I,∑ Q∈J,w (Q∪squareModuleAdjacent i)) := by
    unfold squareLocalBase
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum]
    have h : (∑ Q∈J,∑ i∈I,w (Q∪squareModuleSingle i))=
        ∑ i∈I,∑ Q∈J,w (Q∪squareModuleSingle i) := sum_comm
    have h' : (∑ Q∈J,∑ i∈I,w (Q∪squareModuleAdjacent i))=
        ∑ i∈I,∑ Q∈J,w (Q∪squareModuleAdjacent i) := sum_comm
    exact congrArg₂ (·+·) (congrArg (fun X => 4*(∑ Q∈J,w Q)+2*X) h) h'
  have second (i : Fin 4) :
      (∑ Q∈J,w (Q∪squareModuleAdjacent i))≤4*(∑ P∈Y i,w P) := by
    have cap (B : Finset (Fin 8)) (_ : B∈Y i) :
        (J.filter (fun Q => Q∪squareModuleAdjacent i=B)).card≤4 := by
      have h := union_gate_trace_fiber_card J G (squareModuleAdjacent i) B jG
      rw [(shapes i).2.1] at h
      exact h
    have h := signed_image_budget J (fun Q => Q∪squareModuleAdjacent i) w 4 (by decide) cap
    have zero : (∑ P∈Y i,signedImageDeficit (w P))=0 := by
      apply sum_eq_zero
      intro A a
      obtain ⟨Q,q,rfl⟩ := mem_image.mp a
      have p := cert.positive2 i Q (sub Q q)
      exact max_eq_left (by omega)
    change (∑ Q∈J,w (Q∪squareModuleAdjacent i))≤4*(∑ P∈Y i,w P)+
      (4-1)*(∑ P∈Y i,signedImageDeficit (w P)) at h
    simpa [zero] using h
  have secondSum := sum_le_sum (fun i (_ : i∈I) => second i)
  rw [←mul_sum] at secondSum
  have first (C : ℤ) (correct : ∀ i : Fin 4,
      (∑ P∈X i,signedImageDeficit (w P))≤C) :
      (∑ i∈I,∑ Q∈J,w (Q∪squareModuleSingle i))≤
        2*(∑ i∈I,∑ P∈X i,w P)+4*C := by
    have each (i : Fin 4) : (∑ Q∈J,w (Q∪squareModuleSingle i))≤2*(∑ P∈X i,w P)+C := by
      have cap (B : Finset (Fin 8)) (_ : B∈X i) :
          (J.filter (fun Q => Q∪squareModuleSingle i=B)).card≤2 := by
        have h := union_gate_trace_fiber_card J G (squareModuleSingle i) B jG
        rw [(shapes i).1] at h
        exact h
      have h := signed_image_budget J (fun Q => Q∪squareModuleSingle i) w 2 (by decide) cap
      change (∑ Q∈J,w (Q∪squareModuleSingle i))≤
        2*(∑ P∈X i,w P)+(2-1)*(∑ P∈X i,signedImageDeficit (w P)) at h
      have c := correct i
      omega
    have all := sum_le_sum (fun i (_ : i∈I) => each i)
    rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at all
    have ic : I.card=4 := by decide
    rw [ic] at all
    exact all
  have whole (C : ℤ) (correct : ∀ i : Fin 4, (∑ P∈X i,signedImageDeficit (w P))≤C) :
      (∑ Q∈J,squareLocalBase w Q) - 8*C + 4*(∑ P∈Z,w P) ≤ 4*(∑ P∈P,w P) := by
    have o := first C correct
    rw [split,sum_union d3,sum_union d2,sum_union d1,sum_biUnion dx,sum_biUnion dy,rawB]
    omega
  by_cases tiny : ∃ Q∈J,Q.card≤1
  · obtain ⟨Q,q,qs⟩ := tiny
    have cn (i : Fin 4) : (∑ P∈X i,signedImageDeficit (w P))≤cert.imageDeficit := by
      apply le_trans (sum_le_sum_of_subset_of_nonneg
        (image_subset_image (show J⊆G.powerset from sub)) (by intro i _ _; exact le_max_left _ _))
        (cert.negative1 i)
    have actual := whole cert.imageDeficit cn
    have pays : cert.denseCreditTiny≤∑ P∈Z,w P := by
      refine (cert.tiny Q (sub Q q) qs).trans (sum_le_sum_of_subset_of_nonneg ?_ (by intro x hx _; exact zPos x hx))
      intro C c
      obtain ⟨mem,s⟩ := mem_filter.mp c
      exact mem_familyUnionProduct.mpr ⟨Q,q,C,mem,union_eq_right.mpr s⟩
    have deficit : (∑ P∈J, if P=∅ then cert.emptyDeficit else
        if P.card=1 then cert.singletonDeficit else 0)≤cert.emptyDeficit+4*cert.singletonDeficit := by
      have e : (∑ P∈J,if P=∅ then cert.emptyDeficit else 0)≤cert.emptyDeficit := by
        rw [sum_ite_eq']
        split
        · exact le_refl _
        · exact cert.emptyPos
      have s : (∑ P∈J,if P.card=1 then cert.singletonDeficit else 0)≤4*cert.singletonDeficit := by
        rw [←sum_filter,sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ cert.singlePos
        have h : J.filter (fun P => P.card=1)⊆G.powersetCard 1 := by
          intro P r
          obtain ⟨p,r⟩ := mem_filter.mp r
          exact mem_powersetCard.mpr ⟨jG P p,r⟩
        have h := card_le_card h
        rw [card_powersetCard,gc,Nat.choose_one_right] at h
        exact_mod_cast h
      have eq : (∑ P∈J,if P=∅ then cert.emptyDeficit else
            if P.card=1 then cert.singletonDeficit else 0)=
          (∑ P∈J,if P=∅ then cert.emptyDeficit else 0)+
          (∑ P∈J,if P.card=1 then cert.singletonDeficit else 0) := by
        rw [←sum_add_distrib]
        apply sum_congr rfl
        intro P _
        by_cases n : P=∅ <;> simp [n]
      rw [eq]
      omega
    have h := sum_le_sum (fun P p => cert.localBase P (sub P p))
    rw [sum_neg_distrib] at h
    have w := cert.tinyBudget
    omega
  · push Not at tiny
    have jLarge : J⊆G.powerset.filter (fun P => 2≤P.card) := by
      intro P p
      exact mem_filter.mpr ⟨sub P p,by have h := tiny P p; omega⟩
    have cn (i : Fin 4) : (∑ P∈X i,signedImageDeficit (w P))≤cert.imageDeficitLarge := by
      exact (sum_le_sum_of_subset_of_nonneg (image_subset_image jLarge)
        (by intro i _ _; exact le_max_left _ _)).trans (cert.negative1Large i)
    have actual := whole cert.imageDeficitLarge cn
    have pays := cert.full.trans (single_le_sum (fun A a => zPos A a) denseFull)
    have good : 0≤∑ Q∈J,squareLocalBase w Q := by
      apply sum_nonneg
      intro Q q
      have h := tiny Q q
      have n : Q≠∅ := by
        intro e
        rw [e,card_empty] at h
        omega
      have n' : Q.card≠1 := by omega
      simpa [n,n'] using cert.localBase Q (sub Q q)
    have w := cert.largeBudget
    omega

/-- An arbitrary outside family can touch the four gates of a private
square without destroying the local witness. -/
theorem generated_private_square_has_weighted_witness
    {V : Type*} [DecidableEq V] (f : Fin 8 ↪ V) (E : Finset (Finset V))
    (outside : ∀ A∈E,A∩((univ:Finset (Fin 8)).map f)⊆squareModuleGates.map f) :
    ∃ x∈((univ:Finset (Fin 8)).map f),
      0≤score (generatedFamily (E∪familyMap f squareModuleGenerators)) x := by
  classical
  let K : Finset (Fin 8) := univ
  have core : (K.map f).Nonempty := ⟨f 0,mem_map.mpr ⟨0,mem_univ _,rfl⟩⟩
  refine generated_local_module_transfer E (familyMap f squareModuleGenerators)
    (K.map f) (squareModuleGates.map f) (K.map f) Subset.rfl core ?_ outside ?_
  · intro A a
    obtain ⟨P,_,rfl⟩ := mem_familyMap.mp a
    exact map_subset_map.mpr (subset_univ _)
  · intro J j
    rw [←familyMap_generated]
    refine local_module_balance_relabel f (generatedFamily squareModuleGenerators)
      squareModuleGates K ?_ J j
    intro H h
    exact ⟨square_module_local_aggregate squareWeighted squareWeightedBudget H h,
      square_module_local_aggregate squareOrdinary squareOrdinaryBudget H h⟩

#print axioms square_module_local_aggregate
#print axioms generated_private_square_has_weighted_witness
end UnionClosedBoundary
