import CardinalityElevenOuterQuinticBudget

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem core_split (K A : Finset V) : (A∩K)∪(A\K)=A := by
  ext x
  simp only [mem_union,mem_inter,mem_sdiff]
  tauto

private theorem core_split_card (K A : Finset V) :
    (A∩K).card+(A\K).card=A.card := by
  have d : Disjoint (A∩K) (A\K) := by
    apply disjoint_left.mpr
    intro x h g
    exact (mem_sdiff.mp g).2 (mem_inter.mp h).2
  rw [← card_union_of_disjoint d, core_split]

/-- If every five-set of a union-closed family contains the same
four-set, distinct petals severely restrict the inner triples and
quartics. All positive-size unions of petals are available. -/
theorem four_core_arm_budget
    (F : Finset (Finset V)) (U K : Finset V) (u11 : U.card=11)
    (k4 : K.card=4) (kU : K⊆U)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (core : ∀ A∈F,A.card=5 → K⊆A) :
    let Q := F.filter (fun A => A.card=5)
    let P := Q.biUnion id \ K
    let I := fun r => F.filter (fun A => A.card=r ∧ insideQuintic F A)
    P.card≤7 ∧ Q.card≤P.card ∧ (I 4).card≤5 ∧
      (I 3).card≤4+max 6 (2*P.card) ∧
      (∀ r>0, P.card.choose r≤(F.filter (fun A => A.card=4+r)).card) := by
  classical
  dsimp only
  let Q := F.filter (fun A => A.card=5)
  let P := Q.biUnion id \ K
  let I (r : ℕ) := F.filter (fun A => A.card=r ∧ insideQuintic F A)
  have form (A : Finset V) (aF : A∈F) (a5 : A.card=5) :
      ∃ x∈P, A=insert x K := by
    have kA := core A aF a5
    have sz : (A\K).card=1 := by rw [card_sdiff_of_subset kA,a5,k4]
    obtain ⟨x,e⟩ := card_eq_one.mp sz
    have hx : x∈A\K := e.symm ▸ mem_singleton_self x
    have xA := (mem_sdiff.mp hx).1
    have xK := (mem_sdiff.mp hx).2
    have xP : x∈P := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨aF,a5⟩,xA⟩,xK⟩
    exact ⟨x,xP,(eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨xA,kA⟩)
      (by rw [a5,card_insert_of_notMem xK,k4])).symm⟩
  have ps : P⊆U\K := by
    intro x xp
    obtain ⟨m,n⟩ := mem_sdiff.mp xp
    obtain ⟨A,aQ,xA⟩ := mem_biUnion.mp m
    exact mem_sdiff.mpr ⟨hsub _ (mem_filter.mp aQ).1 xA,n⟩
  have p7 : P.card≤7 := by
    have t := card_le_card ps
    rwa [card_sdiff_of_subset kU,u11,k4] at t
  have qle : Q.card≤P.card := by
    have incl : Q⊆P.image (fun x => insert x K) := by
      intro A h
      obtain ⟨aF,a5⟩ := mem_filter.mp h
      obtain ⟨x,xP,e⟩ := form A aF a5
      exact mem_image.mpr ⟨x,xP,e.symm⟩
    exact (card_le_card incl).trans card_image_le
  have armF (x : V) (xP : x∈P) : insert x K∈F := by
    obtain ⟨m,xK⟩ := mem_sdiff.mp xP
    obtain ⟨A,aQ,xA⟩ := mem_biUnion.mp m
    obtain ⟨aF,a5⟩ := mem_filter.mp aQ
    change x∈A at xA
    have e : insert x K=A := eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨xA,core A aF a5⟩)
      (by rw [a5,card_insert_of_notMem xK,k4])
    rw [e]
    exact aF
  have petal_union (J : Finset V) (jp : J⊆P) (jn : J.Nonempty) : K∪J∈F := by
    induction J using Finset.induction_on with
    | empty => simp at jn
    | insert x J xJ IH =>
      have xp : x∈P := jp (mem_insert_self _ _)
      by_cases h : J.Nonempty
      · have v := IH (fun y hy => jp (mem_insert_of_mem hy)) h
        have g := hu _ (armF x xp) _ v
        convert g using 1
        ext y
        simp only [mem_union,mem_insert]
        tauto
      · have e := not_nonempty_iff_eq_empty.mp h
        rw [e,insert_empty,union_singleton]
        exact armF x xp
  have layers (r : ℕ) (pos : 0<r) : P.card.choose r≤(F.filter (fun A => A.card=4+r)).card := by
    let L := P.powersetCard r
    let map (J : Finset V) := K∪J
    have sub : L.image map⊆F.filter (fun A => A.card=4+r) := by
      intro A a
      obtain ⟨J,jL,rfl⟩ := mem_image.mp a
      obtain ⟨jp,jr⟩ := mem_powersetCard.mp jL
      have ds : Disjoint K J := by
        apply disjoint_left.mpr
        intro x k j
        exact (mem_sdiff.mp (jp j)).2 k
      refine mem_filter.mpr ⟨petal_union J jp (card_pos.mp (jr.symm ▸ pos)),?_⟩
      change (K∪J).card=4+r
      rw [card_union_of_disjoint ds,k4,jr]
    have recov (J : Finset V) (jL : J∈L) : (map J)\K=J := by
      have jp := (mem_powersetCard.mp jL).1
      ext x
      simp only [map,mem_sdiff,mem_union]
      exact ⟨fun ⟨l,n⟩ => l.resolve_left n,fun j => ⟨Or.inr j,(mem_sdiff.mp (jp j)).2⟩⟩
    have inject : Set.InjOn map (↑L : Set (Finset V)) := by
      intro X xL Y yL eq
      have q := congrArg (fun Z : Finset V => Z\K) eq
      rwa [recov X xL,recov Y yL] at q
    have e := card_le_card sub
    rwa [card_image_of_injOn inject,card_powersetCard] at e
  have traced (A : Finset V) (p : insideQuintic F A) (notcore : ¬A⊆K) :
      ∃ x∈P, A\K={x} := by
    obtain ⟨B,bF,b5,aB⟩ := p
    obtain ⟨x,xP,e⟩ := form B bF b5
    have inc : A\K⊆{x} := by
      intro y yh
      obtain ⟨ya,yk⟩ := mem_sdiff.mp yh
      have yi : y∈insert x K := e ▸ aB ya
      exact mem_singleton.mpr ((mem_insert.mp yi).resolve_right yk)
    have ne : (A\K).Nonempty := by
      by_contra no
      apply notcore
      intro y ya
      by_contra yk
      exact no ⟨y,mem_sdiff.mpr ⟨ya,yk⟩⟩
    obtain ⟨y,yS⟩ := ne
    have yx := mem_singleton.mp (inc yS)
    exact ⟨x,xP,Subset.antisymm inc (singleton_subset_iff.mpr (yx ▸ yS))⟩
  have forbid (A B : Finset V) (aF : A∈F) (bF : B∈F) (x y : V) (xy : x≠y)
      (ax : A\K={x}) (byy : B\K={y}) (bad : ((A∩K)∪(B∩K)).card=3) : False := by
    have eq1 : (A∪B)∩K=(A∩K)∪(B∩K) := by
      ext i
      simp only [mem_union,mem_inter]
      tauto
    have eq2 : (A∪B)\K=(A\K)∪(B\K) := by
      ext i
      simp only [mem_union,mem_sdiff]
      tauto
    have sz := core_split_card K (A∪B)
    rw [eq1,eq2,ax,byy,bad,singleton_union,card_insert_of_notMem
      (by simpa only [mem_singleton] using xy),card_singleton] at sz
    have k := core _ (hu _ aF _ bF) (by omega)
    have c := card_le_card (subset_inter k (Subset.rfl : K⊆K))
    rw [eq1,bad,k4] at c
    omega
  let J (r : ℕ) := (I r).filter (fun A => ¬A⊆K)
  let arm (r : ℕ) (x : V) := (I r).filter (fun A => A\K={x})
  have cover (r : ℕ) : I r ⊆ K.powersetCard r∪J r := by
    intro A aI
    by_cases c : A⊆K
    · exact mem_union_left _ (mem_powersetCard.mpr ⟨c,(mem_filter.mp aI).2.1⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨aI,c⟩)
  have count (r : ℕ) : (I r).card ≤ Nat.choose 4 r+(J r).card := by
    have h := (card_le_card (cover r)).trans (card_union_le _ _)
    rwa [card_powersetCard,k4] at h
  have j4 : (J 4).card≤4 := by
    let tr (A : Finset V) := A∩K
    have into : (J 4).image tr⊆K.powersetCard 3 := by
      intro T t
      obtain ⟨A,ha,rfl⟩ := mem_image.mp t
      obtain ⟨aI,n⟩ := mem_filter.mp ha
      obtain ⟨_,a4,ins⟩ := mem_filter.mp aI
      obtain ⟨_,_,ax⟩ := traced A ins n
      have sz := core_split_card K A
      rw [ax,card_singleton,a4] at sz
      refine mem_powersetCard.mpr ⟨inter_subset_right,?_⟩
      change (A∩K).card=3
      omega
    have inject : Set.InjOn tr (↑(J 4) : Set (Finset V)) := by
      intro A aJ B bJ e
      obtain ⟨aI,na⟩ := mem_filter.mp (show A∈J 4 from aJ)
      obtain ⟨bI,nb⟩ := mem_filter.mp (show B∈J 4 from bJ)
      obtain ⟨aF,a4,ai⟩ := mem_filter.mp aI
      obtain ⟨bF,_,bi⟩ := mem_filter.mp bI
      obtain ⟨x,_,ax⟩ := traced A ai na
      obtain ⟨y,_,byy⟩ := traced B bi nb
      change A∩K=B∩K at e
      by_cases xy : x=y
      · rw [←core_split K A,←core_split K B,e,ax,byy,xy]
      · have s := core_split_card K A
        rw [ax,card_singleton,a4] at s
        exact False.elim (forbid A B aF bF x y xy ax byy (by rw [←e,union_self]; omega))
    have d := card_le_card into
    rwa [card_image_of_injOn inject,card_powersetCard,k4] at d
  have arm_triple (x : V) (A : Finset V) (a : A∈arm 3 x) : (A∩K).card=2 := by
    obtain ⟨aI,out⟩ := mem_filter.mp a
    have h := core_split_card K A
    rw [out,card_singleton,(mem_filter.mp aI).2.1] at h
    omega
  have arm_inj (x : V) : Set.InjOn (fun A : Finset V => A∩K) (↑(arm 3 x) : Set (Finset V)) := by
    intro A a B b e
    change A∩K=B∩K at e
    rw [←core_split K A,←core_split K B,e,(mem_filter.mp a).2,(mem_filter.mp b).2]
  have arm6 (x : V) : (arm 3 x).card≤6 := by
    have sub : (arm 3 x).image (fun A => A∩K)⊆K.powersetCard 2 := by
      intro T t
      obtain ⟨A,a,rfl⟩ := mem_image.mp t
      exact mem_powersetCard.mpr ⟨inter_subset_right,arm_triple x A a⟩
    have d := card_le_card sub
    rwa [card_image_of_injOn (arm_inj x),card_powersetCard,k4] at d
  have arm2 (x y : V) (xy : x≠y) (B : Finset V) (b : B∈arm 3 y) : (arm 3 x).card≤2 := by
    let S := B∩K
    have sub : (arm 3 x).image (fun A => A∩K)⊆{S,K\S} := by
      intro T t
      obtain ⟨A,a,rfl⟩ := mem_image.mp t
      have a2 := arm_triple x A a
      have b2 := arm_triple y B b
      have c := card_union_add_card_inter (A∩K) (B∩K)
      rw [a2,b2] at c
      have ne3 : ((A∩K)∪(B∩K)).card≠3 := fun e => forbid A B
        (mem_filter.mp (mem_filter.mp a).1).1 (mem_filter.mp (mem_filter.mp b).1).1
        x y xy (mem_filter.mp a).2 (mem_filter.mp b).2 e
      by_cases e : (A∩K)∩(B∩K)=∅
      · have subset : A∩K⊆K\S := by
          intro i z
          exact mem_sdiff.mpr ⟨(mem_inter.mp z).2,fun b => notMem_empty _ (e ▸ mem_inter.mpr ⟨z,b⟩)⟩
        have eq := eq_of_subset_of_card_le subset (by
          rw [card_sdiff_of_subset (inter_subset_right : S⊆K),k4,show S.card=2 from b2,a2])
        exact mem_insert_of_mem (mem_singleton.mpr eq)
      · have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
        have aa := card_le_card (inter_subset_left : (A∩K)∩(B∩K)⊆A∩K)
        have bb := card_le_card (inter_subset_right : (A∩K)∩(B∩K)⊆B∩K)
        have p := eq_of_subset_of_card_le (inter_subset_left : (A∩K)∩(B∩K)⊆A∩K) (by omega)
        have q := eq_of_subset_of_card_le (inter_subset_right : (A∩K)∩(B∩K)⊆B∩K) (by omega)
        exact mem_insert.mpr (Or.inl (p.symm.trans q))
    have low := card_le_card sub
    rw [card_image_of_injOn (arm_inj x)] at low
    exact low.trans card_le_two
  have j3 : (J 3).card≤max 6 (2*P.card) := by
    have cov : J 3⊆P.biUnion (arm 3) := by
      intro A a
      obtain ⟨aI,n⟩ := mem_filter.mp a
      obtain ⟨x,xp,eq⟩ := traced A (mem_filter.mp aI).2.2 n
      exact mem_biUnion.mpr ⟨x,xp,mem_filter.mpr ⟨aI,eq⟩⟩
    by_cases two : ∃ x∈P, ∃ y∈P, x≠y ∧ (arm 3 x).Nonempty ∧ (arm 3 y).Nonempty
    · obtain ⟨x,xp,y,yp,xy,⟨A,a⟩,⟨B,b⟩⟩ := two
      have d : (∑ z∈P, (arm 3 z).card)≤∑ _∈P, (2:ℕ) := by
        apply sum_le_sum
        intro z _
        by_cases zx : z=x
        · exact arm2 z y (fun zy => xy (zx.symm.trans zy)) B b
        · exact arm2 z x zx A a
      have e := (card_le_card cov).trans (card_biUnion_le.trans d)
      have t : (J 3).card≤2*P.card := by simpa [Nat.mul_comm] using e
      exact t.trans (le_max_right _ _)
    · by_cases non : ∃ x∈P, (arm 3 x).Nonempty
      · obtain ⟨x,xp,hx⟩ := non
        have s : J 3⊆arm 3 x := by
          intro A a
          obtain ⟨y,yp,b⟩ := mem_biUnion.mp (cov a)
          by_cases e : y=x
          · exact e ▸ b
          · exact False.elim (two ⟨y,yp,x,xp,e,⟨A,b⟩,hx⟩)
        exact ((card_le_card s).trans (arm6 x)).trans (le_max_left _ _)
      · have zero : J 3=∅ := eq_empty_iff_forall_notMem.mpr (fun A h => by
          obtain ⟨x,xp,w⟩ := mem_biUnion.mp (cov h)
          exact non ⟨x,xp,⟨A,w⟩⟩)
        rw [zero,card_empty]
        exact Nat.zero_le _
  have q3 := count 3
  have q4 := count 4
  have c3 : Nat.choose 4 3=4 := by decide
  have c4 : Nat.choose 4 4=1 := by decide
  change P.card≤7 ∧ Q.card≤P.card ∧ (I 4).card≤5 ∧ (I 3).card≤4+max 6 (2*P.card) ∧ _
  exact ⟨p7,qle,by omega,by omega,layers⟩

#print axioms four_core_arm_budget
end UnionClosedBoundary
