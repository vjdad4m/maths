import CardinalitySharedPointProductWitness

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

def tiedOn (F : Finset (Finset V)) (K : Finset V) : Prop :=
  ∀ A∈F, Disjoint A K ∨ K⊆A

def pruneFamily (F : Finset (Finset V)) (D : Finset V) : Finset (Finset V) :=
  F.image (fun A => A\D)

omit [DecidableEq V] in
private theorem tied_memberships
    {F : Finset (Finset V)} {K A : Finset V} {s x : V}
    (tied : tiedOn F K) (a : A∈F) (sk : s∈K) (xk : x∈K) :
    x∈A ↔ s∈A := by
  rcases tied A a with d|sub
  · exact iff_of_false (fun xa => Finset.disjoint_left.mp d xa xk)
      (fun sa => Finset.disjoint_left.mp d sa sk)
  · exact iff_of_true (sub xk) (sub sk)

private theorem prune_tied_inj {F : Finset (Finset V)} {K : Finset V} {s : V}
    (sk : s∈K) (tied : tiedOn F K) :
    Set.InjOn (fun A : Finset V => A\K.erase s) (↑F : Set (Finset V)) := by
  intro A a B b eq
  change A\K.erase s=B\K.erase s at eq
  have no : s∉K.erase s := notMem_erase _ _
  have other (x : V) (not : x∉K.erase s) : x∈A ↔ x∈B := by
    have same : x∈A\K.erase s ↔ x∈B\K.erase s := by rw [eq]
    simpa only [mem_sdiff,not,not_false_eq_true,and_true] using same
  ext x
  by_cases xin : x∈K.erase s
  · have xk := (mem_erase.mp xin).2
    exact (tied_memberships tied a sk xk).trans ((other s no).trans (tied_memberships tied b sk xk).symm)
  · exact other x xin

private theorem raised_card_eq_membership_filter (F : Finset (Finset V)) (s : V) :
    (raisedFootprints F s).card=(F.filter (fun A => s∈A)).card := by
  unfold raisedFootprints
  apply card_image_of_injOn
  intro A a B b e
  have ha := (mem_filter.mp a).2
  have hb := (mem_filter.mp b).2
  change A.erase s=B.erase s at e
  rw [←insert_erase ha,←insert_erase hb,e]

theorem ordinary_prune_tied
    (F : Finset (Finset V)) (K : Finset V) (s : V) (sk : s∈K) (tied : tiedOn F K) :
    (∑ A∈pruneFamily F (K.erase s),if s∈A then (1:ℤ) else -1)=
      ∑ A∈F,if s∈A then (1:ℤ) else -1 := by
  classical
  unfold pruneFamily
  rw [sum_image (prune_tied_inj sk tied)]
  apply sum_congr rfl
  intro A _
  simp [mem_sdiff]

/-- Restoring the deleted points of a tied block adds its size minus
one to the score contribution of each present member. -/
theorem score_prune_tied_bonus
    (F : Finset (Finset V)) (K : Finset V) (s : V) (sk : s∈K) (tied : tiedOn F K) :
    score F s=scoreWithBlockBonus (pruneFamily F (K.erase s)) s ((K.erase s).card:ℤ) := by
  classical
  let D := K.erase s
  have no : s∉D := notMem_erase _ _
  have smaller : D⊆K := erase_subset _ _
  have byS (A : Finset V) (h : A∈F) :
      contribution s A=contribution s (A\D)+(if s∈A then (D.card:ℤ) else 0) := by
    have test : s∈A\D ↔ s∈A := by simp [mem_sdiff,no]
    rcases tied A h with dis|sub
    · have absent : s∉A := fun m => Finset.disjoint_left.mp dis m sk
      have e : A\D=A := by
        apply sdiff_eq_left.mpr
        exact dis.mono_right smaller
      simp [e,absent]
    · have sa := sub sk
      have sd : D⊆A := smaller.trans sub
      have sze : (A\D).card=A.card-D.card := card_sdiff_of_subset sd
      have le := card_le_card sd
      simp [contribution,sa,test,sze]
      omega
  have stamp :
      (pruneFamily F D).filter (fun A => s∈A)=
        (F.filter (fun A => s∈A)).image (fun A => A\D) := by
    ext A
    constructor
    · intro h
      obtain ⟨ha,sa⟩ := mem_filter.mp h
      obtain ⟨B,b,rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨B,mem_filter.mpr ⟨b,(mem_sdiff.mp sa).1⟩,rfl⟩
    · intro h
      obtain ⟨B,b,rfl⟩ := mem_image.mp h
      obtain ⟨bf,bs⟩ := mem_filter.mp b
      exact mem_filter.mpr ⟨mem_image.mpr ⟨B,bf,rfl⟩,mem_sdiff.mpr ⟨bs,no⟩⟩
  have presentCard : (raisedFootprints (pruneFamily F D) s).card=
      (F.filter (fun A => s∈A)).card := by
    rw [raised_card_eq_membership_filter,stamp]
    apply card_image_of_injOn
    intro A a B b eq
    exact prune_tied_inj sk tied (mem_filter.mp a).1 (mem_filter.mp b).1 eq
  unfold scoreWithBlockBonus score
  change (∑ A∈F,contribution s A)=
    (∑ A∈pruneFamily F D,contribution s A)+(D.card:ℤ)*((raisedFootprints (pruneFamily F D) s).card:ℤ)
  rw [sum_congr rfl byS,sum_add_distrib,presentCard]
  unfold pruneFamily
  rw [sum_image (prune_tied_inj sk tied),←sum_filter,sum_const,nsmul_eq_mul]
  ring

theorem prune_union_product
    (G J : Finset (Finset V)) (D : Finset V) :
    pruneFamily (disjointFamilyProduct G J) D=
      disjointFamilyProduct (pruneFamily G D) (pruneFamily J D) := by
  have join (A B : Finset V) : (A∪B)\D=(A\D)∪(B\D) := by
    ext x
    simp only [mem_sdiff,mem_union]
    tauto
  ext R
  constructor
  · intro r
    obtain ⟨T,t,e⟩ := mem_image.mp r
    obtain ⟨A,a,B,b,rfl⟩ := mem_familyUnionProduct.mp t
    exact mem_familyUnionProduct.mpr
      ⟨A\D,mem_image.mpr ⟨A,a,rfl⟩,B\D,mem_image.mpr ⟨B,b,rfl⟩,(join A B).symm.trans e⟩
  · intro r
    obtain ⟨A,a,B,b,e⟩ := mem_familyUnionProduct.mp r
    obtain ⟨C,c,rfl⟩ := mem_image.mp a
    obtain ⟨E,e',rfl⟩ := mem_image.mp b
    exact mem_image.mpr ⟨C∪E,mem_familyUnionProduct.mpr ⟨C,c,E,e',rfl⟩,(join C E).trans e⟩

theorem tiedOn_union_product {G J : Finset (Finset V)} {K : Finset V}
    (g : tiedOn G K) (j : tiedOn J K) : tiedOn (disjointFamilyProduct G J) K := by
  intro X h
  obtain ⟨A,a,B,b,rfl⟩ := mem_familyUnionProduct.mp h
  rcases g A a with dis|sub
  · rcases j B b with d|s
    · exact Or.inl (disjoint_union_left.mpr ⟨dis,d⟩)
    · exact Or.inr (s.trans subset_union_right)
  · exact Or.inr (sub.trans subset_union_left)

/-- A tied block is a genuine multiple-point gluing rule. If each
member of either factor contains all or none of the common block,
a point in that block which is a double witness in one factor
remains a double witness in the joined family. -/
theorem tied_block_double_witness_union_product
    (G J : Finset (Finset V)) (U W K : Finset V) (s : V) (sk : s∈K)
    (sep : Disjoint (U\K) (W\K))
    (gSupport : ∀ A∈G,A⊆U) (jSupport : ∀ A∈J,A⊆W)
    (tg : tiedOn G K) (tj : tiedOn J K)
    (weighted : 0≤score G s) (ordinary : 0≤∑ A∈G,if s∈A then (1:ℤ) else -1) :
    0≤score (disjointFamilyProduct G J) s ∧
      0≤∑ A∈disjointFamilyProduct G J,if s∈A then (1:ℤ) else -1 := by
  classical
  let D := K.erase s
  have erasePrune (Q : Finset V) : (Q\D).erase s⊆Q\K := by
    intro x hx
    obtain ⟨ne,p⟩ := mem_erase.mp hx
    obtain ⟨xq,no⟩ := mem_sdiff.mp p
    exact mem_sdiff.mpr ⟨xq,fun xk => no (mem_erase.mpr ⟨ne,xk⟩)⟩
  have d : Disjoint ((U\D).erase s) ((W\D).erase s) := sep.mono (erasePrune U) (erasePrune W)
  have g (A : Finset V) (a : A∈pruneFamily G D) : A⊆U\D := by
    obtain ⟨B,b,rfl⟩ := mem_image.mp a
    exact sdiff_subset_sdiff (gSupport B b) (subset_refl _)
  have j (A : Finset V) (a : A∈pruneFamily J D) : A⊆W\D := by
    obtain ⟨B,b,rfl⟩ := mem_image.mp a
    exact sdiff_subset_sdiff (jSupport B b) (subset_refl _)
  have bw : 0≤scoreWithBlockBonus (pruneFamily G D) s (D.card:ℤ) := by
    rw [←score_prune_tied_bonus G K s sk tg]
    exact weighted
  have bo : 0≤∑ A∈pruneFamily G D,if s∈A then (1:ℤ) else -1 := by
    rw [ordinary_prune_tied G K s sk tg]
    exact ordinary
  have joined := shared_point_bonus_double_witness_union_product
    (pruneFamily G D) (pruneFamily J D) s (U\D) (W\D) (D.card:ℤ)
    (Int.natCast_nonneg _) d g j bw bo
  have tiedJoin := tiedOn_union_product tg tj
  rw [←prune_union_product G J D,←score_prune_tied_bonus _ K s sk tiedJoin,
    ordinary_prune_tied _ K s sk tiedJoin] at joined
  exact joined

#print axioms score_prune_tied_bonus
#print axioms tied_block_double_witness_union_product
end UnionClosedBoundary
