import CardinalityGeneratedSharedPoint
import Mathlib.Data.Finset.SDiff

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- A size-increasing, injective map from missing to present members
proves the weighted inequality at the chosen point. -/
theorem score_nonnegative_of_monotone_completion
    (F : Finset (Finset V)) (s : V) (f : Finset V→Finset V)
    (inside : ∀ A∈F,s∉A → f A∈F ∧ s∈f A)
    (inc : ∀ A∈F,s∉A → A⊆f A)
    (inject : ∀ A∈F,∀ B∈F,s∉A → s∉B → f A=f B → A=B) :
    0≤score F s := by
  classical
  apply (score_nonneg_iff F s).mpr
  let D := F.filter (fun A => s∉A)
  let E := F.filter (fun A => s∈A)
  have inj : Set.InjOn f (↑D : Set (Finset V)) :=
    fun A a B b h => inject A (mem_filter.mp a).1 B (mem_filter.mp b).1
      (mem_filter.mp a).2 (mem_filter.mp b).2 h
  have sub : D.image f⊆E := by
    intro B b
    obtain ⟨A,a,rfl⟩ := mem_image.mp b
    obtain ⟨aF,no⟩ := mem_filter.mp a
    exact mem_filter.mpr (inside A aF no)
  change (∑ A∈D,(A.card+1))≤∑ A∈E,A.card
  calc
    _ ≤ ∑ A∈D,(f A).card := by
      apply sum_le_sum
      intro A a
      obtain ⟨aF,no⟩ := mem_filter.mp a
      have ss : A⊂f A := Finset.ssubset_iff_subset_ne.mpr ⟨inc A aF no,fun eq =>
        no (eq.symm ▸ (inside A aF no).2)⟩
      exact card_lt_card ss
    _ = ∑ A∈D.image f,A.card := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset sub

/-- An exterior completion preserving all shared bits other than the
point being inserted survives arbitrary overlap of the shared block.
Unlike tied-block joining, partial shared traces are permitted. -/
theorem framed_completion_untied_join
    (G J : Finset (Finset V)) (U W K : Finset V) (s : V) (sk : s∈K)
    (sep : Disjoint (U\K) (W\K))
    (gU : ∀ A∈G,A⊆U) (jW : ∀ B∈J,B⊆W)
    (extend : Finset V→Finset V)
    (extensions : ∀ A∈G,s∉A →
      (A\K)⊆extend (A\K) ∧ extend (A\K)⊆U\K ∧
        insert s (extend (A\K)∪(A∩K))∈G)
    (inject : ∀ A∈G,∀ B∈G,s∉A → s∉B →
      extend (A\K)=extend (B\K) → A\K=B\K) :
    0≤score (disjointFamilyProduct G J) s := by
  classical
  let P := U\K
  let F := disjointFamilyProduct G J
  let f (C : Finset V) := insert s ((C\P)∪extend (C∩P))
  have noP : s∉P := fun h => (mem_sdiff.mp h).2 sk
  have pW : Disjoint P W := by
    apply Finset.disjoint_left.mpr
    intro x xp xw
    exact Finset.disjoint_left.mp sep xp (mem_sdiff.mpr ⟨xw,(mem_sdiff.mp xp).2⟩)
  have identities (A B : Finset V) (a : A∈G) (b : B∈J) :
      (A∪B)∩P=A\K ∧ (A∪B)\P=(A∩K)∪B := by
    have aU := gU A a
    have noB (x : V) (hb : x∈B) : x∉P := fun xp => Finset.disjoint_left.mp pW xp (jW B b hb)
    constructor
    · ext x
      constructor
      · intro h
        obtain ⟨inAB,xp⟩ := mem_inter.mp h
        have xa := (mem_union.mp inAB).resolve_right (fun xb => noB x xb xp)
        exact mem_sdiff.mpr ⟨xa,(mem_sdiff.mp xp).2⟩
      · intro h
        obtain ⟨xa,not⟩ := mem_sdiff.mp h
        exact mem_inter.mpr ⟨mem_union_left _ xa,mem_sdiff.mpr ⟨aU xa,not⟩⟩
    · ext x
      constructor
      · intro h
        obtain ⟨ab,no⟩ := mem_sdiff.mp h
        rcases mem_union.mp ab with xa|xb
        · have xK : x∈K := by
            by_contra xOut
            exact no (mem_sdiff.mpr ⟨aU xa,xOut⟩)
          exact mem_union_left _ (mem_inter.mpr ⟨xa,xK⟩)
        · exact mem_union_right _ xb
      · intro h
        rcases mem_union.mp h with left|right
        · obtain ⟨xa,xk⟩ := mem_inter.mp left
          exact mem_sdiff.mpr ⟨mem_union_left _ xa,fun p => (mem_sdiff.mp p).2 xk⟩
        · exact mem_sdiff.mpr ⟨mem_union_right _ right,noB x right⟩
  have chooseC (C : Finset V) (c : C∈F) (cs : s∉C) :
      ∃ A∈G,s∉A ∧ C∩P=A\K ∧
      (C∩P)⊆extend (C∩P) ∧ extend (C∩P)⊆P ∧ f C∈F := by
    obtain ⟨A,a,B,b,rfl⟩ := mem_familyUnionProduct.mp c
    have notA : s∉A := fun h => cs (mem_union_left _ h)
    obtain ⟨bigger,target,done⟩ := extensions A a notA
    obtain ⟨l,r⟩ := identities A B a b
    refine ⟨A,a,notA,l,?_,?_,?_⟩
    · rwa [l]
    · rwa [l]
    apply mem_familyUnionProduct.mpr
    refine ⟨insert s (extend (A\K)∪(A∩K)),done,B,b,?_⟩
    unfold f
    rw [l,r]
    ext x
    simp only [mem_union,mem_insert]
    tauto
  have leftView (C : Finset V) (range : extend (C∩P)⊆P) :
      (f C)∩P=extend (C∩P) := by
    ext x
    constructor
    · intro h
      obtain ⟨y,xp⟩ := mem_inter.mp h
      rcases mem_insert.mp y with e|yes
      · exact False.elim (noP (e ▸ xp))
      rcases mem_union.mp yes with no|good
      · exact False.elim ((mem_sdiff.mp no).2 xp)
      · exact good
    · intro good
      exact mem_inter.mpr ⟨mem_insert_of_mem (mem_union_right _ good),range good⟩
  have otherView (C : Finset V) (cs : s∉C) (range : extend (C∩P)⊆P) :
      ((f C)\P).erase s=C\P := by
    ext x
    constructor
    · intro h
      obtain ⟨nx,y⟩ := mem_erase.mp h
      obtain ⟨inNew,out⟩ := mem_sdiff.mp y
      rcases mem_insert.mp inNew with xIs|sub
      · exact False.elim (nx xIs)
      exact (mem_union.mp sub).resolve_right (fun e => out (range e))
    · intro h
      obtain ⟨xc,no⟩ := mem_sdiff.mp h
      have ne : x≠s := fun e => cs (e ▸ xc)
      exact mem_erase.mpr ⟨ne, mem_sdiff.mpr ⟨mem_insert_of_mem (mem_union_left _ h),no⟩⟩
  apply score_nonnegative_of_monotone_completion F s f
  · intro C c cs
    obtain ⟨A,a,no,l,big,range,w⟩ := chooseC C c cs
    exact ⟨w,mem_insert_self ..⟩
  · intro C c cs x xc
    obtain ⟨A,a,no,l,big,range,w⟩ := chooseC C c cs
    by_cases xp : x∈P
    · exact mem_insert_of_mem (mem_union_right _ (big (mem_inter.mpr ⟨xc,xp⟩)))
    · exact mem_insert_of_mem (mem_union_left _ (mem_sdiff.mpr ⟨xc,xp⟩))
  · intro A a B b noA noB eq
    obtain ⟨C,c,nc,p,_,ac,_⟩ := chooseC A a noA
    obtain ⟨D,d,nd,q,_,bd,_⟩ := chooseC B b noB
    have sn : extend (A∩P)=extend (B∩P) := by rw [←leftView A ac,←leftView B bd,eq]
    rw [p,q] at sn
    have interEq : A∩P=B∩P := by rw [p,q,inject C c D d nc nd sn]
    have diffEq : A\P=B\P := by rw [←otherView A noA ac,←otherView B noB bd,eq]
    rw [←sdiff_union_inter A P,←sdiff_union_inter B P,diffEq,interEq]

#print axioms score_nonnegative_of_monotone_completion
#print axioms framed_completion_untied_join
end UnionClosedBoundary
