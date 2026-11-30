import CardinalityGraphIsolateBudget
import Mathlib.Algebra.BigOperators.Fin

namespace UnionClosedBoundary
open Finset
variable {X I : Type*} [DecidableEq X] [DecidableEq I]

noncomputable def booleanAvoid {I : Type*} (T : Finset X) (s : Finset I) (P : I→Finset X) :
    Finset (Finset X) := by
  classical
  exact T.powerset.filter (fun A => ∀ i∈s,¬P i⊆A)

omit [DecidableEq I] in
@[simp] theorem mem_boolean_avoid (T : Finset X) (s : Finset I) (P : I→Finset X)
    (A : Finset X) : A∈booleanAvoid T s P↔A⊆T∧∀ i∈s,¬P i⊆A := by
  classical
  simp [booleanAvoid]

private theorem avoid_one_factor (T : Finset X) (s : Finset I) (P : I→Finset X)
    (i : I) (ni : i∉s) (pT : P i⊆T) (dis : ∀ j∈s,Disjoint (P i) (P j)) :
    (booleanAvoid T (insert i s) P).card=
      (2^(P i).card-1)*(booleanAvoid (T\P i) s P).card := by
  classical
  let Q := P i
  let L := Q.powerset.erase Q
  let R := booleanAvoid (T\Q) s P
  let fn (p : Finset X × Finset X) := p.1∪p.2
  have Rsub (W : Finset X) (w : W∈R) : W⊆T\Q := (mem_boolean_avoid _ _ _ _).mp w |>.1
  have Lsub (W : Finset X) (w : W∈L) : W⊆Q := mem_powerset.mp (mem_erase.mp w).2
  have candidate (A : Finset X) (a : A∈booleanAvoid T (insert i s) P) :
      A∩Q∈L ∧ A\Q∈R := by
    obtain ⟨aT,av⟩ := (mem_boolean_avoid _ _ _ _).mp a
    constructor
    · refine mem_erase.mpr ⟨?_,mem_powerset.mpr inter_subset_right⟩
      intro e
      apply av i (mem_insert_self _ _)
      change Q⊆A
      rw [←e]
      exact inter_subset_left
    · apply (mem_boolean_avoid _ _ _ _).mpr
      exact ⟨fun x hx => mem_sdiff.mpr ⟨aT (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩,
        fun j js pj => av j (mem_insert_of_mem js) (pj.trans sdiff_subset)⟩
  have accepts (A B : Finset X) (a : A∈L) (b : B∈R) :
      A∪B∈booleanAvoid T (insert i s) P := by
    have za := Lsub A a
    have zb := Rsub B b
    have za' := (mem_erase.mp a).1
    have remove (x : X) (xQ : x∈Q) (xh : x∈A∪B) : x∈A := by
      rcases mem_union.mp xh with aa|bb
      · exact aa
      · exact False.elim ((mem_sdiff.mp (zb bb)).2 xQ)
    refine (mem_boolean_avoid _ _ _ _).mpr
      ⟨union_subset (za.trans pT) (zb.trans sdiff_subset),?_⟩
    intro j jJ e
    rcases mem_insert.mp jJ with rfl|jS
    · exact za' (Subset.antisymm za (fun x xQ => remove x xQ (e xQ)))
    · have e' : P j⊆B := by
        intro x xj
        rcases mem_union.mp (e xj) with xa|xb
        · exact False.elim (disjoint_left.mp (dis j jS) (za xa) xj)
        · exact xb
      exact (mem_boolean_avoid _ _ _ _).mp b |>.2 j jS e'
  have img : (L ×ˢ R).image fn=booleanAvoid T (insert i s) P := by
    ext A
    constructor
    · intro h
      obtain ⟨⟨B,C⟩,bc,rfl⟩ := mem_image.mp h
      obtain ⟨a,b⟩ := mem_product.mp bc
      exact accepts B C a b
    · intro h
      refine mem_image.mpr ⟨(A∩Q,A\Q),mem_product.mpr (candidate A h),?_⟩
      change A∩Q∪(A\Q)=A
      ext x
      simp only [mem_union,mem_inter,mem_sdiff]
      tauto
  have inj : Set.InjOn fn (↑(L ×ˢ R) : Set (Finset X × Finset X)) := by
    intro a ha b hb same
    have split (q : Finset X × Finset X) (hq : q∈L ×ˢ R) :
        (fn q∩Q)=q.1 ∧ (fn q\Q)=q.2 := by
      obtain ⟨h₁,h₂⟩ := mem_product.mp hq
      have l := Lsub _ h₁
      have r := Rsub _ h₂
      have avoid (x : X) (hx : x∈q.2) : x∉Q := (mem_sdiff.mp (r hx)).2
      constructor
      · ext x
        simp only [fn,mem_inter,mem_union]
        exact ⟨fun ⟨h,c⟩ => h.elim id (fun h => False.elim (avoid x h c)),
          fun h => ⟨Or.inl h,l h⟩⟩
      · ext x
        simp only [fn,mem_sdiff,mem_union]
        exact ⟨fun ⟨h,c⟩ => h.elim (fun h => False.elim (c (l h))) id,
          fun h => ⟨Or.inr h,avoid x h⟩⟩
    exact Prod.ext ((split a ha).1.symm.trans (same ▸ (split b hb).1))
      ((split a ha).2.symm.trans (same ▸ (split b hb).2))
  rw [←img,card_image_of_injOn inj,card_product]
  simp [L,R,Q,card_erase_of_mem (mem_powerset_self Q),card_powerset]

/-- Exact count of Boolean subsets missing one or more points in every
petal of a pairwise disjoint collection. -/
theorem card_boolean_avoid_disjoint (T : Finset X) (s : Finset I) (P : I→Finset X)
    (inside : ∀ i∈s,P i⊆T) (disjoint : ∀ i∈s,∀ j∈s,i≠j→Disjoint (P i) (P j)) :
    (booleanAvoid T s P).card=2^(T.card-∑ i∈s,(P i).card)*∏ i∈s,(2^(P i).card-1) := by
  classical
  induction s using Finset.induction_on generalizing T with
  | empty =>
    simp [booleanAvoid,card_powerset]
  | insert i s ni ih =>
    have incl : P i⊆T := inside i (mem_insert_self _ _)
    have e (j : I) (js : j∈s) : Disjoint (P i) (P j) :=
      disjoint i (mem_insert_self _ _) j (mem_insert_of_mem js) (fun h => ni (h ▸ js))
    have p (j : I) (js : j∈s) : P j⊆T\P i := by
      intro x hx
      exact mem_sdiff.mpr ⟨inside j (mem_insert_of_mem js) hx,
        fun xi => disjoint_left.mp (e j js) xi hx⟩
    have dd (j : I) (js : j∈s) (k : I) (ks : k∈s) (ne : j≠k) : Disjoint (P j) (P k) :=
      disjoint j (mem_insert_of_mem js) k (mem_insert_of_mem ks) ne
    rw [avoid_one_factor T s P i ni incl e,ih (T\P i) p dd,card_sdiff_of_subset incl,
      sum_insert ni,prod_insert ni,Nat.sub_sub]
    ac_rfl

#print axioms card_boolean_avoid_disjoint
end UnionClosedBoundary
