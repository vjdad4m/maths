import CardinalityElevenQuarticPacking
import Mathlib.Data.Finset.Prod

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]
set_option maxRecDepth 16000

/-- Count all ordered pairs of distinct four-sets of a packing.
A union of size six has at most six preimages, of size seven at most eight,
and of size eight at most fourteen. -/
theorem quartic_sharp_all_unions_credit
    (F Q : Finset (Finset V)) (qF : Q⊆F)
    (size : ∀ A∈Q, A.card=4)
    (sep : ∀ A∈Q, ∀ B∈Q, A≠B → (A∩B).card≤2)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F) :
    Q.card*(Q.card-1) ≤ 6*(F.filter (fun R => R.card=6)).card +
      8*(F.filter (fun R => R.card=7)).card + 14*(F.filter (fun R => R.card=8)).card := by
  classical
  let rows (A : Finset V) := (Q.erase A).image (fun B => (A,B))
  let H := Q.biUnion rows
  let upper := F.filter (fun R => R.card=6 ∨ R.card=7 ∨ R.card=8)
  have dis : (↑Q : Set (Finset V)).PairwiseDisjoint rows := by
    intro A _ B _ ne
    apply disjoint_left.mpr
    intro p hA hB
    obtain ⟨C,_,eq⟩ := mem_image.mp hA
    obtain ⟨D,_,eq'⟩ := mem_image.mp hB
    exact ne (congrArg Prod.fst (eq.trans eq'.symm))
  have lowH : Q.card*(Q.card-1) ≤ H.card := by
    change Q.card*(Q.card-1) ≤ (Q.biUnion rows).card
    rw [card_biUnion dis]
    have b : (∑ _∈Q, (Q.card-1)) ≤ ∑ A∈Q, (rows A).card := by
      apply sum_le_sum
      intro A aQ
      unfold rows
      rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e),card_erase_of_mem aQ]
    simpa using b
  have hPair (p : Finset V × Finset V) (hp : p∈H) :
      p.1∈Q ∧ p.2∈Q ∧ p.1≠p.2 := by
    obtain ⟨A,aQ,ar⟩ := mem_biUnion.mp hp
    obtain ⟨B,bQ,e⟩ := mem_image.mp ar
    subst p
    exact ⟨aQ,(mem_erase.mp bQ).2,(mem_erase.mp bQ).1.symm⟩
  have maps : (↑H : Set (Finset V × Finset V)).MapsTo (fun p => p.1∪p.2) upper := by
    intro p hp
    obtain ⟨aQ,bQ,ne⟩ := hPair _ hp
    have a4 := size _ aQ
    have b4 := size _ bQ
    have c := card_union_add_card_inter p.1 p.2
    have d := sep _ aQ _ bQ ne
    change p.1∪p.2 ∈ upper
    exact mem_filter.mpr ⟨hu _ (qF aQ) _ (qF bQ),by omega⟩
  let cap (R : Finset V) := if R.card=6 then 6 else if R.card=7 then 8 else 14
  have fiber (R : Finset V) (r : R∈upper) :
      (H.filter (fun p => p.1∪p.2=R)).card ≤ cap R := by
    let A := H.filter (fun p => p.1∪p.2=R)
    let J := Q.filter (fun S => S⊆R)
    have jbound := quartic_packing_credit J R
      (fun S hS => (mem_filter.mp hS).2)
      (fun S hS => size _ (mem_filter.mp hS).1)
      (fun S hS T hT ne => sep _ (mem_filter.mp hS).1 _ (mem_filter.mp hT).1 ne)
    have hP (p : Finset V × Finset V) (hp : p∈A) : p.1∈J ∧ p.2∈J := by
      obtain ⟨h,eq⟩ := mem_filter.mp hp
      obtain ⟨a,b,_⟩ := hPair p h
      have s : p.1⊆p.1∪p.2 := subset_union_left
      have t : p.2⊆p.1∪p.2 := subset_union_right
      exact ⟨mem_filter.mpr ⟨a,eq ▸ s⟩,mem_filter.mpr ⟨b,eq ▸ t⟩⟩
    rcases (mem_filter.mp r).2 with r6|r7|r8
    · change A.card ≤ cap R
      rw [show cap R = 6 by simp [cap,r6]]
      let D (S : Finset V) := R \ S
      have dj : (↑J : Set (Finset V)).PairwiseDisjoint D := by
        intro S sJ T tJ ne
        apply disjoint_left.mpr
        intro x sx tx
        have ss := (mem_filter.mp (show S∈J from sJ)).2
        have ts := (mem_filter.mp (show T∈J from tJ)).2
        have sb := size _ (mem_filter.mp (show S∈J from sJ)).1
        have tb := size _ (mem_filter.mp (show T∈J from tJ)).1
        have sx' := mem_sdiff.mp sx
        have tx' := mem_sdiff.mp tx
        have proper : S∪T ⊂ R := ssubset_of_subset_of_ne (union_subset ss ts) (by
          intro h
          exact (mem_union.mp (h.symm ▸ sx'.1 : x∈S∪T)).elim sx'.2 tx'.2)
        have w := card_lt_card proper
        have cc := card_union_add_card_inter S T
        have k := sep _ (mem_filter.mp (show S∈J from sJ)).1 _
          (mem_filter.mp (show T∈J from tJ)).1 ne
        omega
      have c : (J.biUnion D).card ≤ R.card := by
        apply card_le_card
        intro x hx
        obtain ⟨S,_,sx⟩ := mem_biUnion.mp hx
        exact (mem_sdiff.mp sx).1
      rw [card_biUnion dj] at c
      have s : (∑ S∈J, (D S).card) = 2*J.card := by
        calc
          _ = ∑ _∈J, (2:ℕ) := by
            apply sum_congr rfl
            intro S sJ
            dsimp [D]
            rw [card_sdiff_of_subset (mem_filter.mp sJ).2,r6,size _ (mem_filter.mp sJ).1]
          _ = _ := by simp only [sum_const,nsmul_eq_mul,Nat.mul_comm]; rfl
      rw [s,r6] at c
      have j3 : J.card≤3 := by omega
      let jRows (S : Finset V) := (J.erase S).image (fun T => (S,T))
      have jd : (↑J : Set (Finset V)).PairwiseDisjoint jRows := by
        intro S _ T _ ne
        apply disjoint_left.mpr
        intro p hp hq
        obtain ⟨X,_,a⟩ := mem_image.mp hp
        obtain ⟨Y,_,b⟩ := mem_image.mp hq
        exact ne (congrArg Prod.fst (a.trans b.symm))
      have inc : A⊆J.biUnion jRows := by
        intro p hp
        obtain ⟨pJ,qJ⟩ := hP p hp
        have ne := (hPair _ (mem_filter.mp hp).1).2.2
        exact mem_biUnion.mpr ⟨p.1,pJ,mem_image.mpr ⟨p.2,mem_erase.mpr ⟨ne.symm,qJ⟩,by cases p; rfl⟩⟩
      have z := card_le_card inc
      rw [card_biUnion jd] at z
      have w : (∑ S∈J, (jRows S).card) ≤ ∑ _∈J, (2:ℕ) := by
        apply sum_le_sum
        intro S sJ
        dsimp [jRows]
        rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e),card_erase_of_mem sJ]
        omega
      have ww := z.trans w
      rw [sum_const,nsmul_eq_mul] at ww
      change A.card ≤ J.card * 2 at ww
      omega
    · simp only [cap,r7,if_neg (by decide : (7:ℕ)≠6),if_true]
      rw [r7,show Nat.choose 7 3=35 by decide] at jbound
      have d := show J.card≤8 by omega
      have inc : A.image Prod.fst⊆J := by
        intro S h
        obtain ⟨p,pA,rfl⟩ := mem_image.mp h
        exact (hP p pA).1
      have inj : Set.InjOn Prod.fst (↑A : Set (Finset V×Finset V)) := by
        intro p hp q hq e
        apply Prod.ext e
        have pp := (mem_filter.mp (show p∈A from hp)).2
        have qq := (mem_filter.mp (show q∈A from hq)).2
        have left := (hP p hp).1
        have pJ := (hP p hp).2
        have qJ := (hP q hq).2
        have low3 : (R \ p.1).card=3 := by
          rw [card_sdiff_of_subset (mem_filter.mp left).2,r7,size _ (mem_filter.mp left).1]
        have sub : R \ p.1⊆p.2∩q.2 := by
          intro x hx
          obtain ⟨rr,np⟩ := mem_sdiff.mp hx
          have pU : x∈p.1∪p.2 := pp.symm ▸ rr
          have qU : x∈q.1∪q.2 := qq.symm ▸ rr
          exact mem_inter.mpr ⟨(mem_union.mp pU).resolve_left np,
            (mem_union.mp qU).resolve_left (fun v => np (e.symm ▸ v))⟩
        by_contra! ne
        have clash := sep _ (mem_filter.mp pJ).1 _ (mem_filter.mp qJ).1 ne
        have co := card_le_card sub
        omega
      have b := card_le_card inc
      rw [card_image_of_injOn inj] at b
      exact b.trans d
    · simp only [cap,r8,if_neg (by decide : (8:ℕ)≠6),if_neg (by decide : (8:ℕ)≠7)]
      rw [r8,show Nat.choose 8 3=56 by decide] at jbound
      have recover (p : Finset V × Finset V) (hp : p∈A) : p.2=R\p.1 := by
        obtain ⟨pH,eq⟩ := mem_filter.mp hp
        obtain ⟨a,b,_⟩ := hPair p pH
        have a4 := size _ a
        have b4 := size _ b
        have dd := card_union_add_card_inter p.1 p.2
        rw [eq,r8,a4,b4] at dd
        have emp : p.1∩p.2=∅ := card_eq_zero.mp (by omega)
        ext x
        rw [mem_sdiff]
        constructor
        · intro h
          refine ⟨eq ▸ mem_union_right _ h,?_⟩
          intro w
          exact notMem_empty _ (emp ▸ mem_inter.mpr ⟨w,h⟩)
        · rintro ⟨h,z⟩
          have v : x∈p.1∪p.2 := eq.symm ▸ h
          exact (mem_union.mp v).resolve_left z
      have inj : Set.InjOn Prod.fst (↑A : Set (Finset V×Finset V)) := by
        intro p hp q hq e
        exact Prod.ext e ((recover p hp).trans ((congrArg (fun S : Finset V => R\S) e).trans (recover q hq).symm))
      have inc : A.image Prod.fst⊆J := by
        intro S h
        obtain ⟨p,pA,rfl⟩ := mem_image.mp h
        exact (hP p pA).1
      have g := card_le_card inc
      rw [card_image_of_injOn inj] at g
      change A.card ≤ 14
      omega
  let L := F.filter (fun R => R.card=6)
  let S := F.filter (fun R => R.card=7)
  let T := F.filter (fun R => R.card=8)
  have eq : upper = L∪(S∪T) := by
    ext R
    simp [upper,L,S,T,and_or_left]
  have dl : Disjoint L (S∪T) := by
    apply disjoint_left.mpr
    intro R rL rST
    have j := (mem_filter.mp rL).2
    rcases mem_union.mp rST with a|b
    · have w := (mem_filter.mp a).2; omega
    · have w := (mem_filter.mp b).2; omega
  have dj : Disjoint S T := by
    apply disjoint_left.mpr
    intro R rS rT
    have j := (mem_filter.mp rS).2
    have k := (mem_filter.mp rT).2
    omega
  have sumCap (r v : ℕ) (h : (if r=6 then 6 else if r=7 then 8 else 14)=v) :
      (∑ R∈F.filter (fun R => R.card=r), cap R) = v*(F.filter (fun R => R.card=r)).card := by
    calc
      _ = ∑ _∈F.filter (fun R => R.card=r), v := by
        apply sum_congr rfl
        intro R rR
        simpa only [cap,(mem_filter.mp rR).2] using h
      _ = _ := by simp only [sum_const,nsmul_eq_mul,Nat.mul_comm]; rfl
  have hiH : H.card ≤ 6*L.card+8*S.card+14*T.card := by
    rw [card_eq_sum_card_fiberwise maps]
    have eL : (∑ R∈L, cap R)=6*L.card := sumCap 6 6 (by decide)
    have eS : (∑ R∈S, cap R)=8*S.card := sumCap 7 8 (by decide)
    have eT : (∑ R∈T, cap R)=14*T.card := sumCap 8 14 (by decide)
    calc
      _ ≤ ∑ R∈upper, cap R := sum_le_sum fiber
      _ = _ := by rw [eq,sum_union dl,sum_union dj,eL,eS,eT,Nat.add_assoc]
  exact lowH.trans hiH

#print axioms quartic_sharp_all_unions_credit
end UnionClosedBoundary
