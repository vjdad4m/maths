import CardinalityElevenQuarticPacking
import Mathlib.Data.Finset.Prod

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]
set_option maxRecDepth 16000

/-- A large packing of four-sets forces seven- and eight-element unions.
The numerator counts ordered pairs, and a fixed union receives at
most eight ordered pairs at rank seven, and fourteen at rank eight. -/
theorem quartic_sharp_upper_unions_credit
    (F Q : Finset (Finset V)) (U : Finset V) (qF : Q⊆F) (u11 : U.card=11)
    (sup : ∀ A∈Q, A⊆U) (size : ∀ A∈Q, A.card=4)
    (sep : ∀ A∈Q, ∀ B∈Q, A≠B → (A∩B).card≤2)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F) :
    Q.card*(Q.card-19) ≤
      8*(F.filter (fun R => R.card=7)).card +
      14*(F.filter (fun R => R.card=8)).card := by
  classical
  let high (A : Finset V) := Q.filter (fun B => 7≤(A∪B).card)
  let low (A : Finset V) := (Q.erase A).filter (fun B => (A∩B).card=2)
  let rows (A : Finset V) := (high A).image (fun B => (A,B))
  let H := Q.biUnion rows
  let upper := F.filter (fun R => R.card=7 ∨ R.card=8)
  have many (A : Finset V) (aQ : A∈Q) : Q.card-19 ≤ (high A).card := by
    have covered : Q⊆insert A (low A∪high A) := by
      intro B bQ
      by_cases e : B=A
      · subst B
        exact mem_insert_self _ _
      apply mem_insert_of_mem
      by_cases h : 7≤(A∪B).card
      · exact mem_union_right _ (mem_filter.mpr ⟨bQ,h⟩)
      · apply mem_union_left
        have sep' := sep A aQ B bQ (Ne.symm e)
        have b := card_union_add_card_inter A B
        have a4 := size A aQ
        have b4 := size B bQ
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨e,bQ⟩,by omega⟩
    have c1 := card_le_card covered
    have c2 := card_insert_le A (low A∪high A)
    have c3 := card_union_le (low A) (high A)
    have c4 : (low A).card≤18 := quartic_two_intersection_degree_le_eighteen Q U A u11 aQ sup size sep
    omega
  have dis : (↑Q : Set (Finset V)).PairwiseDisjoint rows := by
    intro A _ B _ ne
    apply disjoint_left.mpr
    intro p hA hB
    obtain ⟨C,_,eq⟩ := mem_image.mp hA
    obtain ⟨D,_,eq'⟩ := mem_image.mp hB
    exact ne (congrArg Prod.fst (eq.trans eq'.symm))
  have lowH : Q.card*(Q.card-19) ≤ H.card := by
    change Q.card*(Q.card-19) ≤ (Q.biUnion rows).card
    rw [card_biUnion dis]
    have b : (∑ _∈Q, (Q.card-19)) ≤ ∑ A∈Q, (rows A).card := by
      apply sum_le_sum
      intro A aQ
      unfold rows
      rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e)]
      exact many A aQ
    simpa using b
  have hPair (p : Finset V × Finset V) (hp : p∈H) :
      p.1∈Q ∧ p.2∈Q ∧ 7≤(p.1∪p.2).card := by
    obtain ⟨A,aQ,ar⟩ := mem_biUnion.mp hp
    obtain ⟨B,bQ,e⟩ := mem_image.mp ar
    subst p
    exact ⟨aQ,(mem_filter.mp bQ).1,(mem_filter.mp bQ).2⟩
  have maps : (↑H : Set (Finset V × Finset V)).MapsTo (fun p => p.1∪p.2) upper := by
    intro p hp
    obtain ⟨aQ,bQ,large⟩ := hPair _ hp
    have a4 := size _ aQ
    have b4 := size _ bQ
    have c := card_union_le p.1 p.2
    change p.1∪p.2 ∈ upper
    exact mem_filter.mpr ⟨hu _ (qF aQ) _ (qF bQ),by omega⟩
  have fiber (R : Finset V) (r : R∈upper) :
      (H.filter (fun p => p.1∪p.2=R)).card ≤ (if R.card=7 then 8 else 14) := by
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
    rcases (mem_filter.mp r).2 with r7|r8
    · rw [r7,if_pos rfl]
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
    · rw [r8,if_neg (by decide : (8:ℕ)≠7)]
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
  let S := F.filter (fun R => R.card=7)
  let T := F.filter (fun R => R.card=8)
  have eq : upper = S∪T := by
    ext R
    simp [upper,S,T,and_or_left]
  have dj : Disjoint S T := by
    apply disjoint_left.mpr
    intro R rS rT
    have j := (mem_filter.mp rS).2
    have k := (mem_filter.mp rT).2
    omega
  have hiH : H.card ≤ 8*S.card+14*T.card := by
    rw [card_eq_sum_card_fiberwise maps]
    have a : (∑ R∈S, (if R.card=7 then 8 else 14)) = 8*S.card := by
      calc
        _ = ∑ _∈S, (8:ℕ) := sum_congr rfl (fun R r => if_pos (mem_filter.mp r).2)
        _ = _ := by simp only [sum_const,nsmul_eq_mul,Nat.mul_comm]; rfl
    have b : (∑ R∈T, (if R.card=7 then 8 else 14)) = 14*T.card := by
      calc
        _ = ∑ _∈T, (14:ℕ) := sum_congr rfl (fun R r => if_neg (by rw [(mem_filter.mp r).2]; decide))
        _ = _ := by simp only [sum_const,nsmul_eq_mul,Nat.mul_comm]; rfl
    calc
      _ ≤ ∑ R∈upper, (if R.card=7 then 8 else 14) := sum_le_sum fiber
      _ = _ := by rw [eq,sum_union dj,a,b]
  exact lowH.trans hiH

#print axioms quartic_sharp_upper_unions_credit
end UnionClosedBoundary
