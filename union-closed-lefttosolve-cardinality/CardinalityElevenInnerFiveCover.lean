import CardinalityFiniteInterval

namespace UnionClosedBoundary
open Finset FiniteMask
variable {V : Type*} [DecidableEq V]

def pairFiveMask (k : ℕ) : ℕ :=
  if k=2 then 227 else if k=3 then 103 else 47

def pairFiveParts (k : ℕ) : Finset (Finset ℕ) :=
  if k=2 then
    {{7,99},{11,163},{13,161},{14,98},{15,35},{19,195},{21,193},{22,194},{23,67},{25,97},{26,162},{27,131},
      {28},{29},{30},{224},{225},{226}}
  else if k=3 then
    {{11,98},{13,100},{14,102},{15,38},{19,99},{21,101},{22,39},{23,71},{25,97},{26,67},
      {27,35},{28,37},{29,69},{30,70},{7}}
  else
    {{19,38},{21,45},{22,35},{23,39},{25,42},{26,46},{27,43},{28,41},{29,37},{30,44},
      {7},{11},{13},{14},{15}}

private theorem pairFiveCoverChecked (k : ℕ) (hk : k=2∨k=3∨k=4) :
    (pairFiveParts k).card≤(if k=2 then 18 else 15) ∧
    (∀ u ∈ List.range 2048,
      ((decode 11 u).card=3∨(decode 11 u).card=4) →
      (u&&&31=u ∨ u&&&pairFiveMask k=u) → u∈(pairFiveParts k).biUnion id) ∧
    (∀ P∈pairFiveParts k, ∀ x∈P, ∀ y∈P, x≠y →
      (decode 11 (x|||y)).card=5 ∧ x|||y≠31 ∧ x|||y≠pairFiveMask k) := by
  rcases hk with rfl|rfl|rfl <;> decide +kernel

private theorem pairFiveEncode (U B C : Finset V) (hU : U.card=11) (bU : B⊆U) (cU : C⊆U)
    (b5 : B.card=5) (c5 : C.card=5) (k : ℕ) (kc : (B∩C).card=k) (hk : k=2∨k=3∨k=4) :
    ∃ f : Finset V → ℕ,
      (∀ P, f P < 2048) ∧ (∀ P ⊆ U, (decode 11 (f P)).card = P.card) ∧
      (∀ P Q, f (P ∪ Q) = f P ||| f Q) ∧
      (∀ P ⊆ U, ∀ Q ⊆ U, f P = f Q → P = Q) ∧
      (∀ P Q, f (P ∩ Q) = f P &&& f Q) ∧ f B = 31 ∧ f C = pairFiveMask k := by
  classical
  let A (i : Fin 3) := if i=0 then B∩C else if i=1 then B\C else C\B
  let d (i : ℕ) := if i=0 then k else 5-k
  have index (i : Fin 3) : i=0∨i=1∨i=2 := by
    have a := i.isLt
    rcases (show i.val=0∨i.val=1∨i.val=2 by omega) with h|h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  have bs : B\C⊆B := sdiff_subset
  have cs : C\B⊆C := sdiff_subset
  have asub (i : Fin 3) : A i⊆U := by
    rcases index i with rfl|rfl|rfl
    · exact inter_subset_left.trans bU
    · exact bs.trans bU
    · exact cs.trans cU
  have bsplit : (B∩C)∪(B\C)=B := by
    ext x
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  have csplit : (B∩C)∪(C\B)=C := by
    ext x
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  have bdis : Disjoint (B∩C) (B\C) := by
    apply disjoint_left.mpr
    intro x a b
    exact (mem_sdiff.mp b).2 (mem_inter.mp a).2
  have cdis : Disjoint (B∩C) (C\B) := by
    apply disjoint_left.mpr
    intro x a c
    exact (mem_sdiff.mp c).2 (mem_inter.mp a).1
  have dis2 : Disjoint (B\C) (C\B) := by
    apply disjoint_left.mpr
    intro x b c
    exact (mem_sdiff.mp b).2 (mem_sdiff.mp c).1
  have dis (i j : Fin 3) (ne : i≠j) : Disjoint (A i) (A j) := by
    rcases index i with rfl|rfl|rfl <;> rcases index j with rfl|rfl|rfl
    all_goals first | exact (ne rfl).elim | exact bdis | exact cdis | exact dis2 |
      exact bdis.symm | exact cdis.symm | exact dis2.symm
  have bb := card_union_of_disjoint bdis
  have cc := card_union_of_disjoint cdis
  rw [bsplit,b5,kc] at bb
  rw [csplit,c5,kc] at cc
  have dsize (i : Fin 3) : d i.val=(A i).card := by
    rcases index i with rfl|rfl|rfl
    · exact kc.symm
    · change 5-k=(B\C).card
      omega
    · change 5-k=(C\B).card
      omega
  obtain ⟨_,f,lim,rank,_,join,inj,meet,packed⟩ :=
    encode_finite_interval_blocks U hU A d asub dis dsize
  refine ⟨f,lim,rank,join,inj,meet,?_,?_⟩
  · rw [←bsplit,join]
    change f (A 0) ||| f (A 1) = _
    rw [packed,packed]
    rcases hk with rfl|rfl|rfl
    all_goals
      rw [finiteInterval_code _ _ _ (by decide),finiteInterval_code _ _ _ (by decide)]
      decide
  · rw [←csplit,join]
    change f (A 0) ||| f (A 2) = _
    rw [packed,packed]
    rcases hk with rfl|rfl|rfl
    all_goals
      rw [finiteInterval_code _ _ _ (by decide),finiteInterval_code _ _ _ (by decide)]
      decide

/-- With precisely two quintic members overlapping in at least two points,
at most eighteen (and at most fifteen if they overlap in three or more points) triples and quartics can lie inside either member. The
finite cover pairs sets whose union would be a forbidden third quintic. -/
theorem pair_five_inside_le_eighteen
    (F : Finset (Finset V)) (U B C : Finset V) (hU : U.card=11)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ D∈F, A∪D∈F)
    (bF : B∈F) (cF : C∈F) (b5 : B.card=5) (c5 : C.card=5)
    (overlap : (B∩C).card=2∨(B∩C).card=3∨(B∩C).card=4)
    (cls : ∀ A∈F, A.card=5 → A=B∨A=C) :
    (F.filter (fun A => (A.card=3∨A.card=4) ∧ (A⊆B∨A⊆C))).card≤
      (if (B∩C).card=2 then 18 else 15) := by
  classical
  let k := (B∩C).card
  obtain ⟨f,lim,rank,join,inj,meet,fb,fc⟩ :=
    pairFiveEncode U B C hU (hsub _ bF) (hsub _ cF) b5 c5 k rfl overlap
  let I := F.filter (fun A => (A.card=3∨A.card=4) ∧ (A⊆B∨A⊆C))
  let J := I.image f
  let Z := pairFiveParts k
  obtain ⟨budget,cover,excluded⟩ := pairFiveCoverChecked k overlap
  have enc (u : ℕ) (uJ : u∈J) : ∃ A∈F, (A.card=3∨A.card=4) ∧ (A⊆B∨A⊆C) ∧ f A=u := by
    obtain ⟨A,aI,e⟩ := mem_image.mp uJ
    obtain ⟨aF,r,s⟩ := mem_filter.mp aI
    exact ⟨A,aF,r,s,e⟩
  have inc : J⊆Z.biUnion (fun P => P.filter (·∈J)) := by
    intro u uJ
    obtain ⟨A,aF,rs,side,eq⟩ := enc u uJ
    have r := rank _ (hsub _ aF)
    have sub : u&&&31=u ∨ u&&&pairFiveMask k=u := by
      rcases side with h|h
      · left
        rw [←eq,←fb,←meet,inter_eq_left.mpr h]
      · right
        rw [←eq,←fc,←meet,inter_eq_left.mpr h]
    have v := cover _ (List.mem_range.mpr (eq ▸ lim A)) (by rwa [←eq,r]) sub
    obtain ⟨P,pP,pu⟩ := mem_biUnion.mp v
    exact mem_biUnion.mpr ⟨P,pP,mem_filter.mpr ⟨pu,uJ⟩⟩
  have small (P : Finset ℕ) (pZ : P∈Z) : (P.filter (·∈J)).card≤1 := by
    apply card_le_one.mpr
    intro x xm y ym
    by_contra! ne
    obtain ⟨xp,xj⟩ := mem_filter.mp xm
    obtain ⟨yp,yj⟩ := mem_filter.mp ym
    obtain ⟨five,noB,noC⟩ := excluded P pZ x xp y yp ne
    obtain ⟨A,aF,_,_,ax⟩ := enc x xj
    obtain ⟨D,dF,_,_,dy⟩ := enc y yj
    have u := hu _ aF _ dF
    have ud := join A D
    rw [ax,dy] at ud
    have r := rank _ (hsub _ u)
    rw [ud,five] at r
    rcases cls _ u r.symm with h|h
    · rw [h,fb] at ud
      exact noB ud.symm
    · rw [h,fc] at ud
      exact noC ud.symm
  have nt : Set.InjOn f (↑I : Set (Finset V)) := by
    intro A aI D dI h
    exact inj _ (hsub _ (mem_filter.mp (show A∈I from aI)).1)
      _ (hsub _ (mem_filter.mp (show D∈I from dI)).1) h
  have e : J.card=I.card := card_image_of_injOn nt
  calc
    I.card = J.card := e.symm
    _ ≤ (Z.biUnion (fun P => P.filter (·∈J))).card := card_le_card inc
    _ ≤ ∑ P∈Z, (P.filter (·∈J)).card := card_biUnion_le
    _ ≤ ∑ _∈Z, (1:ℕ) := sum_le_sum small
    _ ≤ (if (B∩C).card=2 then 18 else 15) := by simpa [k,Z] using budget

#print axioms pair_five_inside_le_eighteen
end UnionClosedBoundary
