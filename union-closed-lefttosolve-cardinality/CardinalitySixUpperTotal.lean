import CardinalitySixUpperLP
import Mathlib.Data.Finset.Powerset

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

private def allUpperRank (r : ℕ) : Finset ℕ := (range 32).filter (fun a => rank10Quick a=r)
private def upperInside (r t : ℕ) : Finset ℕ := (allUpperRank r).filter (fun a => a|||t=t)
private def upperTriplesFrom (Q : Finset ℕ) : Finset ℕ :=
  (allUpperRank 3).filter (fun t => upperInside 1 t⊆Q)

private theorem upper_0 : (allUpperRank 0).card=1 := by decide +kernel
private theorem upper_1 : (allUpperRank 1).card=5 := by decide +kernel
private theorem upper_2 : (allUpperRank 2).card=10 := by decide +kernel
private theorem upper_3 : (allUpperRank 3).card=10 := by decide +kernel
private theorem upper_4 : (allUpperRank 4).card=5 := by decide +kernel
private theorem upper_5 : (allUpperRank 5).card=1 := by decide +kernel
private theorem upper_high (k : Fin 6) :
    (4≤k.val) → ∀ a∈allUpperRank k.val, a∈sixUpperKnown := by
  revert k
  decide +kernel
private theorem upper_inside_two : ∀ t∈allUpperRank 3, (upperInside 2 t).card=3 :=
  by decide +kernel
private theorem upper_union_two :
    ∀ t∈allUpperRank 3, ∀ a∈upperInside 2 t, ∀ b∈upperInside 2 t, a≠b → a|||b=t :=
  by decide +kernel
private theorem upper_union_atoms : ∀ t∈allUpperRank 3,
    ∃ a∈upperInside 1 t, ∃ b∈upperInside 1 t, ∃ c∈upperInside 1 t, (a|||b)|||c=t :=
  by decide +kernel
private theorem upper_four_atoms : ∀ Q∈(allUpperRank 1).powerset,
    4≤Q.card → 4≤(upperTriplesFrom Q).card := by decide +kernel
private theorem upper_five_atoms : ∀ Q∈(allUpperRank 1).powerset,
    Q.card=5 → (upperTriplesFrom Q).card=10 := by decide +kernel

private theorem sixUpper_total_value : ∀ a : Fin 32,
    (∑ i∈range 5, sixUpperScore i a.val) =
      (if rank10Quick a.val=0 then (-35:ℤ) else 0) +
      (if rank10Quick a.val=1 then (-25:ℤ) else 0) +
      (if rank10Quick a.val=2 then (-11:ℤ) else 0) +
      (if rank10Quick a.val=3 then (7:ℤ) else 0) +
      (if rank10Quick a.val=4 then (29:ℤ) else 0) +
      (if rank10Quick a.val=5 then (55:ℤ) else 0) := by decide +kernel

/-- The total upper-slice score of the five optional points is always
nonnegative. Only two local counting facts are needed: nine pairs force
all triples, and four singleton points force four triples. -/
theorem sixUpper_total_nonnegative (S : Finset ℕ)
    (lim : ∀ a∈S, a<32)
    (closure : ∀ a∈S, ∀ b∈S, a|||b∈S)
    (known : ∀ a∈sixUpperKnown, a∈S) :
    0≤∑ i∈range 5, ∑ a∈S, sixUpperScore i a := by
  classical
  let L (k : ℕ) := S.filter (fun a => rank10Quick a=k)
  have sub (k : ℕ) : L k⊆allUpperRank k := by
    intro a ha
    obtain ⟨as,ar⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_range.mpr (lim _ as),ar⟩
  have m0 : (L 0).card≤1 := (card_le_card (sub 0)).trans_eq upper_0
  have m1 : (L 1).card≤5 := (card_le_card (sub 1)).trans_eq upper_1
  have m2 : (L 2).card≤10 := (card_le_card (sub 2)).trans_eq upper_2
  have full (k : Fin 6) (hk : 4≤k.val) : L k.val=allUpperRank k.val := by
    apply Subset.antisymm (sub _)
    intro a ha
    exact mem_filter.mpr ⟨known _ (upper_high k hk _ ha),(mem_filter.mp ha).2⟩
  have e4 : L 4=allUpperRank 4 := full ⟨4,by decide⟩ (by decide)
  have e5 : L 5=allUpperRank 5 := full ⟨5,by decide⟩ (by decide)
  have l4 : (L 4).card=5 := e4.symm ▸ upper_4
  have l5 : (L 5).card=1 := e5.symm ▸ upper_5

  have fromAtoms : upperTriplesFrom (L 1)⊆L 3 := by
    intro t ht
    obtain ⟨r,dep⟩ := mem_filter.mp ht
    obtain ⟨a,ha,b,hb,c,hc,e⟩ := upper_union_atoms t r
    have hA := (mem_filter.mp (dep ha)).1
    have hB := (mem_filter.mp (dep hb)).1
    have hC := (mem_filter.mp (dep hc)).1
    exact mem_filter.mpr ⟨e ▸ closure _ (closure _ hA _ hB) _ hC, (mem_filter.mp r).2⟩
  have f4 (h : 4≤(L 1).card) : 4≤(L 3).card :=
    (upper_four_atoms _ (mem_powerset.mpr (sub _)) h).trans (card_le_card fromAtoms)
  have f5 (h : (L 1).card=5) : 10≤(L 3).card :=
    (upper_five_atoms _ (mem_powerset.mpr (sub _)) h) ▸ card_le_card fromAtoms
  have fromPairs (h : 9≤(L 2).card) : 10≤(L 3).card := by
    have eq : allUpperRank 2∩S=L 2 := by
      ext a
      simp only [L,mem_inter,allUpperRank,mem_filter,mem_range]
      exact ⟨fun z => ⟨z.2,z.1.2⟩,fun z => ⟨⟨lim _ z.1,z.2⟩,z.1⟩⟩
    have hmiss : (allUpperRank 2 \ S).card≤1 := by
      have e := card_sdiff_add_card_inter (allUpperRank 2) S
      rw [eq,upper_2] at e
      omega
    have enough : allUpperRank 3⊆L 3 := by
      intro t ht
      let P := upperInside 2 t
      have p3 : P.card=3 := upper_inside_two t ht
      have sb : P \ S ⊆ allUpperRank 2 \ S := by
        intro a z
        have q := mem_sdiff.mp z
        exact mem_sdiff.mpr ⟨(mem_filter.mp q.1).1,q.2⟩
      have lv := (card_le_card sb).trans hmiss
      have add := card_sdiff_add_card_inter P S
      have two : 1<(P∩S).card := by omega
      obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp two
      obtain ⟨aP,aS⟩ := mem_inter.mp ha
      obtain ⟨bP,bS⟩ := mem_inter.mp hb
      have e := upper_union_two t ht a aP b bP ne
      exact mem_filter.mpr ⟨e ▸ closure _ aS _ bS,(mem_filter.mp ht).2⟩
    exact upper_3 ▸ card_le_card enough

  have budget : 0≤200-35*((L 0).card:ℤ)-25*(L 1).card-11*(L 2).card+7*(L 3).card := by
    by_cases a5 : (L 1).card=5
    · have p := f5 a5
      omega
    by_cases pairs : 9≤(L 2).card
    · have p := fromPairs pairs
      omega
    by_cases a4 : 4≤(L 1).card
    · have p := f4 a4
      omega
    · omega

  rw [sum_comm]
  have each (a : ℕ) (ha : a∈S) :
      (∑ i∈range 5, sixUpperScore i a) =
        (if rank10Quick a=0 then (-35:ℤ) else 0) +
        (if rank10Quick a=1 then (-25:ℤ) else 0) +
        (if rank10Quick a=2 then (-11:ℤ) else 0) +
        (if rank10Quick a=3 then (7:ℤ) else 0) +
        (if rank10Quick a=4 then (29:ℤ) else 0) +
        (if rank10Quick a=5 then (55:ℤ) else 0) :=
    sixUpper_total_value ⟨a,lim _ ha⟩
  rw [sum_congr rfl each]
  simp only [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul]
  change 0≤((L 0).card:ℤ)*(-35)+(L 1).card*(-25)+(L 2).card*(-11)+(L 3).card*7+
    (L 4).card*29+(L 5).card*55
  omega

#print axioms sixUpper_total_nonnegative
end UnionClosedBoundary.FiniteMask
