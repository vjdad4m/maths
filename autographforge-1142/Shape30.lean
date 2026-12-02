import ExtremalCut
import CutTriples

/-! One order above the first extremal size, exactly two separator profiles remain. -/
namespace CubicExtremalCut
open Finset SimpleGraph MatchingTotal SharpCoverTranslation TuttePadding
open CubicOddDeficiency CubicLocalCut CubicCutQuotient
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

structure Shape30 (m : ℕ) (S : Set V) : Prop where
  cutSize : S.ncard=2*m-1 ∨ S.ncard=2*m
  independent : ∀ x∈S,∀ y∈S,¬G.Adj x y
  oneCount : {c : CC G S | (region G S c).card=1}.ncard =
    if S.ncard=2*m-1 then m-1 else m
  nineCount : {c : CC G S | (region G S c).card=9}.ncard =
    if S.ncard=2*m-1 then 3*m-1 else 3*m
  elevenCount : {c : CC G S | (region G S c).card=11}.ncard =
    if S.ncard=2*m-1 then 1 else 0
  pieces : ∀ c : CC G S,
    ((region G S c).card=1 ∧ crossing G (region G S c)=3) ∨
    (((region G S c).card=9 ∨ (region G S c).card=11) ∧ crossing G (region G S c)=1)
  smallTree : S.ncard=2*m-1 → (Collapse G (cutMap G S)).IsTree

theorem shape_at_30_of_deficit (hG : ∀x,G.degree x=3) (conn : G.Connected)
    (tri : ∀ a b c,G.Adj a b → G.Adj a c → ¬G.Adj b c)
    (small : ∀ s : Finset V,s.Nonempty → s≠univ → Odd s.card → crossing G s=1 → 9≤s.card)
    {m : ℕ} (hm : 0<m) (ord : Fintype.card V=30*m)
    (S : Set V) (deficit : (D G S).coe.oddComponents.ncard=S.ncard+2*m) :
    Shape30 G m S := by
  classical
  let : Fintype (CC G S) := Fintype.ofFinite _
  let OddC := (Deleted G S).coe.oddComponents.toFinset
  let Light := OddC.filter (fun c=>crossing G (region G S c)=1)
  let Heavy := OddC\Light
  have odd_card : OddC.card=(Deleted G S).coe.oddComponents.ncard :=
    (Set.ncard_eq_toFinset_card' _).symm
  have split : Heavy.card + Light.card=OddC.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have upper : S.ncard + Nat.card (CC G S) ≤ 3*S.ncard+1 :=
    component_count conn S (fun x _=>(hG x).le)
  have odd_count : OddC.card ≤ Nat.card (CC G S) := by
    rw [Nat.card_eq_fintype_card]
    exact card_le_univ _
  have def_eq : OddC.card=S.ncard+2*m := odd_card.trans deficit
  have sN : S.Nonempty := (Set.ncard_pos S.toFinite).mp (by omega)
  have odd (c : CC G S) (hc : c∈OddC) : Odd (region G S c).card := by
    rw [region_card]
    exact (Set.mem_toFinset (s:=(Deleted G S).coe.oddComponents)).mp hc
  have proper (c : CC G S) : region G S c≠univ := by
    obtain ⟨v,hv⟩ := sN
    exact fun h=>region_out G S c (h ▸ mem_univ v) hv
  have pos (c : CC G S) : 0<crossing G (region G S c) :=
    crossing_pos G conn (region_nonempty G S c) (proper c)
  have hHeavy (c : CC G S) (hc : c∈Heavy) : 3≤crossing G (region G S c) := by
    obtain ⟨o,l⟩ := mem_sdiff.mp hc
    have n : crossing G (region G S c)≠1 := fun e=>l (mem_filter.mpr ⟨o,e⟩)
    obtain ⟨q,hq⟩ := crossing_odd G hG (odd c o)
    have p := pos c
    omega
  have hLight (c : CC G S) (hc : c∈Light) : 9≤(region G S c).card := by
    obtain ⟨o,e⟩ := mem_filter.mp hc
    exact small _ (region_nonempty G S c) (proper c) (odd c o) e
  have hLightCross (c : CC G S) (hc : c∈Light) : crossing G (region G S c)=1 :=
    (mem_filter.mp hc).2
  have bound_cross := global_cross G hG S
  have bound_size := order_region G S
  have sum_split (f : CC G S→ℕ) :
      (∑ c∈Heavy,f c)+(∑ c∈Light,f c)=∑ c∈OddC,f c :=
    sum_sdiff (filter_subset _ _)
  have hLightSum : (∑ c∈Light,crossing G (region G S c))=Light.card := by
    simpa using sum_congr (rfl : Light=Light) hLightCross
  have hHeavyMin : 3*Heavy.card≤∑ c∈Heavy,crossing G (region G S c) := by
    simpa [Nat.mul_comm] using (sum_le_sum (f:=fun _=>3) hHeavy)
  have hLightMin : 9*Light.card≤∑ c∈Light,(region G S c).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (f:=fun _=>9) hLight)
  have bigPos (c : CC G S) (_ : c∈Heavy) : 1≤(region G S c).card :=
    card_pos.mpr (region_nonempty G S c)
  have hHeavySize : Heavy.card≤∑ c∈Heavy,(region G S c).card := by
    simpa using (sum_le_sum (f:=fun _=>1) bigPos)
  have hAll (f : CC G S→ℕ) : (∑ c∈OddC,f c)≤∑ c : CC G S,f c :=
    sum_le_sum_of_subset (subset_univ _)
  have split_cross : 3*Heavy.card+Light.card≤3*S.ncard := by
    have := sum_split (fun c=>crossing G (region G S c))
    have := hAll (fun c=>crossing G (region G S c))
    omega
  have split_size : S.ncard+Heavy.card+9*Light.card≤Fintype.card V := by
    have := sum_split (fun c=>(region G S c).card)
    have := hAll (fun c=>(region G S c).card)
    omega
  have vals : (S.ncard=2*m-1 ∨ S.ncard=2*m) ∧ Light.card=3*m := by omega
  have heavyValues : Heavy.card=if S.ncard=2*m-1 then m-1 else m := by
    split <;> omega
  have leCross := (sum_split (fun c=>crossing G (region G S c))).le.trans
    (hAll (fun c=>crossing G (region G S c)))
  have sat : (∑ c : CC G S,crossing G (region G S c))=3*S.ncard :=
    le_antisymm bound_cross (by
      have low : 3*S.ncard ≤ (∑ c∈Heavy,crossing G (region G S c))+
          (∑ c∈Light,crossing G (region G S c)) := by omega
      exact low.trans leCross)
  have hhcross (c : CC G S) (hc : c∈Heavy) : crossing G (region G S c)=3 := by
    by_contra! h
    have T : (∑ j∈Heavy,3 : ℕ)<∑ j∈Heavy,crossing G (region G S j) :=
      sum_lt_sum hHeavy ⟨c,hc,by have := hHeavy c hc; omega⟩
    simp [Nat.mul_comm] at T
    omega
  have allOdd : OddC=univ := by
    rcases vals.1 with h|h
    · have eq : Nat.card (CC G S)=OddC.card := by omega
      exact eq_univ_of_card OddC (eq.symm.trans Nat.card_eq_fintype_card)
    · apply eq_of_subset_of_card_le (subset_univ _)
      by_contra! unequal
      obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card unequal
      have T : (∑ j∈OddC,(region G S j).card)<∑ j : CC G S,(region G S j).card :=
        sum_lt_sum_of_subset (subset_univ _) (mem_univ c) hc (card_pos.mpr (region_nonempty G S c)) (fun _ _ _=>Nat.zero_le _)
      have q := sum_split (fun c=>(region G S c).card)
      omega
  have partition (c : CC G S) : c∈Heavy ∨ c∈Light := by
    by_cases q : c∈Light
    · exact Or.inr q
    · exact Or.inl (mem_sdiff.mpr ⟨by rw [allOdd]; exact mem_univ _,q⟩)
  let base (c : CC G S) : ℕ := if c∈Light then 9 else 1
  let extra (c : CC G S) : ℕ := (region G S c).card-base c
  have size_actual (c : CC G S) : base c+extra c=(region G S c).card := by
    apply Nat.add_sub_of_le
    unfold base
    split
    · exact hLight c ‹_›
    · exact card_pos.mpr (region_nonempty G S c)
  have bLight : (∑ c∈Light,base c)=9*Light.card := by
    calc
      _ = ∑ _c∈Light,9 := sum_congr rfl fun c hc=>if_pos hc
      _ = _ := by simp [Nat.mul_comm]
  have bHeavy : (∑ c∈Heavy,base c)=Heavy.card := by
    calc
      _ = ∑ _c∈Heavy,1 := sum_congr rfl fun c hc=>if_neg (mem_sdiff.mp hc).2
      _ = _ := by simp
  have total_base : (∑ c : CC G S,base c)=Heavy.card+9*Light.card := by
    have P := sum_split base
    rw [bHeavy,bLight,allOdd] at P
    exact P.symm
  have all_size : (∑ c : CC G S,base c)+(∑ c : CC G S,extra c)=∑ c : CC G S,(region G S c).card := by
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun c _=>size_actual c)
  have exSum : (∑ c : CC G S,extra c)=if S.ncard=2*m-1 then 2 else 0 := by
    split <;> omega
  have maxEx (c : CC G S) : extra c≤2 := by
    have A := single_le_sum (f:=extra) (fun _ _=>Nat.zero_le _) (mem_univ c)
    have B : (∑ c : CC G S,extra c)≤2 := by rw [exSum]; split <;> omega
    exact A.trans B
  have part (c : CC G S) :
      (c∈Heavy ∧ (region G S c).card=1) ∨ (c∈Light ∧ ((region G S c).card=9 ∨ (region G S c).card=11)) := by
    have ord' := size_actual c
    have E := maxEx c
    have o : Odd (region G S c).card := odd c (allOdd.symm ▸ mem_univ c)
    obtain ⟨j,hj⟩ := o
    rcases partition c with h|h
    · have C := hhcross c h
      have B : base c=1 := if_neg (mem_sdiff.mp h).2
      have not3 : (region G S c).card≠3 := by
        intro q
        have F := triple_boundary_five G hG tri q
        omega
      exact Or.inl ⟨h,by omega⟩
    · have B : base c=9 := if_pos h
      exact Or.inr ⟨h,by omega⟩
  let singletonC := {c : CC G S | (region G S c).card=1}.toFinset
  let nineC := {c : CC G S | (region G S c).card=9}.toFinset
  let elevenC := {c : CC G S | (region G S c).card=11}.toFinset
  have sMem (c : CC G S) : c∈singletonC ↔ (region G S c).card=1 := Set.mem_toFinset
  have nMem (c : CC G S) : c∈nineC ↔ (region G S c).card=9 := Set.mem_toFinset
  have eMem (c : CC G S) : c∈elevenC ↔ (region G S c).card=11 := Set.mem_toFinset
  have ss : singletonC=Heavy := by
    ext c
    rw [sMem]
    rcases part c with ⟨mem,h⟩|⟨mem,h⟩
    · simp [mem,h]
    · have ne : c∉Heavy := fun hc=>(mem_sdiff.mp hc).2 mem
      refine ⟨fun T=>?_,fun T=>(ne T).elim⟩
      rcases h with h|h <;> omega
  have ll : Light=nineC∪elevenC := by
    ext c
    rw [mem_union,nMem,eMem]
    rcases part c with ⟨mem,h⟩|⟨mem,h⟩
    · have ne : c∉Light := (mem_sdiff.mp mem).2
      simp [ne,h]
    · simp [mem,h]
  have LL : Disjoint nineC elevenC := by
    rw [Finset.disjoint_left]
    intro c cn ce
    have E := (nMem c).mp cn
    have F := (eMem c).mp ce
    omega
  have extra_by_piece (c : CC G S) : extra c=if c∈elevenC then 2 else 0 := by
    change (region G S c).card-base c=_
    rcases part c with ⟨hc,sz⟩|⟨hc,sz|sz⟩
    · have neq : c∉elevenC := fun h=>by have := (eMem c).mp h; omega
      rw [if_neg neq,sz,show base c=1 from if_neg (mem_sdiff.mp hc).2]
    · have neq : c∉elevenC := fun h=>by have := (eMem c).mp h; omega
      rw [if_neg neq,sz,show base c=9 from if_pos hc]
    · rw [if_pos ((eMem c).mpr sz),sz,show base c=9 from if_pos hc]
  have allExtra : (∑ c : CC G S,extra c)=2*elevenC.card := by
    simp only [extra_by_piece,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,Nat.mul_comm]
  have lcount := card_union_of_disjoint LL
  rw [←ll,vals.2] at lcount
  have eCount : elevenC.card=if S.ncard=2*m-1 then 1 else 0 := by
    split <;> simp only [*] at exSum <;> omega
  have nCount : nineC.card=if S.ncard=2*m-1 then 3*m-1 else 3*m := by
    split <;> simp only [*] at eCount <;> omega
  refine ⟨vals.1,independent_of_global_cross_eq G hG S sat,?_,?_,?_,?_,?_⟩
  · rw [Set.ncard_eq_toFinset_card']
    exact (congrArg Finset.card ss).trans heavyValues
  · rwa [Set.ncard_eq_toFinset_card']
  · rwa [Set.ncard_eq_toFinset_card']
  · intro c
    rcases part c with ⟨hc,sz⟩|⟨hc,sz⟩
    · exact Or.inl ⟨sz,hhcross c hc⟩
    · exact Or.inr ⟨sz,hLightCross c hc⟩
  · intro h
    have cc : Nat.card (CC G S)=OddC.card := by omega
    apply cut_tree conn S (fun x _=>(hG x).le)
    change S.ncard+Nat.card (CC G S)=_
    omega

#print axioms shape_at_30_of_deficit
end CubicExtremalCut
