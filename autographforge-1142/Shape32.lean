import Extremal30Complete

/-! Equality at the third even order in a planar cubic block. -/
namespace CubicExtremalCut
open Finset SimpleGraph MatchingTotal SharpCoverTranslation TuttePadding
open CubicOddDeficiency CubicLocalCut CubicCutQuotient
open CubicAttachment
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The order budget is all spent in components of odd order.
The extras are measured over a singleton or a nine-vertex pendant piece. -/
structure Shape32 (m : ℕ) (S : Set V) : Prop where
  cutSize : S.ncard=2*m-1 ∨ S.ncard=2*m ∨ S.ncard=2*m+1
  independent : ∀ x∈S,∀ y∈S,¬G.Adj x y
  count : Nat.card (CC G S)=S.ncard+2*m
  lightCount : {c : CC G S | crossing G (region G S c)=1}.ncard=3*m
  pieces : ∀ c : CC G S,
    ((region G S c).card=1 ∨ (region G S c).card=5) ∧ crossing G (region G S c)=3 ∨
    ((region G S c).card=9 ∨ (region G S c).card=11 ∨ (region G S c).card=13) ∧
      crossing G (region G S c)=1
  smallTree : S.ncard=2*m-1 → (Collapse G (cutMap G S)).IsTree

theorem shape_at_32_of_deficit (hG : ∀x,G.degree x=3) (conn : G.Connected)
    (tri : ∀ a b c,G.Adj a b → G.Adj a c → ¬G.Adj b c)
    (small : ∀ s : Finset V,s.Nonempty → s≠univ → Odd s.card → crossing G s=1 → 9≤s.card)
    {m : ℕ} (hm : 0<m) (ord : Fintype.card V=30*m+2)
    (S : Set V) (deficit : (D G S).coe.oddComponents.ncard=S.ncard+2*m) :
    Shape32 G m S := by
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
  have vals : (S.ncard=2*m-1 ∨ S.ncard=2*m ∨ S.ncard=2*m+1) ∧ Light.card=3*m := by omega
  have hc : Heavy.card+m=S.ncard := by omega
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
    ext c
    simp only [mem_univ,iff_true]
    by_contra no
    have T : (∑ j∈OddC,crossing G (region G S j))<∑ j : CC G S,crossing G (region G S j) :=
      sum_lt_sum_of_subset (subset_univ _) (mem_univ c) no (pos c) (fun _ _ _=>Nat.zero_le _)
    have E := sum_split (fun c=>crossing G (region G S c))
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
  have exSum : (∑ c : CC G S,extra c)≤4 := by omega
  have maxEx (c : CC G S) : extra c≤4 :=
    (single_le_sum (f:=extra) (fun _ _=>Nat.zero_le _) (mem_univ c)).trans exSum
  have light_set : Light={c : CC G S | crossing G (region G S c)=1}.toFinset := by
    ext c
    rw [Set.mem_toFinset,mem_filter,allOdd]
    simp
  have cc : Nat.card (CC G S)=OddC.card := by rw [allOdd,card_univ,Nat.card_eq_fintype_card]
  refine ⟨vals.1,independent_of_global_cross_eq G hG S sat,cc.trans def_eq,?_,?_,?_⟩
  · rw [Set.ncard_eq_toFinset_card',←light_set]
    exact vals.2
  · intro c
    have ord' := size_actual c
    have E := maxEx c
    obtain ⟨j,hj⟩ := odd c (allOdd.symm ▸ mem_univ c)
    rcases partition c with h|h
    · have C := hhcross c h
      have B : base c=1 := if_neg (mem_sdiff.mp h).2
      have not3 : (region G S c).card≠3 := by
        intro q
        have F := triple_boundary_five G hG tri q
        omega
      exact Or.inl ⟨by omega,C⟩
    · have B : base c=9 := if_pos h
      exact Or.inr ⟨by omega,hLightCross c h⟩
  · intro h
    apply cut_tree conn S (fun x _=>(hG x).le)
    change S.ncard+Nat.card (CC G S)=_
    omega

#print axioms shape_at_32_of_deficit
end CubicExtremalCut
