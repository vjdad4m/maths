import ExtremalCut

/-! Equality in the planar-scale bound fixes the complete separator profile. -/
namespace CubicExtremalCut
open Finset SimpleGraph MatchingTotal SharpCoverTranslation TuttePadding
open CubicOddDeficiency CubicLocalCut CubicCutQuotient

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

structure Shape (m : ℕ) (S : Set V) : Prop where
  cutSize : S.ncard=2*m-1
  independent : ∀ x∈S,∀ y∈S,¬G.Adj x y
  tree : (Collapse G (cutMap G S)).IsTree
  oneCount : {c : CC G S | (region G S c).card=1}.ncard=m-1
  nineCount : {c : CC G S | (region G S c).card=9}.ncard=3*m
  pieces : ∀ c : CC G S,
    ((region G S c).card=1 ∧ crossing G (region G S c)=3) ∨
    ((region G S c).card=9 ∧ crossing G (region G S c)=1)

theorem shape_of_deficit (hG : ∀x,G.degree x=3) (conn : G.Connected)
    (small : ∀ s : Finset V,s.Nonempty → s≠univ → Odd s.card → crossing G s=1 → 9≤s.card)
    {m : ℕ} (hm : 0<m) (ord : Fintype.card V=30*m-2)
    (S : Set V) (deficit : (D G S).coe.oddComponents.ncard=S.ncard+2*m) :
    Shape G m S := by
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
  have vals : S.ncard=2*m-1 ∧ Heavy.card=m-1 ∧ Light.card=3*m := by omega
  have ccExact : Nat.card (CC G S)=OddC.card := by omega
  have allOdd : OddC=univ := by
    apply eq_univ_of_card
    exact ccExact.symm.trans Nat.card_eq_fintype_card
  have tree : (Collapse G (cutMap G S)).IsTree :=
    cut_tree conn S (fun x _=>(hG x).le) (by change S.ncard+Nat.card (CC G S)=_; omega)
  have size_sum := (sum_split (fun c=>(region G S c).card)).le.trans
    (hAll (fun c=>(region G S c).card))
  have cross_sum := (sum_split (fun c=>crossing G (region G S c))).le.trans
    (hAll (fun c=>crossing G (region G S c)))
  have sat : (∑ c : CC G S,crossing G (region G S c))=3*S.ncard :=
    le_antisymm bound_cross (by
      have low : 3*S.ncard ≤ (∑ c∈Heavy,crossing G (region G S c))+
          (∑ c∈Light,crossing G (region G S c)) := by omega
      exact low.trans cross_sum)
  have hhsize (c : CC G S) (hc : c∈Heavy) : (region G S c).card=1 := by
    by_contra! h
    have T : (∑ j∈Heavy,1 : ℕ)<∑ j∈Heavy,(region G S j).card :=
      sum_lt_sum bigPos ⟨c,hc,by have := bigPos c hc; omega⟩
    simp at T
    omega
  have hlsize (c : CC G S) (hc : c∈Light) : (region G S c).card=9 := by
    by_contra! h
    have T : (∑ j∈Light,9 : ℕ)<∑ j∈Light,(region G S j).card :=
      sum_lt_sum hLight ⟨c,hc,by have := hLight c hc; omega⟩
    simp [Nat.mul_comm] at T
    omega
  have hhcross (c : CC G S) (hc : c∈Heavy) : crossing G (region G S c)=3 := by
    by_contra! h
    have T : (∑ j∈Heavy,3 : ℕ)<∑ j∈Heavy,crossing G (region G S j) :=
      sum_lt_sum hHeavy ⟨c,hc,by have := hHeavy c hc; omega⟩
    simp [Nat.mul_comm] at T
    omega
  have partition (c : CC G S) : c∈Heavy ∨ c∈Light := by
    by_cases q : c∈Light
    · exact Or.inr q
    · exact Or.inl (mem_sdiff.mpr ⟨by rw [allOdd]; exact mem_univ _,q⟩)
  have heavies : {c : CC G S | (region G S c).card=1}.toFinset=Heavy := by
    ext c
    rw [Set.mem_toFinset]
    change (region G S c).card=1 ↔ c∈Heavy
    refine ⟨fun h=>?_,hhsize c⟩
    rcases partition c with q|q
    · exact q
    · have h' := hlsize c q
      omega
  have lights : {c : CC G S | (region G S c).card=9}.toFinset=Light := by
    ext c
    rw [Set.mem_toFinset]
    change (region G S c).card=9 ↔ c∈Light
    refine ⟨fun h=>?_,hlsize c⟩
    rcases partition c with q|q
    · have h' := hhsize c q
      omega
    · exact q
  refine ⟨vals.1,independent_of_global_cross_eq G hG S sat,tree,?_,?_,?_⟩
  · rw [Set.ncard_eq_toFinset_card',heavies,vals.2.1]
  · rw [Set.ncard_eq_toFinset_card',lights,vals.2.2]
  · intro c
    rcases partition c with h|h
    · exact Or.inl ⟨hhsize c h,hhcross c h⟩
    · exact Or.inr ⟨hlsize c h,hLightCross c h⟩

#print axioms shape_of_deficit
end CubicExtremalCut
