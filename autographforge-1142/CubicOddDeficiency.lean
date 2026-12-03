import CubicCutQuotient
import CubicLocalCut

/-! The exact odd-component deficiency bound for connected triangle-free cubic graphs. -/
namespace CubicOddDeficiency
open Finset SimpleGraph CubicCutQuotient CubicLocalCut
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
abbrev CC (S : Set V) := (Deleted G S).coe.ConnectedComponent

noncomputable def vertices (S : Set V) : Finset V := S.toFinite.toFinset

omit [DecidableEq V] in
@[simp] theorem mem_vertices (S : Set V) (x : V) : x∈vertices S ↔ x∈S := Set.Finite.mem_toFinset _

omit [DecidableEq V] in
@[simp] theorem card_vertices (S : Set V) : (vertices S).card=S.ncard :=
  (Set.ncard_eq_toFinset_card _).symm

noncomputable def region (S : Set V) (c : CC G S) : Finset V := by
  classical
  exact c.supp.toFinset.image Subtype.val

theorem region_spec (S : Set V) (c : CC G S) (v : V) :
    v∈region G S c ↔ v ∈ Subtype.val '' c.supp := by
  classical
  simp [region,mem_image,Set.mem_image]

theorem region_card (S : Set V) (c : CC G S) :
    (region G S c).card=c.supp.ncard := by
  classical
  rw [region,card_image_of_injective _ Subtype.val_injective,←Set.ncard_eq_toFinset_card']

theorem region_out (S : Set V) (c : CC G S) {x : V} (hx : x∈region G S c) : x∉S := by
  obtain ⟨v, _, rfl⟩ := (region_spec G S c x).mp hx
  exact v.prop.2

theorem region_near (S : Set V) (c : CC G S) {x y : V}
    (hx : x∈region G S c) (hy : y∉S) (adj : G.Adj x y) : y∈region G S c := by
  have xh : x ∈ (Deleted G S).verts := ⟨by simp,region_out G S c hx⟩
  have yh : y ∈ (Deleted G S).verts := ⟨by simp,hy⟩
  have e : (Deleted G S).Adj x y := by simp [adj,region_out G S c hx,hy]
  exact (region_spec G S c y).mpr (ConnectedComponent.mem_coe_supp_of_adj
    ((region_spec G S c x).mp hx) yh e)

theorem region_nonempty (S : Set V) (c : CC G S) : (region G S c).Nonempty := by
  obtain ⟨v,e⟩ := c.exists_rep
  exact ⟨v,(region_spec G S _ v).mpr ⟨v,(ConnectedComponent.mem_supp_iff c v).mpr e,rfl⟩⟩

theorem region_disjoint (S : Set V) {c d : CC G S} (ne : c≠d) :
    Disjoint (region G S c) (region G S d) := by
  rw [Finset.disjoint_left]
  intro v hc hd
  obtain ⟨x,hx,rfl⟩ := (region_spec G S c v).mp hc
  obtain ⟨y,hy,he⟩ := (region_spec G S d x.val).mp hd
  have eq : y=x := Subtype.ext he
  subst y
  exact ne (ConnectedComponent.eq_of_common_vertex hx hy)

theorem region_union (S : Set V) [Fintype (CC G S)] :
    (univ : Finset (CC G S)).biUnion (region G S)=(univ : Finset V)\(vertices S) := by
  classical
  ext v
  constructor
  · intro h
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp h
    exact mem_sdiff.mpr ⟨mem_univ _,by simpa using region_out G S c hc⟩
  · intro h
    have hv : v∉S := by simpa using (mem_sdiff.mp h).2
    let x : (Deleted G S).verts := ⟨v,⟨by simp,hv⟩⟩
    exact mem_biUnion.mpr ⟨(Deleted G S).coe.connectedComponentMk x,mem_univ _,
      (region_spec G S _ v).mpr ⟨x,by simp,rfl⟩⟩

theorem order_region (S : Set V) [Fintype (CC G S)] :
    S.ncard + (∑ c : CC G S,(region G S c).card) = Fintype.card V := by
  classical
  have h := card_sdiff_add_card_eq_card (subset_univ ((vertices S) : Finset V))
  rw [← region_union G S,card_biUnion] at h
  · simpa [add_comm] using h
  · exact fun _ _ _ _ ne=>region_disjoint G S ne

theorem crossing_region (S : Set V) [Fintype (CC G S)] (c : CC G S) :
    crossing G (region G S c) =
      ∑ x∈region G S c,∑ y∈(vertices S),if G.Adj x y then 1 else 0 := by
  classical
  unfold crossing
  apply sum_congr rfl
  intro x hx
  have B : boundary G (region G S c) x = (vertices S).filter (G.Adj x) := by
    ext y
    simp only [boundary,mem_sdiff,mem_neighborFinset,mem_filter,mem_vertices]
    exact ⟨fun ⟨e,hy⟩=>⟨by
      by_contra hn
      exact hy (region_near G S c hx hn e),e⟩,fun ⟨hy,e⟩=>⟨e,fun c=>region_out G S _ c hy⟩⟩
  rw [B,card_eq_sum_ones,sum_filter]

theorem global_cross (hG : ∀ x,G.degree x=3) (S : Set V) [Fintype (CC G S)] :
    (∑ c : CC G S,crossing G (region G S c)) ≤ 3*S.ncard := by
  classical
  simp only [crossing_region G S]
  rw [← sum_biUnion (fun _ _ _ _ ne=>region_disjoint G S ne),region_union G S,sum_comm]
  calc
    _ ≤ ∑ y∈(vertices S),G.degree y := by
      apply sum_le_sum
      intro y _
      rw [← card_neighborFinset_eq_degree]
      simp only [← sum_filter,← card_eq_sum_ones]
      apply card_le_card
      intro x hx
      exact (G.mem_neighborFinset y x).mpr (mem_filter.mp hx).2.symm
    _ = _ := by simp [hG,Nat.mul_comm]


theorem independent_of_global_cross_eq (hG : ∀ x,G.degree x=3) (S : Set V)
    [Fintype (CC G S)] (equal : (∑ c : CC G S,crossing G (region G S c)) = 3*S.ncard) :
    ∀ x∈S,∀ y∈S,¬G.Adj x y := by
  classical
  simp only [crossing_region G S] at equal
  rw [← sum_biUnion (fun _ _ _ _ ne=>region_disjoint G S ne),region_union G S,sum_comm] at equal
  intro x hx y hy xy
  have E (w : V) :
      ((univ : Finset V) \ vertices S).filter (fun z=>G.Adj z w) ⊆ G.neighborFinset w := by
    intro z hz
    exact (G.mem_neighborFinset w z).mpr (mem_filter.mp hz).2.symm
  have sub : ((univ : Finset V) \ vertices S).filter (fun z=>G.Adj z x) ⊂ G.neighborFinset x := by
    apply ssubset_iff_subset_ne.mpr
    refine ⟨E x,fun h=>?_⟩
    have H := h.symm ▸ (G.mem_neighborFinset x y).mpr xy
    exact (mem_sdiff.mp (mem_filter.mp H).1).2 ((mem_vertices S y).mpr hy)
  have le (w : V) (_ : w∈vertices S) :
      (∑ z∈(univ : Finset V) \ vertices S,if G.Adj z w then 1 else 0)≤G.degree w := by
    rw [←card_neighborFinset_eq_degree,←sum_filter,←card_eq_sum_ones]
    exact card_le_card (E w)
  have lt : (∑ z∈(univ : Finset V) \ vertices S,if G.Adj z x then 1 else 0)<G.degree x := by
    rw [←card_neighborFinset_eq_degree,←sum_filter,←card_eq_sum_ones]
    exact card_lt_card sub
  have lower := sum_lt_sum le ⟨x,(mem_vertices S x).mpr hx,lt⟩
  have value : (∑ w∈vertices S,G.degree w)=3*S.ncard := by simp [hG,Nat.mul_comm]
  omega

def branchSize (stronger : Bool) : ℕ := if stronger then 9 else 7
def scale (stronger : Bool) : ℕ := if stronger then 15 else 12

theorem deficiency_counting (branch : ℕ) (hG : ∀ x,G.degree x=3) (conn : G.Connected)
    (small : ∀ s : Finset V,s.Nonempty → s≠univ → Odd s.card →
      crossing G s=1 → branch≤s.card)
    (S : Set V) :
    ∃ light heavy : ℕ,
      light+heavy=(Deleted G S).coe.oddComponents.ncard ∧
      3*heavy+light≤3*S.ncard ∧
      S.ncard+heavy+branch*light≤Fintype.card V ∧
      (Deleted G S).coe.oddComponents.ncard≤2*S.ncard+1 := by
  classical
  let : Fintype (CC G S) := Fintype.ofFinite _
  let OddC := (Deleted G S).coe.oddComponents.toFinset
  let Light := OddC.filter (fun c=>crossing G (region G S c)=1)
  let Heavy := OddC\Light
  have odd_card : OddC.card=(Deleted G S).coe.oddComponents.ncard := (Set.ncard_eq_toFinset_card' _).symm
  have split : Heavy.card + Light.card=OddC.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have size : S.ncard + Nat.card (CC G S) ≤ 3*S.ncard+1 :=
    component_count conn S (fun x _=>(hG x).le)
  have odd_count : OddC.card ≤ Nat.card (CC G S) := by
    rw [Nat.card_eq_fintype_card]
    exact card_le_univ _
  by_cases eS : S=∅
  · subst S
    have ev : Even (Fintype.card V) := by
      have deg := G.sum_degrees_eq_twice_card_edges
      have L : (∑ v : V,G.degree v)=3*Fintype.card V := by simp [hG,Nat.mul_comm]
      rw [L] at deg
      exact ⟨Fintype.card V/2,by omega⟩
    have hcard : Nat.card (Deleted G (∅ : Set V)).verts=Fintype.card V := by
      rw [Subgraph.deleteVerts_verts,Set.sdiff_empty,Subgraph.verts_top,Nat.card_coe_set_eq,
        Set.ncard_univ,Nat.card_eq_fintype_card]
    have hn : ¬ Odd (Deleted G (∅ : Set V)).coe.oddComponents.ncard := by
      intro h
      have q := (odd_ncard_oddComponents _).mp h
      change Odd (Nat.card (Deleted G (∅ : Set V)).verts) at q
      rw [hcard] at q
      obtain ⟨a,ha⟩ := ev
      obtain ⟨b,hb⟩ := q
      omega
    simp only [Set.ncard_empty,zero_add] at size
    rw [Set.ncard_empty]
    rw [odd_card] at odd_count
    have H : (Deleted G (∅ : Set V)).coe.oddComponents.ncard=0 := by
      by_contra h
      have E : (Deleted G (∅ : Set V)).coe.oddComponents.ncard=1 := by omega
      exact hn (E ▸ (show Odd (1:ℕ) by decide))
    rw [H]
    exact ⟨0,0,by simp⟩
  · have sNonempty : S.Nonempty := Set.nonempty_iff_ne_empty.mpr eS
    have odd (c : CC G S) (hc : c∈OddC) : Odd (region G S c).card := by
      rw [region_card]
      exact (Set.mem_toFinset (s:=(Deleted G S).coe.oddComponents)).mp hc
    have proper (c : CC G S) : region G S c≠univ := by
      obtain ⟨v,hv⟩ := sNonempty
      exact fun h=>region_out G S c (h ▸ mem_univ v) hv
    have pos (c : CC G S) : 0<crossing G (region G S c) :=
      crossing_pos G conn (region_nonempty G S c) (proper c)
    have hHeavy (c : CC G S) (hc : c∈Heavy) : 3≤crossing G (region G S c) := by
      obtain ⟨o,l⟩ := mem_sdiff.mp hc
      have n : crossing G (region G S c)≠1 := fun e=>l (mem_filter.mpr ⟨o,e⟩)
      obtain ⟨q,hq⟩ := crossing_odd G hG (odd c o)
      have p := pos c
      omega
    have hLight (c : CC G S) (hc : c∈Light) : branch≤(region G S c).card := by
      obtain ⟨o,e⟩ := mem_filter.mp hc
      exact small _ (region_nonempty G S c) (proper c) (odd c o) e
    have bound_cross := global_cross G hG S
    have bound_size := order_region G S
    have sum_split (f : CC G S→ℕ) :
        (∑ c∈Heavy,f c)+(∑ c∈Light,f c)=∑ c∈OddC,f c :=
      sum_sdiff (filter_subset _ _)
    have split_cross : 3*Heavy.card + Light.card ≤ 3*S.ncard := by
      have L : Light.card ≤ ∑ c∈Light,crossing G (region G S c) := by
        simpa using (sum_le_sum (g:=fun c=>crossing G (region G S c))
          (f:=fun _=>1) (fun c _=>pos c))
      have H : 3*Heavy.card ≤ ∑ c∈Heavy,crossing G (region G S c) := by
        simpa [Nat.mul_comm] using (sum_le_sum (f:=fun _=>3) hHeavy)
      have T : (∑ c∈OddC,crossing G (region G S c)) ≤ ∑ c : CC G S,crossing G (region G S c) :=
        sum_le_sum_of_subset (subset_univ _)
      have P := sum_split (fun c=>crossing G (region G S c))
      omega
    have split_size : S.ncard + Heavy.card + branch*Light.card ≤ Fintype.card V := by
      have L : branch*Light.card ≤ ∑ c∈Light,(region G S c).card := by
        simpa [Nat.mul_comm] using (sum_le_sum (f:=fun _=>branch) hLight)
      have H : Heavy.card ≤ ∑ c∈Heavy,(region G S c).card := by
        simpa using (sum_le_sum (f:=fun _=>1) (g:=fun c=>(region G S c).card)
          (fun c (_ : c∈Heavy)=>card_pos.mpr (region_nonempty G S c)))
      have T : (∑ c∈OddC,(region G S c).card) ≤ ∑ c : CC G S,(region G S c).card :=
        sum_le_sum_of_subset (subset_univ _)
      have P := sum_split (fun c=>(region G S c).card)
      omega
    exact ⟨Light.card,Heavy.card,by omega,split_cross,split_size,by omega⟩

theorem deficiency_scaled (stronger : Bool) (hG : ∀ x,G.degree x=3) (conn : G.Connected)
    (small : ∀ s : Finset V,s.Nonempty → s≠univ → Odd s.card →
      crossing G s=1 → branchSize stronger≤s.card)
    (S : Set V) :
    scale stronger*(Deleted G S).coe.oddComponents.ncard ≤
      Fintype.card V+scale stronger*S.ncard+2 := by
  obtain ⟨light,heavy,eq,cross,bound,cc⟩ :=
    deficiency_counting G (branchSize stronger) hG conn small S
  cases stronger <;> simp [branchSize,scale] at bound ⊢ <;> omega

noncomputable def bridgeCount : ℕ := by
  classical
  exact (G.edgeFinset.filter G.IsBridge).card

open scoped Sym2 in
theorem deficiency_by_bridges (hG : ∀ x,G.degree x=3) (conn : G.Connected)
    (S : Set V) :
    3*(Deleted G S).coe.oddComponents.ncard ≤ 3*S.ncard+2*bridgeCount G := by
  classical
  let : Fintype (CC G S) := Fintype.ofFinite _
  let OddC := (Deleted G S).coe.oddComponents.toFinset
  let Light := OddC.filter (fun c=>crossing G (region G S c)=1)
  let Heavy := OddC\Light
  have odd_card : OddC.card=(Deleted G S).coe.oddComponents.ncard := (Set.ncard_eq_toFinset_card' _).symm
  have split : Heavy.card + Light.card=OddC.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have size : S.ncard + Nat.card (CC G S) ≤ 3*S.ncard+1 :=
    component_count conn S (fun x _=>(hG x).le)
  have odd_count : OddC.card ≤ Nat.card (CC G S) := by
    rw [Nat.card_eq_fintype_card]
    exact card_le_univ _
  by_cases eS : S=∅
  · subst S
    have ev : Even (Fintype.card V) := by
      have deg := G.sum_degrees_eq_twice_card_edges
      have L : (∑ v : V,G.degree v)=3*Fintype.card V := by simp [hG,Nat.mul_comm]
      rw [L] at deg
      exact ⟨Fintype.card V/2,by omega⟩
    have hcard : Nat.card (Deleted G (∅ : Set V)).verts=Fintype.card V := by
      rw [Subgraph.deleteVerts_verts,Set.sdiff_empty,Subgraph.verts_top,Nat.card_coe_set_eq,
        Set.ncard_univ,Nat.card_eq_fintype_card]
    have hn : ¬ Odd (Deleted G (∅ : Set V)).coe.oddComponents.ncard := by
      intro h
      have q := (odd_ncard_oddComponents _).mp h
      change Odd (Nat.card (Deleted G (∅ : Set V)).verts) at q
      rw [hcard] at q
      obtain ⟨a,ha⟩ := ev
      obtain ⟨b,hb⟩ := q
      omega
    simp only [Set.ncard_empty,zero_add] at size
    rw [Set.ncard_empty]
    rw [odd_card] at odd_count
    have H : (Deleted G (∅ : Set V)).coe.oddComponents.ncard=0 := by
      by_contra h
      have E : (Deleted G (∅ : Set V)).coe.oddComponents.ncard=1 := by omega
      exact hn (E ▸ (show Odd (1:ℕ) by decide))
    rw [H]; simp
  · have sNonempty : S.Nonempty := Set.nonempty_iff_ne_empty.mpr eS
    have odd (c : CC G S) (hc : c∈OddC) : Odd (region G S c).card := by
      rw [region_card]
      exact (Set.mem_toFinset (s:=(Deleted G S).coe.oddComponents)).mp hc
    have proper (c : CC G S) : region G S c≠univ := by
      obtain ⟨v,hv⟩ := sNonempty
      exact fun h=>region_out G S c (h ▸ mem_univ v) hv
    have pos (c : CC G S) : 0<crossing G (region G S c) :=
      crossing_pos G conn (region_nonempty G S c) (proper c)
    have hHeavy (c : CC G S) (hc : c∈Heavy) : 3≤crossing G (region G S c) := by
      obtain ⟨o,l⟩ := mem_sdiff.mp hc
      have n : crossing G (region G S c)≠1 := fun e=>l (mem_filter.mpr ⟨o,e⟩)
      obtain ⟨q,hq⟩ := crossing_odd G hG (odd c o)
      have p := pos c
      omega
    have bound_cross := global_cross G hG S
    have split_cross : 3*Heavy.card + Light.card ≤ 3*S.ncard := by
      have L : Light.card ≤ ∑ c∈Light,crossing G (region G S c) := by
        simpa using (sum_le_sum (g:=fun c=>crossing G (region G S c))
          (f:=fun _=>1) (fun c _=>pos c))
      have H : 3*Heavy.card ≤ ∑ c∈Heavy,crossing G (region G S c) := by
        simpa [Nat.mul_comm] using (sum_le_sum (f:=fun _=>3) hHeavy)
      have T : (∑ c∈OddC,crossing G (region G S c)) ≤ ∑ c : CC G S,crossing G (region G S c) :=
        sum_le_sum_of_subset (subset_univ _)
      have P := sum_sdiff (f:=fun c=>crossing G (region G S c))
        (show Light⊆OddC from filter_subset _ _)
      change (∑ c∈Heavy,crossing G (region G S c)) + (∑ c∈Light,crossing G (region G S c)) =
        ∑ c∈OddC,crossing G (region G S c) at P
      omega
    let B := G.edgeFinset.filter G.IsBridge
    have pick (c : Light) :
        ∃ a b : V,a∈region G S c.val ∧ b∈S ∧ G.Adj a b ∧ G.IsBridge s(a,b) := by
      have one := (mem_filter.mp c.prop).2
      obtain ⟨a,ha,b,hb,ab,bridge,uniq⟩ := single_crossing_is_bridge G one
      have bs : b∈S := by
        by_contra ng
        exact hb (region_near G S c.val ha ng ab)
      exact ⟨a,b,ha,bs,ab,bridge⟩
    choose a b ea eb adj br using pick
    let f (c : Light) : B :=
      ⟨s(a c,b c),mem_filter.mpr ⟨G.mem_edgeFinset.mpr (adj c),br c⟩⟩
    have inj : Function.Injective f := by
      intro c d h
      have e : s(a c,b c)=s(a d,b d) := congrArg Subtype.val h
      rcases (Sym2.mk_eq_mk_iff (p:=(a c,b c)) (q:=(a d,b d))).mp e with P|P
      · have A : a c=a d := congrArg Prod.fst P
        apply Subtype.ext
        by_contra ne
        have D := region_disjoint G S ne
        exact Finset.disjoint_left.mp D (ea c) (A.symm ▸ ea d)
      · have A : a c=b d := congrArg Prod.fst P
        exact False.elim (region_out G S c.val (ea c) (A.symm ▸ eb d))
    have cl : Light.card≤bridgeCount G := by
      have Q := Fintype.card_le_of_injective f inj
      rw [Fintype.card_coe,Fintype.card_coe] at Q
      exact Q
    omega

theorem deficiency (hG : ∀ x,G.degree x=3) (conn : G.Connected)
    (tri : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (S : Set V) :
    12*(Deleted G S).coe.oddComponents.ncard ≤ Fintype.card V+12*S.ncard+2 :=
  deficiency_scaled G false hG conn
    (fun s _ _ odd one=>seven_of_single_crossing G hG tri (s:=s) odd one) S

#print axioms deficiency_scaled

#print axioms deficiency
end CubicOddDeficiency
