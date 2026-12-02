import CubicResidue
import MatchingTotal
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A two-rail ring carries two odd private branches per hub.
The odd branch parity obstructions therefore add even though the graph
remains connected. -/
namespace CubicCoverRing
open Finset SimpleGraph
open scoped Sym2
abbrev A := Fin 20
abbrev I (t : ℕ) := Fin (t+2)
abbrev V (t : ℕ) := I t × A
abbrev rot (t : ℕ) := finRotate (t+2)
def mask : A → ℕ := ![20,24,9,6,35,528400,7168,3584,3584,4480,448,448,608,917504,458752,458752,573440,57344,57344,73760]
def parent : A → A := ![0,4,0,2,0,4,12,9,9,12,6,6,5,19,16,16,19,13,13,5]
def level : A → ℕ := ![0,2,1,2,1,2,4,5,5,4,5,5,3,4,5,5,4,5,5,3]

def LA (u v : A) : Prop := (mask u).testBit v.val=true
instance (u v : A) : Decidable (LA u v) :=
  inferInstanceAs (Decidable ((mask u).testBit v.val=true))
private theorem la_symm : ∀ a b, LA a b → LA b a := by decide
private theorem la_loop : ∀ a, ¬LA a a := by decide
def base : SimpleGraph A where
  Adj := LA
  symm := ⟨la_symm⟩
  loopless := ⟨la_loop⟩
instance : DecidableRel base.Adj := inferInstanceAs (DecidableRel LA)

def cross {t : ℕ} (x : V t) : Option (V t) :=
  if x.2=0 then some ((rot t).symm x.1,1)
  else if x.2=1 then some (rot t x.1,0)
  else if x.2=2 then some ((rot t).symm x.1,3)
  else if x.2=3 then some (rot t x.1,2)
  else none

private theorem rot_ne {t : ℕ} (i : I t) : rot t i≠i := by
  intro h
  rw [finRotate_apply] at h
  have H := add_left_cancel (h.trans (add_zero i).symm)
  exact (by decide : (1:ℕ)≠0) (congrArg Fin.val H)

private theorem invrot_ne {t : ℕ} (i : I t) : (rot t).symm i≠i := by
  intro e
  have H := congrArg (rot t) e
  simp at H

private theorem cross_symm {t : ℕ} {u v : V t} (h : cross u=some v) : cross v=some u := by
  obtain ⟨i,a⟩ := u
  by_cases h0 : a=0
  · subst a
    have e : ((rot t).symm i,(1:A))=v := by simpa [cross] using h
    subst v
    simp [cross]
  · by_cases h1 : a=1
    · subst a
      have e : (rot t i,(0:A))=v := by simpa [cross] using h
      subst v
      simp [cross]
    · by_cases h2 : a=2
      · subst a
        have e : ((rot t).symm i,(3:A))=v := by simpa [cross] using h
        subst v
        simp [cross]
      · by_cases h3 : a=3
        · subst a
          have e : (rot t i,(2:A))=v := by simpa [cross] using h
          subst v
          simp [cross]
        · simp [cross,h0,h1,h2,h3] at h

private theorem cross_sep {t : ℕ} {u v : V t} (h : cross u=some v) :
    u.1≠v.1 ∧ u.2.val<4 ∧ v.2.val<4 := by
  obtain ⟨i,a⟩ := u
  by_cases h0 : a=0
  · subst a
    have e : ((rot t).symm i,(1:A))=v := by simpa [cross] using h
    subst v
    exact ⟨(invrot_ne i).symm,by change (0:ℕ)<4; decide,by change (1:ℕ)<4; decide⟩
  · by_cases h1 : a=1
    · subst a
      have e : (rot t i,(0:A))=v := by simpa [cross] using h
      subst v
      exact ⟨(rot_ne i).symm,by change (1:ℕ)<4; decide,by change (0:ℕ)<4; decide⟩
    · by_cases h2 : a=2
      · subst a
        have e : ((rot t).symm i,(3:A))=v := by simpa [cross] using h
        subst v
        exact ⟨(invrot_ne i).symm,by change (2:ℕ)<4; decide,by change (3:ℕ)<4; decide⟩
      · by_cases h3 : a=3
        · subst a
          have e : (rot t i,(2:A))=v := by simpa [cross] using h
          subst v
          exact ⟨(rot_ne i).symm,by change (3:ℕ)<4; decide,by change (2:ℕ)<4; decide⟩
        · simp [cross,h0,h1,h2,h3] at h

def G (t : ℕ) : SimpleGraph (V t) where
  Adj x y := (x.1=y.1 ∧ base.Adj x.2 y.2) ∨ cross x=some y
  symm := ⟨fun _ _ h=>h.elim (fun h=>Or.inl ⟨h.1.symm,h.2.symm⟩) (fun h=>Or.inr (cross_symm h))⟩
  loopless := ⟨fun _ h=>h.elim (fun h=>base.loopless.irrefl _ h.2) (fun h=>(cross_sep h).1 rfl)⟩
instance (t : ℕ) : DecidableRel (G t).Adj := fun _ _=>inferInstanceAs (Decidable (_ ∨ _))

private theorem base_tf : ∀ a b c, base.Adj a b → base.Adj a c → ¬base.Adj b c := by decide

theorem trianglefree (t : ℕ) (u v w : V t)
    (e : (G t).Adj u v) (f : (G t).Adj u w) : ¬(G t).Adj v w := by
  intro h
  rcases e with e|e <;> rcases f with f|f
  · rcases h with h|h
    · exact base_tf _ _ _ e.2 f.2 h.2
    · exact (cross_sep h).1 (e.1.symm.trans f.1)
  · rcases h with h|h
    · exact (cross_sep f).1 (e.1.trans h.1)
    · have eq := Option.some.inj ((cross_symm f).symm.trans (cross_symm h))
      exact base.loopless.irrefl _ (eq ▸ e.2)
  · rcases h with h|h
    · exact (cross_sep e).1 (f.1.trans h.1.symm)
    · have eq := Option.some.inj ((cross_symm e).symm.trans h)
      exact base.loopless.irrefl _ (eq ▸ f.2)
  · exact (G t).loopless.irrefl _ ((Option.some.inj (e.symm.trans f)) ▸ h)

private theorem locality_spec : ∀ a, a≠0 → base.Adj (parent a) a ∧ level (parent a)<level a := by
  decide

private theorem locally_reach {t : ℕ} (i : I t) (v : A) : (G t).Reachable (i,0) (i,v) := by
  induction n : level v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases h : v=0
    · subst v; exact .rfl
    · obtain ⟨e,lt⟩ := locality_spec v h
      exact (ih (level (parent v)) (n ▸ lt) _ rfl).trans
        ((show (G t).Adj (i,parent v) (i,v) from Or.inl ⟨rfl,e⟩).reachable)

private theorem next_ind {t : ℕ} (P : I t → Prop) (h0 : P 0)
    (step : ∀ i, P i → P (rot t i)) : ∀ i, P i := by
  rintro ⟨n,h⟩
  induction n with
  | zero => exact h0
  | succ n ih =>
    let j : I t := ⟨n,by omega⟩
    have eq : rot t j=⟨n+1,h⟩ := by
      apply Fin.ext
      rw [finRotate_apply,Fin.val_add_one_of_lt]
      change n<t+1
      omega
    rw [← eq]
    exact step j (ih j.isLt)

theorem connected (t : ℕ) : (G t).Connected := by
  have reach : ∀ i, (G t).Reachable (0,0) (i,0) := by
    refine next_ind _ .rfl (fun i h=>?_ )
    have E : (G t).Adj (i,(1:A)) (rot t i,(0:A)) := Or.inr (by simp [cross])
    exact (h.trans (locally_reach i 1)).trans E.reachable
  have R (u : V t) := (reach u.1).trans (locally_reach u.1 u.2)
  exact ⟨fun u v => (R u).symm.trans (R v)⟩

private theorem base_degree : ∀ a, base.degree a=if a.val<4 then 2 else 3 := by decide

private theorem cross_card {t : ℕ} (x : V t) :
    (cross x).toFinset.card=if x.2.val<4 then 1 else 0 := by
  obtain ⟨i,a⟩ := x
  have four : ∀ a : A,a.val<4 ↔ a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by decide
  by_cases h : a.val<4
  · rcases (four a).mp h with rfl|rfl|rfl|rfl <;> simp [cross]
  · have H : ¬(a=0 ∨ a=1 ∨ a=2 ∨ a=3) := fun e=>h ((four a).mpr e)
    push Not at H
    rcases H with ⟨h0,h1,h2,h3⟩
    simp [cross,h,h0,h1,h2,h3]

theorem cubic (t : ℕ) (x : V t) : (G t).degree x=3 := by
  classical
  let L : Finset (V t) := (base.neighborFinset x.2).image (fun a => (x.1,a))
  have lc : L.card=base.degree x.2 := by
    rw [card_image_of_injective _ (fun _ _ e=>congrArg Prod.snd e),card_neighborFinset_eq_degree]
  have h : (G t).neighborFinset x=L∪(cross x).toFinset := by
    ext y
    rw [mem_neighborFinset,mem_union,Option.mem_toFinset,mem_image]
    change (x.1=y.1 ∧ base.Adj x.2 y.2 ∨ cross x=some y) ↔ _
    constructor
    · rintro (⟨eq,e⟩|r)
      · exact Or.inl ⟨y.2,(base.mem_neighborFinset _ _).mpr e,Prod.ext eq rfl⟩
      · exact Or.inr r
    · rintro (⟨a,ha,eq⟩|r)
      · have ea : (x.1,a).1=y.1 := congrArg Prod.fst eq
        have eb : a=y.2 := congrArg Prod.snd eq
        exact Or.inl ⟨ea,eb ▸ (base.mem_neighborFinset _ _).mp ha⟩
      · exact Or.inr r
  have d : Disjoint L (cross x).toFinset := by
    rw [Finset.disjoint_left]
    intro y hy hc
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    exact (cross_sep (Option.mem_toFinset.mp hc)).1 rfl
  rw [← card_neighborFinset_eq_degree,h,card_union_of_disjoint d,lc,base_degree,cross_card]
  split <;> decide


def kind (a : A) : Option (Option Bool) :=
  if a.val<5 then some none else if a.val=5 then none else some (some (decide (13≤a.val)))

def cls {t : ℕ} (x : V t) : Option (Option (I t × Bool)) :=
  (kind x.2).map (fun c=>c.map (fun b=>(x.1,b)))

private theorem local_cls : ∀ a b, base.Adj a b → ∀ c d,
    kind a=some c → kind b=some d → c=d := by decide

private theorem cls_edge {t : ℕ} {a b : V t} (e : (G t).Adj a b)
    {c d : Option (I t × Bool)} (hc : cls a=some c) (hd : cls b=some d) : c=d := by
  rcases e with e|e
  · obtain ⟨i,a⟩ := a
    obtain ⟨j,b⟩ := b
    have ij : i=j := e.1
    subst j
    unfold cls at hc hd
    cases ea : kind a with
    | none => simp [ea] at hc
    | some l =>
      cases eb : kind b with
      | none => simp [eb] at hd
      | some r =>
        have H := local_cls a b e.2 l r ea eb
        subst r
        simp only [ea,eb,Option.map_some,Option.some.injEq] at hc hd
        exact hc.symm.trans hd
  · have H := cross_sep e
    unfold cls at hc hd
    have ea : kind a.2=some none := if_pos (by omega)
    have eb : kind b.2=some none := if_pos (by omega)
    simp only [ea,eb,Option.map_some,Option.map_none,Option.some.injEq] at hc hd
    exact hc.symm.trans hd

def U {t : ℕ} (c : Option (I t × Bool)) : Finset (V t) :=
  univ.filter (fun x=>cls x=some c)

theorem bulk_card (t : ℕ) : (U (t:=t) none).card=5*(t+2) := by
  let L : Finset A := univ.filter (fun a=>kind a=some none)
  have hc : L.card=5 := by decide
  have E : U (t:=t) none=((univ : Finset (I t)) ×ˢ L) := by
    ext x
    obtain ⟨i,a⟩ := x
    cases q : kind a <;> simp [U,cls,L,q]
  rw [E,card_product,card_univ,hc,Fintype.card_fin,Nat.mul_comm]

theorem branch_card {t : ℕ} (i : I t) (b : Bool) : (U (some (i,b))).card=7 := by
  let L : Finset A := univ.filter (fun a=>kind a=some (some b))
  have hc : L.card=7 := by cases b <;> decide
  have E : U (some (i,b))=(({i}:Finset (I t)) ×ˢ L) := by
    ext x
    obtain ⟨j,a⟩ := x
    cases q : kind a <;> simp [U,cls,L,q,eq_comm]
  rw [E,card_product,card_singleton,hc,one_mul]

private theorem edge_iff {t : ℕ} (e : Finset (V t)) :
    e∈MatchingTotal.edges (G t) ↔ ∃ x y,(G t).Adj x y ∧ e={x,y} := by
  constructor
  · intro he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    induction p using Sym2.inductionOn with
    | _ x y => exact ⟨x,y,(G t).mem_edgeFinset.mp hp,Sym2.toFinset_mk_eq⟩
  · rintro ⟨x,y,e,rfl⟩
    exact mem_image.mpr ⟨s(x,y),(G t).mem_edgeFinset.mpr e,Sym2.toFinset_mk_eq⟩

def EdgeCover {t : ℕ} (S : Finset (Finset (V t))) : Prop :=
  S⊆MatchingTotal.edges (G t) ∧ ∀ v, ∃ e∈S,v∈e

def bucket {t : ℕ} (S : Finset (Finset (V t))) (c : Option (I t × Bool)) :
    Finset (Finset (V t)) := S.filter (fun e => ∃ x∈e,cls x=some c)

private theorem bucket_sub {t : ℕ} (S : Finset (Finset (V t))) (c : Option (I t × Bool)) :
    bucket S c⊆S := filter_subset _ _

private theorem bucket_dis {t : ℕ} {S : Finset (Finset (V t))}
    (h : EdgeCover S) {c d : Option (I t × Bool)} (ne : c≠d) :
    Disjoint (bucket S c) (bucket S d) := by
  rw [Finset.disjoint_left]
  intro e ec ed
  obtain ⟨eS,x,hx,hxc⟩ := mem_filter.mp ec
  obtain ⟨_,y,hy,hyd⟩ := mem_filter.mp ed
  obtain ⟨a,b,ab,rfl⟩ := (edge_iff _).mp (h.1 eS)
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact ne (Option.some.inj (hxc.symm.trans hyd))
  · exact ne (cls_edge ab hxc hyd)
  · exact ne (cls_edge ab.symm hxc hyd)
  · exact ne (Option.some.inj (hxc.symm.trans hyd))

private theorem bucket_size {t : ℕ} {S : Finset (Finset (V t))}
    (h : EdgeCover S) (c : Option (I t × Bool)) :
    (U c).card ≤ 2*(bucket S c).card := by
  have sub : U c⊆(bucket S c).biUnion id := by
    intro x hx
    obtain ⟨e,he,hxe⟩ := h.2 x
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,x,hxe,(mem_filter.mp hx).2⟩,hxe⟩
  have H := card_biUnion_le_card_mul (bucket S c) id 2 (fun e he=>by
    obtain ⟨a,b,ab,rfl⟩ := (edge_iff e).mp (h.1 (bucket_sub S c he))
    exact (card_pair ab.ne).le)
  exact (card_le_card sub).trans (by simpa [Nat.mul_comm] using H)

theorem cover_lower {t : ℕ} {S : Finset (Finset (V t))} (h : EdgeCover S) :
    10*(t+2)+(t+3)/2 ≤ S.card := by
  classical
  let X := (univ : Finset (I t × Bool)).biUnion (fun c=>bucket S (some c))
  let Y := bucket S none
  have d : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro e he hf
    obtain ⟨c,_,hb⟩ := mem_biUnion.mp he
    exact Finset.disjoint_left.mp (bucket_dis h (by simp : some c≠none)) hb hf
  have cX : X.card = ∑ c : I t × Bool, (bucket S (some c)).card := by
    apply card_biUnion
    intro a ha b hb nd
    exact bucket_dis h (fun H=>nd (Option.some.inj H))
  have nX : 8*(t+2) ≤ X.card := by
    rw [cX]
    calc
      _ = ∑ _c : I t × Bool, 4 := by
        simp [Fintype.card_prod,Nat.mul_comm]
        omega
      _ ≤ _ := sum_le_sum fun c _=>by
        have K := bucket_size h (some c)
        rw [branch_card] at K
        omega
  have nY : 5*(t+2) ≤ 2*Y.card := by
    have K := bucket_size h none
    rw [bulk_card] at K
    exact K
  have sub : X∪Y⊆S := by
    apply union_subset
    · intro e he
      obtain ⟨c,_,hb⟩ := mem_biUnion.mp he
      exact bucket_sub S _ hb
    · exact bucket_sub S _
  have K := card_le_card sub
  rw [card_union_of_disjoint d] at K
  omega

theorem order_exact (t : ℕ) : Fintype.card (V t)=4*(5*(t+2)) := by
  simp [Fintype.card_prod,Nat.mul_comm]
  omega

theorem residue_exact (t : ℕ) :
    CubicResidue.Replay ((univ : Finset (V t)).val.map (fun v=>(G t).degree v)) (5*(t+2)) :=
  CubicResidue.degrees_of_cubic (G t) (cubic t) _ (order_exact t)

theorem unbounded_1142 (m : ℕ) :
    (G (2*m)).Connected ∧
    (∀ a b c,(G (2*m)).Adj a b → (G (2*m)).Adj a c → ¬(G (2*m)).Adj b c) ∧
    (∀ v,(G (2*m)).degree v=3) ∧
    CubicResidue.Replay ((univ : Finset (V (2*m))).val.map
      (fun v=>(G (2*m)).degree v)) (5*(2*m+2)) ∧
    (∀ S : Finset (Finset (V (2*m))), EdgeCover S → 2*(5*(2*m+2))+m+1 ≤ S.card) := by
  refine ⟨connected _,trianglefree _,cubic _,residue_exact _,fun S h=>?_⟩
  have H := cover_lower h
  omega


private def base_cover (evenColumn : Bool) : Finset (Finset A) :=
  {{5,12},{6,10},{7,9},{8,11},{5,19},{13,17},{14,16},{15,18},{2,3},
    {if evenColumn then 0 else 1,4}}

private theorem base_cover_card (b : Bool) : (base_cover b).card=10 := by cases b <;> decide
private theorem base_cover_edges : ∀ b e, e∈base_cover b → ∃ x y, base.Adj x y ∧ e={x,y} := by
  intro b e h
  cases b <;> simp only [base_cover,Bool.false_eq_true,if_false,if_true,mem_insert,mem_singleton] at h
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨5,12,by decide,rfl⟩
    · exact ⟨6,10,by decide,rfl⟩
    · exact ⟨7,9,by decide,rfl⟩
    · exact ⟨8,11,by decide,rfl⟩
    · exact ⟨5,19,by decide,rfl⟩
    · exact ⟨13,17,by decide,rfl⟩
    · exact ⟨14,16,by decide,rfl⟩
    · exact ⟨15,18,by decide,rfl⟩
    · exact ⟨2,3,by decide,rfl⟩
    · exact ⟨1,4,by decide,rfl⟩
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨5,12,by decide,rfl⟩
    · exact ⟨6,10,by decide,rfl⟩
    · exact ⟨7,9,by decide,rfl⟩
    · exact ⟨8,11,by decide,rfl⟩
    · exact ⟨5,19,by decide,rfl⟩
    · exact ⟨13,17,by decide,rfl⟩
    · exact ⟨14,16,by decide,rfl⟩
    · exact ⟨15,18,by decide,rfl⟩
    · exact ⟨2,3,by decide,rfl⟩
    · exact ⟨0,4,by decide,rfl⟩

private theorem base_cover_hits :
    ∀ b a, a≠(if b then (1:A) else 0) → ∃ e∈base_cover b,a∈e := by decide

private def board_cover {t : ℕ} (i : I t) : Finset (Finset (V t)) :=
  (base_cover (decide (i.val%2=0))).image (fun x=>x.image (fun a=>(i,a)))

private theorem board_cover_card {t : ℕ} (i : I t) : (board_cover i).card≤10 := by
  exact card_image_le.trans (base_cover_card _).le

private theorem board_cover_edge {t : ℕ} (i : I t) {e : Finset (V t)} (he : e∈board_cover i) :
    e∈MatchingTotal.edges (G t) := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp he
  obtain ⟨a,b,ab,rfl⟩ := base_cover_edges _ d hd
  apply (edge_iff _).mpr
  exact ⟨(i,a),(i,b),Or.inl ⟨rfl,ab⟩,by simp⟩

private theorem board_cover_hits {t : ℕ} (i : I t) (a : A)
    (h : a≠(if i.val%2=0 then (1:A) else 0)) :
    ∃ e∈board_cover i,(i,a)∈e := by
  obtain ⟨e,he,ha⟩ := base_cover_hits (decide (i.val%2=0)) a (by simpa using h)
  exact ⟨e.image (fun a=>(i,a)),mem_image.mpr ⟨e,he,rfl⟩,mem_image.mpr ⟨a,ha,rfl⟩⟩

private def evenIndices (m : ℕ) : Finset (I (2*m)) :=
  univ.filter (fun i=>i.val%2=0)

private theorem even_count (m : ℕ) : (evenIndices m).card=m+1 := by
  let f (a : Fin (m+1)) : I (2*m) := ⟨2*a.val, by omega⟩
  have inj : Function.Injective f := by
    intro a b e
    apply Fin.ext
    have H := congrArg Fin.val e
    change 2*a.val=2*b.val at H
    omega
  have E : evenIndices m=(univ : Finset (Fin (m+1))).image f := by
    ext x
    constructor
    · intro h
      have hh := (mem_filter.mp h).2
      let a : Fin (m+1) := ⟨x.val/2, by omega⟩
      exact mem_image.mpr ⟨a,mem_univ _,Fin.ext (by change 2*(x.val/2)=x.val; omega)⟩
    · rintro hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change 2*a.val%2=0
      omega
  rw [E,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

private theorem odd_from_even {m : ℕ} (j : I (2*m)) (h : j.val%2≠0) :
    ∃ i∈evenIndices m, rot (2*m) i=j := by
  let i : I (2*m) := ⟨j.val-1, by omega⟩
  refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · change (j.val-1)%2=0
    omega
  · apply Fin.ext
    rw [finRotate_apply,Fin.val_add_one_of_lt]
    · change j.val-1+1=j.val
      omega
    · change j.val-1<2*m+1
      omega

private def cross_pair {t : ℕ} (i : I t) : Finset (V t) :=
  {(i,1),(rot t i,0)}

private theorem cross_pair_edge {t : ℕ} (i : I t) :
    cross_pair i∈MatchingTotal.edges (G t) := by
  apply (edge_iff _).mpr
  exact ⟨(i,1),(rot t i,0),Or.inr (by simp [cross]),rfl⟩

theorem cover_upper (m : ℕ) :
    ∃ S : Finset (Finset (V (2*m))), EdgeCover S ∧ S.card≤2*(5*(2*m+2))+m+1 := by
  classical
  let B := (univ : Finset (I (2*m))).biUnion board_cover
  let C := (evenIndices m).image cross_pair
  have bc : B.card≤(2*m+2)*10 := by
    have H := card_biUnion_le_card_mul (univ : Finset (I (2*m))) board_cover 10
      (fun i _=>board_cover_card i)
    simpa only [card_univ,Fintype.card_fin] using H
  have cc : C.card≤m+1 := card_image_le.trans (even_count m).le
  have uc := card_union_le B C
  refine ⟨B∪C,⟨?_,?_⟩,by omega⟩
  · intro e he
    rcases mem_union.mp he with hb|hc
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hb
      exact board_cover_edge i hi
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hc
      exact cross_pair_edge i
  · rintro ⟨i,a⟩
    by_cases h : a=(if i.val%2=0 then (1:A) else 0)
    · by_cases hi : i.val%2=0
      · have e : a=1 := by simpa [hi] using h
        refine ⟨cross_pair i,mem_union_right _ (mem_image_of_mem _
          (mem_filter.mpr ⟨mem_univ _,hi⟩)),?_⟩
        rw [e]
        exact mem_insert_self _ _
      · have e : a=0 := by simpa [hi] using h
        obtain ⟨j,hj,H⟩ := odd_from_even i hi
        refine ⟨cross_pair j,mem_union_right _ (mem_image_of_mem _ hj),?_⟩
        rw [e,← H]
        exact mem_insert_of_mem (mem_singleton_self _)
    · obtain ⟨e,he,ha⟩ := board_cover_hits i a h
      exact ⟨e,mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,he⟩),ha⟩

theorem edge_cover_exact (m : ℕ) :
    ∃ S : Finset (Finset (V (2*m))), EdgeCover S ∧ S.card = 2*(5*(2*m+2))+m+1 := by
  obtain ⟨S,hS,le⟩ := cover_upper m
  have ge := (unbounded_1142 m).2.2.2.2 S hS
  exact ⟨S,hS,le_antisymm le ge⟩

#print axioms unbounded_1142
#print axioms edge_cover_exact
end CubicCoverRing
