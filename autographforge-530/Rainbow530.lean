import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-! A maximum cut in a loopless subcubic multigraph. Edges are indexed, so
multiple edges are retained in the degree and monochromatic incidence counts. -/
namespace RainbowCut
open Finset
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
def incident (a b : E → V) (x : V) := univ.filter fun e => a e=x ∨ b e=x
def internal (a b : E → V) (c : V → Bool) (x : V) :=
  (incident a b x).filter fun e => c (a e)=c (b e)

theorem defective (a b : E → V) (hne : ∀ e, a e≠b e)
    (hdeg : ∀ x, (incident a b x).card ≤ 3) :
    ∃ c : V → Bool, ∀ x, (internal a b c x).card ≤ 1 := by
  classical
  let cost (c : V → Bool) := ∑ e, if c (a e)=c (b e) then 1 else 0
  obtain ⟨c,_,hc⟩ := exists_min_image (univ : Finset (V → Bool)) cost univ_nonempty
  refine ⟨c,?_⟩
  intro x
  let flip (u : V) := if u=x then !(c u) else c u
  let good := (incident a b x).filter fun e => c (a e)≠c (b e)
  have change_cost : cost c + good.card = cost flip + (internal a b c x).card := by
    have hg : good.card = ∑ e, if (a e=x ∨ b e=x) ∧ c (a e)≠c (b e) then 1 else 0 := by
      simp [good,incident,filter_filter]
    have hb : (internal a b c x).card = ∑ e, if (a e=x ∨ b e=x) ∧ c (a e)=c (b e) then 1 else 0 := by
      simp [internal,incident,filter_filter]
    rw [hg,hb]
    dsimp only [cost]
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    have he := hne e
    by_cases h : a e=x <;> by_cases j : b e=x <;> simp [flip,h,j] at *
    all_goals cases ca : c (a e) <;> cases cb : c (b e) <;> cases cx : c x <;> simp_all
  have bound := hc flip (mem_univ _)
  have split : (internal a b c x).card + good.card = (incident a b x).card :=
    card_filter_add_card_filter_not ..
  have := hdeg x
  omega

end RainbowCut

/-! Gluing local three-edge colourings of stars, when at most one edge
per star belongs to another selected star. -/
namespace RainbowGlue
open Finset
variable {V : Type*} [DecidableEq V]
def Shared (J : V → Finset V) (U : Finset V) (x z : V) : Prop :=
  ∃ y∈U, y≠x ∧ z∈J y

open scoped Classical in
theorem glue (J : V → Finset V) (U : Finset V)
    (h3 : ∀ x∈U, (J x).card=3)
    (hshare : ∀ x∈U, ((J x).filter (Shared J U x)).card ≤ 1) :
    ∃ c : V → Fin 3, ∀ x∈U, ∀ i, ∃ z∈J x, c z=i := by
  classical
  have localColor (x : U) : ∃ f : ↥(J x.val) ≃ Fin 3,
      ∀ z : ↥(J x.val), Shared J U x z → f z=0 := by
    let e : ↥(J x.val) ≃ Fin 3 := Fintype.equivFinOfCardEq (by simpa using h3 x x.2)
    by_cases h : ∃ z : ↥(J x.val), Shared J U x z
    · obtain ⟨z,hz⟩ := h
      refine ⟨e.trans (Equiv.swap (e z) 0),?_⟩
      intro w hw
      have he : w.val=z.val := card_le_one.mp (hshare x x.2) _
        (mem_filter.mpr ⟨w.2,hw⟩) _ (mem_filter.mpr ⟨z.2,hz⟩)
      have := Subtype.ext he
      subst w
      simp
    · exact ⟨e,fun z hz => False.elim (h ⟨z,hz⟩)⟩
  choose f hf using localColor
  let c (z : V) : Fin 3 := if h : ∃ x : U, z∈J x.val then f h.choose ⟨z,h.choose_spec⟩ else 0
  refine ⟨c,?_⟩
  intro x hx i
  let u : U := ⟨x,hx⟩
  let z := (f u).symm i
  refine ⟨z.val,z.2,?_⟩
  have h : ∃ y : U, z.val∈J y.val := ⟨u,z.2⟩
  dsimp only [c]
  rw [dif_pos h]
  by_cases he : h.choose=u
  ·
    have H (y : U) (hy : z.val∈J y.val) (eq : y=u) : f y ⟨z.val,hy⟩=i := by
      subst y; exact (f u).apply_symm_apply _
    exact H _ _ he
  · have hd : h.choose.val ≠ u.val := fun eq => he (Subtype.ext eq)
    have h₁ := hf h.choose ⟨z.val,h.choose_spec⟩ ⟨u,u.2,Ne.symm hd,z.2⟩
    have h₂ := hf u z ⟨h.choose,h.choose.2,hd,h.choose_spec⟩
    exact h₁.trans (h₂.symm.trans ((f u).apply_symm_apply i))
end RainbowGlue

/-! The GraphCalc *single-colour* 3-rainbow domination number of a subcubic
graph is at most its double Roman domination number (normalized row 530). -/
namespace RainbowRoman
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def DoubleRoman (f : V → ℕ) : Prop :=
  (∀ v, f v ≤ 3) ∧
  (∀ v, f v=0 → (∃ w, G.Adj v w ∧ f w=3) ∨
    ∃ x y, x≠y ∧ G.Adj v x ∧ G.Adj v y ∧ f x=2 ∧ f y=2) ∧
  ∀ v, f v=1 → ∃ w, G.Adj v w ∧ 2≤f w

def Rainbow (r : V → Option (Fin 3)) : Prop :=
  ∀ v, r v=none → ∀ i, ∃ w, G.Adj v w ∧ r w=some i

def weight (r : V → Option (Fin 3)) := (univ.filter fun v => r v≠none).card

omit [Fintype V] [DecidableEq V] in
private theorem load_budget (S : Finset V) (w : V → ℕ) (h : ∀ x∈S, w x ≤ 3) :
    ∑ x ∈ S, w x ≤ 2*S.card + (S.filter fun x => w x=3).card := by
  calc _ ≤ ∑ x ∈ S, (2 + if w x=3 then 1 else 0) := by
          apply sum_le_sum; intro x hx; have := h x hx; split <;> omega
       _ = _ := by simp [sum_add_distrib,Nat.mul_comm]

omit [Fintype V] in
private theorem incidence_sum {E : Type*} [Fintype E] (a b : E → V)
    (hne : ∀ e, a e≠b e) (S : Finset V) (ha : ∀ e, a e∈S) (hb : ∀ e, b e∈S) :
    ∑ x ∈ S, (RainbowCut.incident a b x).card = 2*Fintype.card E := by
  classical
  have split (x : V) : (RainbowCut.incident a b x).card =
      (univ.filter fun e => a e=x).card + (univ.filter fun e => b e=x).card := by
    have hu : RainbowCut.incident a b x = (univ.filter fun e => a e=x) ∪
        (univ.filter fun e => b e=x) := by ext; simp [RainbowCut.incident]
    rw [hu,card_union_of_disjoint]
    apply disjoint_left.mpr
    intro e ha hb; exact hne e ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  simp_rw [split]
  rw [sum_add_distrib,sum_card_fiberwise_eq_card_filter,sum_card_fiberwise_eq_card_filter]
  simp [ha,hb,two_mul]

omit [Fintype V] [DecidableEq V] in
private theorem larger_side (S : Finset V) (c : V → Bool) :
    ∃ side : Bool, S.card ≤ 2*(S.filter fun x => c x=side).card := by
  let a := (S.filter fun x => c x=false).card
  let b := (S.filter fun x => c x=true).card
  have h : a+b=S.card := by
    have he := card_filter_add_card_filter_not (s:=S) (p:=fun x => c x=false)
    simpa [a,b] using he
  by_cases hab : a≤b
  · exact ⟨true,by change _ ≤ 2*b; omega⟩
  · exact ⟨false,by change _ ≤ 2*a; omega⟩

theorem transform (hdeg : ∀ x, G.degree x ≤ 3) (f : V → ℕ) (hf : DoubleRoman G f) :
    ∃ r : V → Option (Fin 3), Rainbow G r ∧ weight r ≤ ∑ x, f x := by
  classical
  let L (n : ℕ) := univ.filter fun x => f x=n
  let Big (z : V) := ∃ x, G.Adj z x ∧ f x=3
  let A := (L 0).filter Big
  let B := (L 0).filter fun z => ¬Big z
  have split0 : A.card+B.card=(L 0).card := card_filter_add_card_filter_not ..
  have triple (z : A) : ∃ x, G.Adj z.val x ∧ f x=3 := (mem_filter.mp z.2).2
  choose t ht h3 using triple
  have pair (z : B) : ∃ x y, x≠y ∧ G.Adj z.val x ∧ G.Adj z.val y ∧ f x=2 ∧ f y=2 := by
    obtain ⟨hz,hn⟩ := mem_filter.mp z.2
    exact (hf.2.1 z ((mem_filter.mp hz).2)).resolve_left hn
  choose a b hab ha hb h2a h2b using pair
  let ta (x : V) := univ.filter (fun z : A => t z=x)
  let tb := RainbowCut.incident a b
  let J (x : V) : Finset V := if f x=3 then (ta x).map ⟨Subtype.val,Subtype.val_injective⟩
    else if f x=2 then (tb x).map ⟨Subtype.val,Subtype.val_injective⟩ else ∅
  have memJ3 {x z : V} (hx : f x=3) : z∈J x ↔ ∃ h : z∈A, t ⟨z,h⟩=x := by
    simp only [J,hx,if_true,ta,mem_map,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨v,hv,rfl⟩; exact ⟨v.2,hv⟩
    · rintro ⟨h,hv⟩; exact ⟨⟨z,h⟩,hv,rfl⟩
  have memJ2 {x z : V} (hx : f x=2) : z∈J x ↔ ∃ h : z∈B, a ⟨z,h⟩=x ∨ b ⟨z,h⟩=x := by
    simp only [J,hx,show ¬(2:ℕ)=3 by decide,if_false,if_true,tb,
      RainbowCut.incident,mem_map,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨v,hv,rfl⟩; exact ⟨v.2,hv⟩
    · rintro ⟨h,hv⟩; exact ⟨⟨z,h⟩,hv,rfl⟩
  have owns {x z : V} (hz : z∈J x) : G.Adj x z ∧ f z=0 := by
    by_cases h : f x=3
    · obtain ⟨hz,hx⟩ := (memJ3 h).mp hz
      exact ⟨hx ▸ (ht ⟨z,hz⟩).symm,(mem_filter.mp (mem_filter.mp hz).1).2⟩
    by_cases h' : f x=2
    · obtain ⟨hz,he⟩ := (memJ2 h').mp hz
      refine ⟨?_,(mem_filter.mp (mem_filter.mp hz).1).2⟩
      rcases he with he|he
      · exact he ▸ (ha ⟨z,hz⟩).symm
      · exact he ▸ (hb ⟨z,hz⟩).symm
    · simp [J,h,h'] at hz
  have jbound (x : V) : (J x).card ≤ 3 :=
    (card_le_card (show J x ⊆ G.neighborFinset x from
      fun _ hz => (G.mem_neighborFinset _ _).mpr (owns hz).1)).trans (hdeg x)
  have ta3 (x : V) (h : f x=3) : (J x).card=(ta x).card := by simp [J,h]
  have tb2 (x : V) (h : f x=2) : (J x).card=(tb x).card := by simp [J,h]
  have tbBound (x : V) : (tb x).card ≤ 3 := by
    by_cases h : f x=2
    · exact (tb2 x h) ▸ jbound x
    · have hnil : tb x=∅ := by
        ext z; simp only [tb,RainbowCut.incident,mem_filter,mem_univ,true_and,Finset.notMem_empty,iff_false]
        rintro (he|he)
        · exact h (he ▸ h2a z)
        · exact h (he ▸ h2b z)
      simp [hnil]
  obtain ⟨c,hc⟩ := RainbowCut.defective a b hab tbBound
  let C3 := (L 3).filter fun x => (J x).card=3
  let C2 := (L 2).filter fun x => (J x).card=3
  obtain ⟨side,hs⟩ := larger_side C2 c
  let U2 := C2.filter fun x => c x=side
  let U := C3 ∪ U2
  have uu {x : V} (hx : x∈U) : (f x=3 ∧ (J x).card=3) ∨ (f x=2 ∧ (J x).card=3 ∧ c x=side) := by
    rcases mem_union.mp hx with h|h
    · obtain ⟨hl,hd⟩ := mem_filter.mp h
      exact Or.inl ⟨(mem_filter.mp hl).2,hd⟩
    · obtain ⟨hh,hc⟩ := mem_filter.mp h
      obtain ⟨hl,hd⟩ := mem_filter.mp hh
      exact Or.inr ⟨(mem_filter.mp hl).2,hd,hc⟩
  have contraAB {z : V} (hA : z∈A) (hB : z∈B) : False := (mem_filter.mp hB).2 (mem_filter.mp hA).2
  have share (x : V) (hx : x∈U) : ((J x).filter (RainbowGlue.Shared J U x)).card ≤ 1 := by
    rcases uu hx with ⟨hx3,_⟩|⟨hx2,_,hxs⟩
    · have hnil : (J x).filter (RainbowGlue.Shared J U x)=∅ := by
        ext z
        simp only [mem_filter,Finset.notMem_empty,iff_false]
        rintro ⟨hz,y,hy,hyx,hzy⟩
        obtain ⟨hzA,he⟩ := (memJ3 hx3).mp hz
        rcases uu hy with ⟨hy3,_⟩|⟨hy2,_,_⟩
        · obtain ⟨_,he'⟩ := (memJ3 hy3).mp hzy
          exact hyx (he'.symm.trans he)
        · exact contraAB hzA ((memJ2 hy2).mp hzy).choose
      simp [hnil]
    · let em : B ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
      have hsub : (J x).filter (RainbowGlue.Shared J U x) ⊆ (RainbowCut.internal a b c x).map em := by
        intro z hz
        obtain ⟨hj,y,hy,hyx,hzy⟩ := mem_filter.mp hz
        obtain ⟨hzB,he⟩ := (memJ2 hx2).mp hj
        refine mem_map.mpr ⟨⟨z,hzB⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,?_⟩,rfl⟩
        rcases uu hy with ⟨hy3,_⟩|⟨hy2,_,hys⟩
        · exact False.elim (contraAB ((memJ3 hy3).mp hzy).choose hzB)
        · obtain ⟨_,hey⟩ := (memJ2 hy2).mp hzy
          rcases he with he|he <;> rcases hey with hey|hey <;> grind
      exact (card_le_card hsub).trans ((card_map ..).le.trans (hc x))
  obtain ⟨color,hcolor⟩ := RainbowGlue.glue J U (fun x hx => (uu hx).elim And.right (fun h => h.2.1)) share
  let r (z : V) : Option (Fin 3) := if z∈U then none else some (color z)
  have rainbow : Rainbow G r := by
    intro x hr i
    have hu : x∈U := by by_contra hn; simp [r,hn] at hr
    obtain ⟨z,hz,he⟩ := hcolor x hu i
    have ⟨hadj,hzero⟩ := owns hz
    have hnot : z∉U := by intro hm; rcases uu hm with hh|hh <;> omega
    exact ⟨z,hadj,by simp [r,hnot,he]⟩
  refine ⟨r,rainbow,?_⟩
  have wa : weight r + U.card = Fintype.card V := by
    have he : univ.filter (fun z => r z≠none) = univ \ U := by
      ext z; by_cases h : z∈U <;> simp [h,r]
    rw [weight,he,card_sdiff_add_card_eq_card (subset_univ _),card_univ]
  have ud : Disjoint C3 U2 := by
    apply disjoint_left.mpr
    intro x hx hy
    have h1 := (mem_filter.mp (mem_filter.mp hx).1).2
    have h2 := (mem_filter.mp (mem_filter.mp (mem_filter.mp hy).1).1).2
    omega
  have uc : U.card=C3.card+U2.card := card_union_of_disjoint ud
  have ag : A.card ≤ 2*(L 3).card+C3.card := by
    have hal (x : V) (hx : x∈L 3) : (J x).card=(ta x).card := ta3 x (mem_filter.mp hx).2
    have he : ∑ x ∈ L 3,(J x).card = A.card := by
      rw [sum_congr rfl hal]
      change ∑ x∈L 3, (univ.filter fun z:A => t z=x).card = _
      rw [sum_card_fiberwise_eq_card_filter]
      simp [L,h3]
    rw [← he]; exact load_budget (L 3) _ (fun x _ => jbound x)
  have bg : 2*B.card ≤ 2*(L 2).card+C2.card := by
    have hal (x : V) (hx : x∈L 2) : (J x).card=(tb x).card := tb2 x (mem_filter.mp hx).2
    have he : ∑ x ∈ L 2,(J x).card = 2*B.card := by
      rw [sum_congr rfl hal]
      simpa only [Fintype.card_coe] using incidence_sum a b hab (L 2)
        (fun z => mem_filter.mpr ⟨mem_univ _,h2a z⟩) (fun z => mem_filter.mpr ⟨mem_univ _,h2b z⟩)
    rw [← he]; exact load_budget (L 2) _ (fun x _ => jbound x)
  have layer (n : ℕ) : (L n).card = ∑ x, if f x=n then 1 else 0 := by simp [L]
  have val (x : V) : f x = 0 ∨ f x=1 ∨ f x=2 ∨ f x=3 := by have := hf.1 x; omega
  have pop : Fintype.card V = (L 0).card+(L 1).card+(L 2).card+(L 3).card := by
    rw [layer,layer,layer,layer,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    calc _ = ∑ _x : V, 1 := by simp
         _ = _ := by
           apply sum_congr rfl; intro x _; rcases val x with h|h|h|h <;> simp [h]
  have wt : (∑ x, f x) = (L 1).card+2*(L 2).card+3*(L 3).card := by
    rw [layer,layer,layer,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl; intro x _; rcases val x with h|h|h|h <;> simp [h]
  change C2.card≤2*U2.card at hs
  omega

noncomputable def rainbowNumber := sInf {n | ∃ r : V → Option (Fin 3), Rainbow G r ∧ weight r=n}
noncomputable def doubleNumber := sInf {n | ∃ f : V → ℕ, DoubleRoman G f ∧ (∑ x, f x)=n}

theorem normalized_530 (hdeg : ∀ x, G.degree x ≤ 3) : rainbowNumber G ≤ doubleNumber G := by
  let top (_ : V) := 3
  have htop : DoubleRoman G top := by simp [DoubleRoman,top]
  obtain ⟨f,hf,hw⟩ := Nat.sInf_mem (s:={n | ∃ f : V → ℕ, DoubleRoman G f ∧ (∑ x, f x)=n})
    ⟨_,top,htop,rfl⟩
  obtain ⟨r,hr,hcost⟩ := transform G hdeg f hf
  exact (Nat.sInf_le (s:={n | ∃ r : V → Option (Fin 3), Rainbow G r ∧ weight r=n}) ⟨r,hr,rfl⟩).trans
    (hcost.trans hw.le)

#print axioms transform
#print axioms normalized_530
end RainbowRoman
