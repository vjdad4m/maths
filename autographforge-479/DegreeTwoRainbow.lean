import DegreeTwoMatching
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Transform any k-rainbow labeling, k≥3, into a restrained dominating
set of no greater weight when the graph has maximum degree two. -/
namespace DegreeTwoRainbow
open Finset SimpleGraph DegreeTwoMatching
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def Rainbow {k : ℕ} (f : V → Finset (Fin k)) : Prop :=
  ∀ v, f v=∅ → ∀ i : Fin k, ∃ u,G.Adj v u ∧ i∈f u

def Restrained (D : Finset V) : Prop :=
  ∀ v∉D, (∃ u∈D,G.Adj v u) ∧ (∃ w∉D,G.Adj v w)

theorem repair {k : ℕ} (hk : 3≤k) (deg : ∀u,G.degree u≤2)
    {f : V→Finset (Fin k)} (hf : Rainbow G f) :
    ∃ D : Finset V, Restrained G D ∧ D.card≤∑ u,(f u).card := by
  classical
  let P := (univ : Finset V).filter fun v=>f v≠∅
  let A := (univ : Finset V).filter fun v=> f v=∅ ∧ ∀ x,G.Adj v x→f x≠∅
  have pm (v : V) : v∈P ↔ f v≠∅ := by simp [P]
  have am (v : V) : v∈A ↔ f v=∅ ∧ ∀ x,G.Adj v x→f x≠∅ := by simp [A]
  have big (v : V) (blank : f v=∅) : ∃ u,G.Adj v u ∧ 2≤(f u).card := by
    by_contra! h
    let N := G.neighborFinset v
    have eq : N.biUnion f=univ := by
      apply eq_univ_of_forall
      intro i
      obtain ⟨u,e,c⟩ := hf v blank i
      exact mem_biUnion.mpr ⟨u,(G.mem_neighborFinset _ _).mpr e,c⟩
    have bd : (N.biUnion f).card≤2 := by
      have n : N.card≤2 := (card_neighborFinset_eq_degree _ _).le.trans (deg v)
      have bound := card_biUnion_le_card_mul N f 1
        (fun u hu=>by exact Nat.le_of_lt_succ (h u ((G.mem_neighborFinset _ _).mp hu)))
      exact bound.trans (by simpa using n)
    rw [eq,card_univ,Fintype.card_fin] at bd
    omega
  choose own adjOwn large using fun a : A => big a.val ((am a.val).mp a.prop).1
  let J (u : V) : Finset A := univ.filter (fun a=> own a=u)
  have jm (u : V) (a : A) : a∈J u ↔ own a=u := by simp [J]
  have Jsub (u : V) : (J u).image Subtype.val ⊆ G.neighborFinset u := by
    intro w hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    exact (G.mem_neighborFinset _ _).mpr (((jm u a).mp ha) ▸ (adjOwn a).symm)
  have eqCard (u : V) : ((J u).image Subtype.val).card=(J u).card :=
    card_image_of_injective _ Subtype.val_injective
  have jc (u : V) : (J u).card≤2 := by
    have d := card_le_card (Jsub u)
    rw [eqCard,card_neighborFinset_eq_degree] at d
    exact d.trans (deg u)
  let R := (univ : Finset V).filter (fun u=>(f u).card=2 ∧ (J u).card=2)
  have rm (u : V) : u∈R ↔ (f u).card=2 ∧ (J u).card=2 := by simp [R]
  have rpositive (u : V) (hr : u∈R) : f u≠∅ := by
    have q := ((rm u).mp hr).1
    intro e
    rw [e,card_empty] at q
    omega
  have neighbors (u : V) (hr : u∈R) (v : V) (e : G.Adj u v) :
      ∃ a : A, a.val=v ∧ own a=u := by
    have eq : (J u).image Subtype.val=G.neighborFinset u := by
      apply eq_of_subset_of_card_le (Jsub u)
      rw [eqCard,((rm u).mp hr).2,card_neighborFinset_eq_degree]
      exact deg u
    have m : v∈(J u).image Subtype.val := eq ▸ (G.mem_neighborFinset _ _).mpr e
    obtain ⟨a,ha,av⟩ := mem_image.mp m
    exact ⟨a,av,(jm u a).mp ha⟩
  have witness (u : R) : ∃ a : A,a∈J u.val :=
    card_pos.mp (by rw [((rm _).mp u.prop).2]; decide)
  choose chosen chosenJ using witness
  let skip (a : A) : Prop := ∃ h : own a∈R,chosen ⟨own a,h⟩=a
  let F : Finset A := univ.filter (fun a=>¬skip a)
  let D := (P\R) ∪ F.image Subtype.val
  have fillMem (a : A) : a.val∈F.image Subtype.val ↔ a∈F := by
    constructor
    · intro h
      obtain ⟨b,hb,eq⟩ := mem_image.mp h
      exact (Subtype.ext eq : b=a) ▸ hb
    · exact mem_image_of_mem _
  have fm (a : A) : a∈F ↔ ¬skip a := by simp [F]
  have outsideR (u : V) (hr : u∈R) : u∉D := by
    intro h
    rcases mem_union.mp h with c|c
    · exact (mem_sdiff.mp c).2 hr
    · obtain ⟨a,_,rfl⟩ := mem_image.mp c
      exact rpositive a.val hr (((am a.val).mp a.prop).1)
  have kept (u : V) (p : f u≠∅) (r : u∉R) : u∈D :=
    mem_union_left _ (mem_sdiff.mpr ⟨(pm _).mpr p,r⟩)
  have original_blank_out (v : V) (p : f v=∅) (a : v∉A) : v∉D := by
    intro h
    rcases mem_union.mp h with h|h
    · exact ((pm v).mp (mem_sdiff.mp h).1) p
    · obtain ⟨b,_,rfl⟩ := mem_image.mp h
      exact a b.prop
  have good : Restrained G D := by
    intro v hv
    by_cases v0 : f v=∅
    · by_cases av : v∈A
      · let a : A := ⟨v,av⟩
        have nF : a∉F := fun m=>hv (mem_union_right _ ((fillMem a).mpr m))
        have sk : skip a := by
          by_contra hn
          exact nF ((fm a).mpr hn)
        obtain ⟨hr,e⟩ := sk
        let r := own a
        have e0 : G.Adj v r := adjOwn a
        have q : (f r).card< (univ : Finset (Fin k)).card := by
          rw [((rm _).mp hr).1,card_univ,Fintype.card_fin]
          omega
        obtain ⟨i,_,i0⟩ := exists_mem_notMem_of_card_lt_card q
        obtain ⟨u,uV,iu⟩ := hf v v0 i
        have ne : u≠r := fun h=>i0 (h ▸ iu)
        have uR : u∉R := by
          intro hu
          obtain ⟨b,eq,hb⟩ := neighbors u hu v uV.symm
          have ba : b=a := Subtype.ext eq
          exact ne ((ba ▸ hb).symm)
        exact ⟨⟨u,kept u (fun h=>by rw [h] at iu; exact notMem_empty _ iu) uR,uV⟩,
          ⟨r,outsideR r hr,e0⟩⟩
      · have w0 : ∃ w,G.Adj v w ∧ f w=∅ := by
          by_contra! h
          exact av ((am v).mpr ⟨v0,fun x e=>(h x e).ne_empty⟩)
        obtain ⟨w,e,w0⟩ := w0
        have wA : w∉A := fun h=>((am w).mp h).2 v e.symm v0
        let i : Fin k := ⟨0,by omega⟩
        obtain ⟨u,ee,ii⟩ := hf v v0 i
        have uR : u∉R := by
          intro r
          obtain ⟨a,eq,_⟩ := neighbors u r v ee.symm
          exact av (eq ▸ a.prop)
        exact ⟨⟨u,kept u (fun h=>by rw [h] at ii; exact notMem_empty _ ii) uR,ee⟩,
          ⟨w,original_blank_out w w0 wA,e⟩⟩
    · have Rv : v∈R := by by_contra h; exact hv (kept v v0 h)
      let r : R := ⟨v,Rv⟩
      let a := chosen r
      have ownA : own a=v := (jm v a).mp (chosenJ r)
      have skipA : skip a := by
        refine ⟨ownA.symm ▸ Rv,?_⟩
        have eq : (⟨own a,ownA.symm ▸ Rv⟩ : R)=r := Subtype.ext ownA
        exact congrArg chosen eq
      have aD : a.val∉D := by
        intro h
        rcases mem_union.mp h with h|h
        · exact ((pm _).mp (mem_sdiff.mp h).1) (((am _).mp a.prop).1)
        · exact (fm a).mp ((fillMem a).mp h) skipA
      have cc : ((J v).erase a).Nonempty := by
        apply card_pos.mp
        rw [card_erase_of_mem (chosenJ r),((rm v).mp Rv).2]
        decide
      obtain ⟨b,bm⟩ := cc
      have ba := (mem_erase.mp bm).1
      have ownB : own b=v := (jm v b).mp (mem_erase.mp bm).2
      have bF : b∈F := (fm b).mpr (by
        rintro ⟨h,eq⟩
        have e : (⟨own b,h⟩ : R)=r := Subtype.ext ownB
        exact ba (eq.symm.trans (congrArg chosen e)))
      have eB : G.Adj v b.val := ownB ▸ (adjOwn b).symm
      have eA : G.Adj v a.val := ownA ▸ (adjOwn a).symm
      exact ⟨⟨b.val,mem_union_right _ ((fillMem b).mpr bF),eB⟩,⟨a.val,aD,eA⟩⟩
  have fiber_bound (u : V) : (F.filter (fun a=>own a=u)).card≤(f u).card-1 := by
    let K := F.filter (fun a=>own a=u)
    have sub : K⊆J u := fun a ha=>(jm u a).mpr (mem_filter.mp ha).2
    have B := card_le_card sub
    by_cases hr : u∈R
    · let r : R := ⟨u,hr⟩
      have nok : chosen r∉K := by
        intro hm
        have ownE := (mem_filter.mp hm).2
        apply (fm (chosen r)).mp (mem_filter.mp hm).1
        refine ⟨ownE.symm ▸ hr,?_⟩
        have e : (⟨own (chosen r),ownE.symm ▸ hr⟩ : R)=r := Subtype.ext ownE
        exact congrArg chosen e
      have little : K⊆(J u).erase (chosen r) := 
        fun a ha=>mem_erase.mpr ⟨fun h=>nok (h ▸ ha),sub ha⟩
      have cc := card_le_card little
      rw [card_erase_of_mem (chosenJ r),((rm u).mp hr).2] at cc
      change K.card≤(f u).card-1
      rw [((rm u).mp hr).1]
      exact cc
    · by_cases h : (J u).Nonempty
      · obtain ⟨a,ha⟩ := h
        have ha' := (jm u a).mp ha
        have l : 2≤(f u).card := ha' ▸ large a
        have n := jc u
        have E : ¬((f u).card=2 ∧ (J u).card=2) := fun h=>(hr ((rm u).mpr h))
        change K.card≤(f u).card-1
        omega
      · have e := not_nonempty_iff_eq_empty.mp h
        rw [e,card_empty] at B
        change K.card≤(f u).card-1
        omega
  have sum_fiber : F.card = ∑ u : V,(F.filter (fun a=>own a=u)).card := by
    simpa using (sum_card_fiberwise_eq_card_filter F (univ : Finset V) own).symm
  have total : P.card + (∑ u : V,((f u).card-1)) = ∑ u : V,(f u).card := by
    rw [card_eq_sum_ones,show P=univ.filter (fun v=>f v≠∅) from rfl,sum_filter]
    rw [←sum_add_distrib (s:=(univ : Finset V))
      (f:=fun a : V=>if f a≠∅ then (1:ℕ) else 0)
      (g:=fun a : V=>(f a).card-1)]
    apply sum_congr rfl
    intro u _
    by_cases e : f u=∅
    · simp [e]
    · have p : 0<(f u).card := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
      simp [e]
      omega
  have b1 : (P\R).card≤P.card := card_le_card sdiff_subset
  have b2 : (F.image Subtype.val).card≤F.card := card_image_le
  have b3 : D.card≤ (P\R).card+(F.image Subtype.val).card := card_union_le _ _
  have b4 : F.card≤∑ u : V,((f u).card-1) := by
    rw [sum_fiber]
    exact sum_le_sum (s:=(univ : Finset V)) fun u _=>fiber_bound u
  exact ⟨D,good,by omega⟩

noncomputable def restrainedNumber : ℕ := sInf {n | ∃ D : Finset V,D.card=n ∧ Restrained G D}
noncomputable def rainbowNumber (k : ℕ) : ℕ :=
  sInf {n | ∃ f : V→Finset (Fin k),(∑ u,(f u).card)=n ∧ Rainbow G f}

theorem rainbow_ge_restrained {k : ℕ} (hk : 3≤k) (deg : ∀u,G.degree u≤2) :
    restrainedNumber G≤ rainbowNumber G k := by
  classical
  let A : Set ℕ := {n | ∃ f : V→Finset (Fin k),(∑ u,(f u).card)=n ∧ Rainbow G f}
  let j : Fin k := ⟨0,by omega⟩
  let W : V→Finset (Fin k) := fun _=>{j}
  have hw : Rainbow G W := by intro v h; exact False.elim (singleton_ne_empty _ h)
  obtain ⟨f,hf,hr⟩ := Nat.sInf_mem (s:=A) ⟨_,W,rfl,hw⟩
  obtain ⟨D,hD,c⟩ := repair G hk deg hr
  change _=rainbowNumber G k at hf
  exact (Nat.sInf_le (s:={n | ∃ D : Finset V,D.card=n ∧ Restrained G D}) ⟨D,rfl,hD⟩).trans (hf ▸ c)

theorem normalized_479 (tri : TriangleFree G) (claw : ClawFree G) :
    restrainedNumber G≤rainbowNumber G 3 :=
  rainbow_ge_restrained G (by decide) (degree_le_two G tri claw)

#print axioms repair
#print axioms rainbow_ge_restrained
#print axioms normalized_479
end DegreeTwoRainbow
