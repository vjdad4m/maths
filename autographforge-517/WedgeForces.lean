import ChordalForces
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Wedge together arbitrarily many copies of the ten-vertex chordal
Eulerian forcing counterexample at vertex 1, which never has to force. -/
namespace WedgeForces
open Finset SimpleGraph
abbrev A := ChordalForces.V
abbrev P := {v : A // v≠1}
abbrev V (t : ℕ) := Unit ⊕ Fin t × P
abbrev base := ChordalForces.G
def hub {t : ℕ} : V t := .inl ()
def node {t : ℕ} (i : Fin t) (v : P) : V t := .inr (i,v)
def key {t : ℕ} (i : Fin t) (v : A) : V t :=
  if h : v=1 then hub else node i ⟨v,h⟩

@[simp] theorem key_hub {t : ℕ} (i : Fin t) : key i 1=hub := by simp [key]
@[simp] theorem key_private {t : ℕ} (i : Fin t) (v : P) : key i v.val=node i v := by
  simp [key,v.property]

theorem key_inj {t : ℕ} (i : Fin t) : Function.Injective (key i) := by
  intro a b e
  by_cases ha : a=1 <;> by_cases hb : b=1 <;> simp [key,hub,node,ha,hb] at e ⊢
  exact e

def E {t : ℕ} : V t → V t → Prop
  | .inl _,.inl _ => False
  | .inl _,.inr (_,x) => base.Adj 1 x.val
  | .inr (_,x),.inl _ => base.Adj x.val 1
  | .inr (i,x),.inr (j,y) => i=j ∧ base.Adj x.val y.val

def G (t : ℕ) : SimpleGraph (V t) where
  Adj := E
  symm := ⟨by
    rintro (a|⟨i,x⟩) (b|⟨j,y⟩) h
    · exact h
    · exact (show base.Adj 1 y.val from h).symm
    · exact (show base.Adj x.val 1 from h).symm
    · exact ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨by
    rintro (a|⟨i,x⟩) h
    · exact h
    · exact base.loopless.irrefl _ h.2⟩

instance {t : ℕ} : DecidableRel (G t).Adj := fun a b => by
  cases a <;> cases b
  · exact isFalse id
  · exact inferInstanceAs (Decidable (base.Adj 1 _))
  · exact inferInstanceAs (Decidable (base.Adj _ 1))
  · exact inferInstanceAs (Decidable (_ ∧ base.Adj _ _))

theorem key_adj {t : ℕ} (i : Fin t) (a b : A) :
    (G t).Adj (key i a) (key i b) ↔ base.Adj a b := by
  by_cases ha : a=1 <;> by_cases hb : b=1
  · subst a; subst b
    exact ⟨fun h=>by simp [key,hub,G] at h,fun hh=>(base.loopless.irrefl _ hh).elim⟩
  · subst a
    simp [key,hub,node,G,E,hb]
  · subst b
    simp [key,hub,node,G,E,ha]
  · simp [key,node,G,E,ha,hb]

theorem private_neighbor {t : ℕ} {i : Fin t} {v : P} {z : V t}
    (h : (G t).Adj (node i v) z) : ∃ a : A, key i a=z ∧ base.Adj v.val a := by
  cases z with
  | inl z =>
    cases z
    exact ⟨1,key_hub _,h⟩
  | inr z =>
    obtain ⟨j,a⟩ := z
    obtain ⟨rfl,e⟩ := h
    exact ⟨a.val,key_private _ _,e⟩

theorem connected (t : ℕ) : (G t).Connected := by
  have H (z : V t) : (G t).Reachable hub z := by
    cases z with
    | inl d => cases d; exact .rfl
    | inr z =>
      obtain ⟨i,v⟩ := z
      let f : base →g G t := ⟨key i, fun e => (key_adj i _ _).mpr e⟩
      obtain ⟨p⟩ := ChordalForces.connected (1:A) v.val
      have h := (p.map f).reachable
      change (G t).Reachable (key i 1) (key i v.val) at h
      change (G t).Reachable hub (node i v)
      simpa only [key_hub,key_private] using h
  exact SimpleGraph.Connected.mk fun u v => (H u).symm.trans (H v)

def level (u : A) : ℕ := ![7,9,6,2,3,0,1,4,5,8] u
theorem level_inj : Function.Injective level := by decide +revert
theorem level_lt (v : P) : level v.val < 9 := by
  have h : ∀ a : A,a≠1 → level a<9 := by decide
  exact h _ v.property
theorem level_hub : level 1=9 := rfl
theorem base_elim : ∀ a b c : A, level a<level b → level a<level c → b≠c →
    base.Adj a b → base.Adj a c → base.Adj b c := by decide

def rank {t : ℕ} : V t → ℕ
  | .inl _ => 10*t
  | .inr (i,v) => 10*i.val+level v.val

theorem rank_inj {t : ℕ} : Function.Injective (@rank t) := by
  rintro (u|⟨i,v⟩) (w|⟨j,z⟩) h
  · cases u; cases w; rfl
  · have hj := j.isLt
    have hz := level_lt z
    change 10*t=10*j.val+level z.val at h
    omega
  · have hi := i.isLt
    have hv := level_lt v
    change 10*i.val+level v.val=10*t at h
    omega
  · have hv := level_lt v
    have hz := level_lt z
    change 10*i.val+level v.val=10*j.val+level z.val at h
    have hij : i=j := Fin.ext (by omega)
    subst j
    have he : v.val=z.val := level_inj (by omega)
    exact congrArg (node i) (Subtype.ext he)

theorem later {t : ℕ} {a b c : V t} (hb : rank a<rank b) (hc : rank a<rank c)
    (ne : b≠c) (eb : (G t).Adj a b) (ec : (G t).Adj a c) :
    (G t).Adj b c := by
  cases a with
  | inl d =>
    cases d
    cases b with
    | inl d => cases d; exact eb.elim
    | inr b =>
      obtain ⟨j,w⟩ := b
      have hj := j.isLt
      have hw := level_lt w
      change 10*t<10*j.val+level w.val at hb
      omega
  | inr a =>
    obtain ⟨i,v⟩ := a
    obtain ⟨x,hx,ex⟩ := private_neighbor eb
    obtain ⟨y,hy,ey⟩ := private_neighbor ec
    rw [← hx] at hb ⊢
    rw [← hy] at hc ⊢
    have hne : x≠y := fun e => ne (hx.symm.trans ((congrArg (key i) e).trans hy))
    have L (w : A) (h : rank (node i v)<rank (key i w)) : level v.val<level w := by
      by_cases hw : w=1
      · rw [hw,level_hub]
        exact level_lt v
      · have : rank (key i w) = 10*i.val+level w := by simp [key,hw,rank,node]
        rw [this] at h
        change 10*i.val+level v.val<10*i.val+level w at h
        omega
    exact (key_adj i x y).mpr (base_elim _ _ _ (L x hb) (L y hc) hne ex ey)


def fibers {t : ℕ} (S : Finset (V t)) (i : Fin t) : Finset P :=
  univ.filter (fun v => node i v∈S)

private def hubBool {t : ℕ} (S : Finset (V t)) : ℕ := if hub∈S then 1 else 0

def partitionEquiv {t : ℕ} (S : Finset (V t)) :
    {z // z∈S} ≃ ({_u : Unit // hub∈S}) ⊕ Σ i : Fin t, {v // v∈fibers S i} where
  toFun := fun ⟨z,h⟩ =>
    match z with
    | .inl u => .inl ⟨u,by cases u; exact h⟩
    | .inr ⟨i,v⟩ => .inr ⟨i,⟨v,mem_filter.mpr ⟨mem_univ _,h⟩⟩⟩
  invFun := fun z =>
    match z with
    | .inl ⟨u,h⟩ => ⟨.inl u,by cases u; exact h⟩
    | .inr ⟨i,v,h⟩ => ⟨node i v,(mem_filter.mp h).2⟩
  left_inv := by
    rintro ⟨u|⟨i,v⟩,h⟩ <;> rfl
  right_inv := by
    rintro (⟨u,h⟩|⟨i,v,h⟩)
    · cases u; rfl
    · rfl

theorem card_partition {t : ℕ} (S : Finset (V t)) :
    S.card = hubBool S + ∑ i : Fin t, (fibers S i).card := by
  classical
  have E := Fintype.card_congr (partitionEquiv S)
  rw [Fintype.card_sum,Fintype.card_sigma] at E
  have K : Fintype.card {_u : Unit // hub∈S} = hubBool S := by
    by_cases h : hub∈S <;> simp [hubBool,h]
  simpa only [Fintype.card_coe,K] using E

private def localSeed {t : ℕ} (S : Finset (V t)) (i : Fin t) : Finset A :=
  univ.filter (fun v=> key i v∈S)

private theorem localSeed_mem {t : ℕ} {S : Finset (V t)} {i : Fin t} {v : A} :
    v∈localSeed S i ↔ key i v∈S := by simp [localSeed]

private theorem local_card {t : ℕ} (S : Finset (V t)) (i : Fin t) :
    (localSeed S i).card = hubBool S + (fibers S i).card := by
  classical
  let T := (fibers S i).image Subtype.val
  have hT : T.card = (fibers S i).card :=
    card_image_of_injective _ Subtype.val_injective
  have ne : (1:A)∉T := by
    intro h
    obtain ⟨v,_,e⟩ := mem_image.mp h
    exact v.property e
  have covered {a : A} (ha : a≠1) : a∈T ↔ a∈localSeed S i := by
    rw [localSeed_mem]
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      rw [key_private]
      exact (mem_filter.mp hv).2
    · intro h
      have hh : (⟨a,ha⟩ : P)∈fibers S i := by
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        simpa [key,ha] using h
      exact mem_image.mpr ⟨⟨a,ha⟩,hh,rfl⟩
  by_cases hb : hub∈S
  · have eq : localSeed S i = insert 1 T := by
      ext a
      by_cases ha : a=1
      · subst a
        simp [localSeed_mem,hb]
      · simp only [mem_insert,ha,false_or]
        exact (covered ha).symm
    rw [eq,card_insert_of_notMem ne,hT]
    simp [hubBool,hb,Nat.add_comm]
  · have eq : localSeed S i = T := by
      ext a
      by_cases ha : a=1
      · subst a
        simp [localSeed_mem,hb,ne]
      · exact (covered ha).symm
    rw [eq,hT]
    simp [hubBool,hb]

theorem even_degree {t : ℕ} (v : V t) : Even ((G t).degree v) := by
  classical
  cases v with
  | inl v =>
    cases v
    let S := (G t).neighborFinset hub
    have hh : hub∉S := fun h => (G t).loopless.irrefl _
      (((G t).mem_neighborFinset hub hub).mp h)
    have hcard : ∀ i : Fin t, (fibers S i).card = 6 := by
      intro i
      have e : fibers S i = (univ : Finset P).filter (fun v => base.Adj 1 v.val) := by
        ext v
        simp only [fibers,mem_filter,mem_univ,true_and,S,SimpleGraph.mem_neighborFinset]
        rfl
      rw [e]
      decide
    change Even ((G t).degree hub)
    rw [← card_neighborFinset_eq_degree]
    change Even S.card
    rw [card_partition S]
    simp [hubBool,hh,hcard,Nat.even_iff]
  | inr v =>
    obtain ⟨i,u⟩ := v
    have eq : (((base.neighborFinset u.val).image (key i))) =
        (G t).neighborFinset (node i u) := by
      ext z
      simp only [mem_image,SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨a,ha,rfl⟩
        rw [← key_private i u]
        exact (key_adj i _ _).mpr ha
      · intro adj
        obtain ⟨a,eq,ha⟩ := private_neighbor adj
        exact ⟨a,ha,eq⟩
    change Even ((G t).degree (node i u))
    rw [← card_neighborFinset_eq_degree,← eq,card_image_of_injective _ (key_inj i),
      card_neighborFinset_eq_degree]
    exact ChordalForces.even_degree u.val


def Can {t : ℕ} (W : Finset (V t)) (s u : V t) : Prop :=
  s ∉ W ∧ u ∈ W ∧ (G t).Adj s u ∧ ∀ v ∈ W, (G t).Adj s v → v = u

inductive Trace {t : ℕ} : Finset (V t) → Prop
  | done : Trace ∅
  | step {W : Finset (V t)} {s u : V t} : Can W s u → Trace (W.erase u) → Trace W

def Forcing {t : ℕ} (S : Finset (V t)) : Prop := Trace (univ \ S)
def Total {t : ℕ} (S : Finset (V t)) : Prop :=
  ∀ v∈S, ∃ w∈S, (G t).Adj v w

def Restr {t : ℕ} (S : Finset (V t)) : SimpleGraph (V t) where
  Adj u v := u∈S ∧ v∈S ∧ (G t).Adj u v
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => ((G t).loopless.irrefl _) h.2.2⟩

def InConnected {t : ℕ} (S : Finset (V t)) : Prop :=
  ∀ u∈S, ∀ v∈S, (Restr S).Reachable u v

private theorem liftedFort {t : ℕ} (i : Fin t) {B : Finset A}
    (hB : ChordalForces.Fort B) (noHub : (1:A)∉B) {S : Finset (V t)}
    (hS : Forcing S) : ¬Disjoint (localSeed S i) B := by
  intro dis
  let F := B.image (key i)
  have fNE : F.Nonempty := hB.1.image _
  have fCond (z : V t) (hz : z∉F) (w : V t) (hw : w∈F) (e : (G t).Adj z w) :
      ∃ y∈F, (G t).Adj z y ∧ y≠w := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
    have bn : b≠1 := fun r => noHub (r ▸ hb)
    have ek : key i b = node i ⟨b,bn⟩ := key_private i ⟨b,bn⟩
    rw [ek] at e
    obtain ⟨a,rfl,ha⟩ := private_neighbor e.symm
    have aNot : a∉B := fun h => hz (mem_image_of_mem _ h)
    obtain ⟨d,hd,hda,hdn⟩ := hB.2 a aNot b hb ha.symm
    exact ⟨key i d,mem_image_of_mem _ hd,(key_adj i _ _).mpr hda,
      fun r=>hdn (key_inj i r)⟩
  have H (W : Finset (V t)) (trace : Trace W) : ¬F⊆W := by
    induction trace with
    | done =>
      intro e
      exact notMem_empty _ (e fNE.choose_spec)
    | @step W s u e _ ih =>
      intro sub
      apply ih
      intro b hb
      refine mem_erase.mpr ⟨?_,sub hb⟩
      intro hn
      subst b
      obtain ⟨y,hy,ey,yn⟩ := fCond s (fun h => e.1 (sub h)) u hb e.2.2.1
      exact yn (e.2.2.2 y (sub hy) ey)
  apply H _ hS
  intro w hw
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
  exact mem_sdiff.mpr ⟨mem_univ _,fun hs=>Finset.disjoint_left.mp dis (localSeed_mem.mpr hs) hb⟩

private theorem P₁_nohub : (1:A) ∉ ChordalForces.P₁ := by decide
private theorem P₂_nohub : (1:A) ∉ ChordalForces.P₂ := by decide
private theorem P₃_nohub : (1:A) ∉ ChordalForces.P₃ := by decide
private theorem forts_nohub : ∀ B∈ChordalForces.bigForts, (1:A)∉B := by
  decide +kernel

private theorem local_total {t : ℕ} {S : Finset (V t)} (hf : Forcing S) (ht : Total S)
    (i : Fin t) : ChordalForces.Total (localSeed S i) := by
  intro v hv
  by_cases h : v=1
  · subst v
    obtain ⟨x,hx,hxP⟩ := Finset.not_disjoint_iff.mp
      (liftedFort i ChordalForces.smallForts.1 P₁_nohub hf)
    have e : ∀ v : A,v∈ChordalForces.P₁ → base.Adj 1 v := by decide
    exact ⟨x,hx,e x hxP⟩
  · have vb : node i ⟨v,h⟩∈S := by
      have K := localSeed_mem.mp hv
      simpa only [key_private i ⟨v,h⟩] using K
    obtain ⟨z,hzs,he⟩ := ht _ vb
    obtain ⟨a,ha,adj⟩ := private_neighbor he
    exact ⟨a,localSeed_mem.mpr (ha.symm ▸ hzs),adj⟩

private theorem local_total_size {t : ℕ} {S : Finset (V t)} (hF : Forcing S)
    (hT : Total S) (i : Fin t) : 5 ≤ (localSeed S i).card := by
  by_contra hb
  rcases ChordalForces.small_total_certificate (localSeed S i) (by omega)
      (local_total hF hT i) with h|h|h
  · exact liftedFort i ChordalForces.smallForts.1 P₁_nohub hF h
  · exact liftedFort i ChordalForces.smallForts.2.1 P₂_nohub hF h
  · exact liftedFort i ChordalForces.smallForts.2.2 P₃_nohub hF h

theorem total_min {t : ℕ} (ht : 0<t) {S : Finset (V t)} (hF : Forcing S)
    (hT : Total S) : 4*t+1 ≤ S.card := by
  have b := card_partition S
  by_cases has : hub∈S
  · have h : ∀ i:Fin t, 4≤(fibers S i).card := by
      intro i
      have e := local_total_size hF hT i
      rw [local_card] at e
      simp [hubBool,has] at e
      omega
    have hsum : 4*t ≤ ∑ i:Fin t, (fibers S i).card := by
      calc
        4*t = ∑ _i : Fin t, 4 := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum fun i _=>h i
    simp [hubBool,has] at b
    omega
  · have h : ∀ i:Fin t, 5≤(fibers S i).card := by
      intro i
      have e := local_total_size hF hT i
      simpa [local_card,hubBool,has] using e
    have hsum : 5*t ≤ ∑ i:Fin t, (fibers S i).card := by
      calc
        5*t = ∑ _i : Fin t, 5 := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum fun i _=>h i
    simp [hubBool,has] at b
    omega


private theorem total_of_connected {t : ℕ} (i : Fin t) {S : Finset (V t)}
    (hF : Forcing S) (hC : InConnected S) : Total S := by
  obtain ⟨x,hx,hxP⟩ := Finset.not_disjoint_iff.mp
    (liftedFort i ChordalForces.smallForts.1 P₁_nohub hF)
  obtain ⟨y,hy,hyP⟩ := Finset.not_disjoint_iff.mp
    (liftedFort i ChordalForces.smallForts.2.2 P₃_nohub hF)
  have ne : key i x≠key i y := by
    intro e
    have H : Disjoint ChordalForces.P₁ ChordalForces.P₃ := by decide
    exact Finset.disjoint_left.mp H hxP ((key_inj i e).symm ▸ hyP)
  intro v hv
  obtain ⟨w,hw,hneq⟩ : ∃ w∈S,v≠w := by
    by_cases H : v=key i x
    · exact ⟨_,localSeed_mem.mp hy,H.trans_ne ne⟩
    · exact ⟨_,localSeed_mem.mp hx,H⟩
  obtain ⟨p⟩ := hC v hv w hw
  cases p with
  | nil => exact False.elim (hneq rfl)
  | cons h _ => exact ⟨_,h.2.1,h.2.2⟩

private theorem walk_exit {X : Type*} {H : SimpleGraph X} {P : X→Prop}
    {x y : X} (p : H.Walk x y) (hx : P x) (hy : ¬P y) :
    ∃ a b, H.Adj a b ∧ P a ∧ ¬P b := by
  classical
  induction p with
  | nil => exact (hy hx).elim
  | @cons a b c e _ ih =>
    by_cases h : P b
    · exact ih h hy
    · exact ⟨a,b,e,hx,h⟩

private theorem local_cross {t : ℕ} (i : Fin t) {S : Finset (V t)}
    (hF : Forcing S) (hC : InConnected S) : ChordalForces.Cross (localSeed S i) := by
  obtain ⟨x,hx,hxP⟩ := Finset.not_disjoint_iff.mp
    (liftedFort i ChordalForces.smallForts.1 P₁_nohub hF)
  obtain ⟨y,hy,hyP⟩ := Finset.not_disjoint_iff.mp
    (liftedFort i ChordalForces.smallForts.2.2 P₃_nohub hF)
  let Inside (z : V t) := ∃ a∈ChordalForces.C,key i a=z
  have xout : ¬ Inside (key i x) := by
    rintro ⟨a,ha,eh⟩
    have s : Disjoint ChordalForces.P₁ ChordalForces.C := by decide
    exact Finset.disjoint_left.mp s hxP (key_inj i eh ▸ ha)
  have yin : Inside (key i y) := by
    have s : ChordalForces.P₃ ⊆ ChordalForces.C := by decide
    exact ⟨y,s hyP,rfl⟩
  obtain ⟨p⟩ := hC _ (localSeed_mem.mp hy) _ (localSeed_mem.mp hx)
  obtain ⟨a,b,e,⟨a',ain,ea⟩,bout⟩ := walk_exit (P:=Inside) p yin xout
  have a1 : a'≠1 := fun h=>(by decide : (1:A)∉ChordalForces.C) (h ▸ ain)
  have aba := e.2.2
  rw [← ea,key_private i ⟨a',a1⟩] at aba
  obtain ⟨b',eb,hab⟩ := private_neighbor aba
  exact ⟨a',localSeed_mem.mpr (ea.symm ▸ e.1),ain,
    b',localSeed_mem.mpr (eb.symm ▸ e.2.1),fun h=>bout ⟨b',h,eb⟩,hab⟩

private theorem stay_fiber {t : ℕ} {S : Finset (V t)} (hn : hub∉S) {i : Fin t}
    {a b : V t} (p : (Restr S).Walk a b) (ha : ∃ v : P, a=node i v) :
    ∃ v : P, b=node i v := by
  induction p with
  | nil => exact ha
  | @cons a b c e _ ih =>
    obtain ⟨v,rfl⟩ := ha
    obtain ⟨x,hx,_⟩ := private_neighbor e.2.2
    have n : x≠1 := by
      intro hx1
      subst x
      exact hn ((key_hub i).symm ▸ hx ▸ e.2.1)
    have E : key i x=node i ⟨x,n⟩ := key_private i ⟨x,n⟩
    exact ih ⟨⟨x,n⟩,hx.symm.trans E⟩

private theorem hub_of_connected {t : ℕ} (ht : 2≤t) {S : Finset (V t)}
    (hF : Forcing S) (hC : InConnected S) : hub∈S := by
  by_contra hb
  let i : Fin t := ⟨0,by omega⟩
  let j : Fin t := ⟨1,by omega⟩
  obtain ⟨x,hx,hxP⟩ := Finset.not_disjoint_iff.mp
    (liftedFort i ChordalForces.smallForts.1 P₁_nohub hF)
  obtain ⟨y,hy,hyP⟩ := Finset.not_disjoint_iff.mp
    (liftedFort j ChordalForces.smallForts.1 P₁_nohub hF)
  have xN : x≠1 := fun h=>P₁_nohub (h ▸ hxP)
  have yN : y≠1 := fun h=>P₁_nohub (h ▸ hyP)
  obtain ⟨p⟩ := hC _ (localSeed_mem.mp hx) _ (localSeed_mem.mp hy)
  obtain ⟨z,hz⟩ := stay_fiber hb p ⟨⟨x,xN⟩,key_private i ⟨x,xN⟩⟩
  have ee : key j y=node j ⟨y,yN⟩ := key_private j ⟨y,yN⟩
  rw [ee] at hz
  have v : j=i := congrArg Prod.fst (Sum.inr.inj hz)
  have : j.val=i.val := congrArg Fin.val v
  exact (by decide : (1:ℕ)≠0) this

theorem connected_min {t : ℕ} (ht : 2≤t) {S : Finset (V t)} (hF : Forcing S)
    (hC : InConnected S) : 5*t+1 ≤ S.card := by
  let i₀ : Fin t := ⟨0,by omega⟩
  have hT := total_of_connected i₀ hF hC
  have hHub := hub_of_connected ht hF hC
  have h (i : Fin t) : 5≤(fibers S i).card := by
    have e : 6≤(localSeed S i).card := by
      by_contra hlow
      obtain ⟨B,hB,hd⟩ := ChordalForces.small_connected_certificate (localSeed S i) (by omega)
        (local_total hF hT i) (local_cross i hF hC)
      exact liftedFort i (ChordalForces.allForts B hB) (forts_nohub B hB) hF hd
    rw [local_card] at e
    simp [hubBool,hHub] at e
    omega
  have hsum : 5*t ≤ ∑ i:Fin t, (fibers S i).card := by
    calc
      5*t = ∑ _i : Fin t, 5 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun i _=>h i
  have H := card_partition S
  simp [hubBool,hHub] at H
  omega


inductive NoHubTrace : Finset A → Prop
  | done : NoHubTrace ∅
  | step {W : Finset A} {s u : A} : ChordalForces.Can W s u →
      s≠1 → NoHubTrace (W.erase u) → NoHubTrace W

private theorem can_subset {W U : Finset A} {s u : A} (h : ChordalForces.Can W s u)
    (sub : U⊆W) (hu : u∈U) : ChordalForces.Can U s u :=
  ⟨fun hs=>h.1 (sub hs),hu,h.2.2.1,fun v hv=>h.2.2.2 v (sub hv)⟩

private theorem nohub_step_for_subset {W : Finset A} (h : NoHubTrace W)
    {U : Finset A} (sub : U⊆W) (hne : U.Nonempty) :
    ∃ s u, s≠1 ∧ ChordalForces.Can U s u := by
  induction h with
  | done =>
    obtain ⟨u,hu⟩ := hne
    exact (notMem_empty _ (sub hu)).elim
  | @step W s u he hs tr ih =>
    by_cases e : u∈U
    · exact ⟨s,u,hs,can_subset he sub e⟩
    · apply ih
      intro v hv
      exact mem_erase.mpr ⟨fun hh=>e (hh ▸ hv),sub hv⟩

private instance decBaseCan (W : Finset A) (s u : A) : Decidable (ChordalForces.Can W s u) := by
  unfold ChordalForces.Can
  infer_instance

private theorem total_no_hub : NoHubTrace (univ \ ChordalForces.totalWitness) := by
  unfold ChordalForces.totalWitness
  refine NoHubTrace.step (s:=5) (u:=0) (by decide) (by decide)
    (NoHubTrace.step (s:=7) (u:=2) (by decide) (by decide)
    (NoHubTrace.step (s:=0) (u:=9) (by decide) (by decide)
    (NoHubTrace.step (s:=2) (u:=8) (by decide) (by decide)
    (NoHubTrace.step (s:=3) (u:=6) (by decide) (by decide) ?_))))
  have e : (((((univ \ ({1,3,4,5,7}:Finset A)).erase 0).erase 2).erase 9).erase 8).erase 6 = ∅ := by decide
  rw [e]
  exact NoHubTrace.done

private theorem connected_no_hub : NoHubTrace (univ \ ChordalForces.connectedWitness) := by
  unfold ChordalForces.connectedWitness
  refine NoHubTrace.step (s:=7) (u:=2) (by decide) (by decide)
    (NoHubTrace.step (s:=0) (u:=9) (by decide) (by decide)
    (NoHubTrace.step (s:=2) (u:=8) (by decide) (by decide)
    (NoHubTrace.step (s:=3) (u:=6) (by decide) (by decide) ?_)))
  have e : ((((univ \ ({0,1,3,4,5,7}:Finset A)).erase 2).erase 9).erase 8).erase 6 = ∅ := by decide
  rw [e]
  exact NoHubTrace.done

private theorem trace_of_subsets {t : ℕ} {W : Finset (V t)}
    (h : ∀ U⊆W, U.Nonempty → ∃ s u, Can U s u) : Trace W := by
  induction n : W.card using Nat.strong_induction_on generalizing W with
  | h n ih =>
    by_cases hw : W.Nonempty
    · obtain ⟨s,u,hu⟩ := h W Subset.rfl hw
      apply Trace.step hu
      apply ih (W.erase u).card (by
        rw [← n]
        exact card_lt_card (erase_ssubset hu.2.1)) (W := W.erase u) _ rfl
      intro U hU hN
      exact h U (hU.trans (erase_subset _ _)) hN
    · rw [not_nonempty_iff_eq_empty.mp hw]
      exact Trace.done

private def Glue {t : ℕ} (D : Finset A) : V t → Prop
  | .inl _ => True
  | .inr (_,x) => x.val∈D

private instance decGlue {t : ℕ} (D : Finset A) (z : V t) : Decidable (Glue D z) := by
  cases z with
  | inl v => exact isTrue trivial
  | inr v => exact inferInstanceAs (Decidable (v.2.val∈D))

private def glueSeed (t : ℕ) (D : Finset A) : Finset (V t) :=
  univ.filter (Glue D)

private theorem hub_mem_glue (t : ℕ) (D : Finset A) : hub∈glueSeed t D := by
  exact mem_filter.mpr ⟨mem_univ _,True.intro⟩

private theorem node_mem_glue {t : ℕ} (i : Fin t) (v : P) (D : Finset A) :
    node i v ∈ glueSeed t D ↔ v.val ∈ D := by
  simp only [glueSeed,mem_filter,mem_univ,true_and]
  rfl

private theorem key_mem_glue {t : ℕ} (i : Fin t) {D : Finset A} (hD : (1:A)∈D) (a : A) :
    key i a∈glueSeed t D ↔ a∈D := by
  by_cases ha : a=1
  · subst a
    simp [hub_mem_glue,hD]
  · have eq : key i a=node i ⟨a,ha⟩ := key_private i ⟨a,ha⟩
    rw [eq,node_mem_glue]

private theorem glue_size {t : ℕ} {D : Finset A} (hD : (1:A)∈D) :
    (glueSeed t D).card = 1+t*(D.card-1) := by
  have K := card_partition (glueSeed t D)
  simp only [hubBool,hub_mem_glue,if_true] at K
  have C (i : Fin t) : (fibers (glueSeed t D) i).card = D.card-1 := by
    have H := local_card (glueSeed t D) i
    have E : localSeed (glueSeed t D) i = D := by
      ext a
      rw [localSeed_mem,key_mem_glue i hD]
    rw [E,hubBool,if_pos (hub_mem_glue t D)] at H
    omega
  simp [C] at K
  exact K

private theorem glue_forces {t : ℕ} {D : Finset A} (hubD : (1:A)∈D)
    (tr : NoHubTrace (univ \ D)) : Forcing (glueSeed t D) := by
  classical
  let S := glueSeed t D
  apply trace_of_subsets
  intro W sub hW
  obtain ⟨u,hu⟩ := hW
  have hn : hub∉W := fun h => (mem_sdiff.mp (sub h)).2 (hub_mem_glue t D)
  have ex : ∃ i : Fin t, ∃ a : A, key i a∈W := by
    cases u with
    | inl a => cases a; exact (hn hu).elim
    | inr v =>
      obtain ⟨i,a⟩ := v
      exact ⟨i,a.val,(key_private i a).symm ▸ hu⟩
  obtain ⟨i,a,ha⟩ := ex
  have locSub : localSeed W i ⊆ univ \ D := by
    intro v hv
    have ww := localSeed_mem.mp hv
    exact mem_sdiff.mpr ⟨mem_univ _,fun hd => (mem_sdiff.mp (sub ww)).2
      ((key_mem_glue i hubD v).mpr hd)⟩
  obtain ⟨p,v,hp,force⟩ := nohub_step_for_subset tr locSub ⟨a,localSeed_mem.mpr ha⟩
  refine ⟨key i p,key i v,fun h=>force.1 (localSeed_mem.mpr h),localSeed_mem.mp force.2.1,
    (key_adj i _ _).mpr force.2.2.1,?_⟩
  intro z hz hAdj
  rw [key_private i ⟨p,hp⟩] at hAdj
  obtain ⟨z',E,hA⟩ := private_neighbor hAdj
  have eq := force.2.2.2 z' (localSeed_mem.mpr (E.symm ▸ hz)) hA
  exact E.symm.trans (congrArg (key i) eq)

private theorem glue_total {t : ℕ} (ht : 0<t) {D : Finset A} (hubD : (1:A)∈D)
    (h : ChordalForces.Total D) : Total (glueSeed t D) := by
  intro z hz
  have ex : ∃ i : Fin t,∃ a : A,key i a=z := by
    cases z with
    | inl u => cases u; exact ⟨⟨0,ht⟩,1,key_hub _⟩
    | inr u => obtain ⟨i,u⟩ := u; exact ⟨i,u.val,key_private i u⟩
  obtain ⟨i,a,rfl⟩ := ex
  obtain ⟨b,hb,ab⟩ := h a ((key_mem_glue i hubD _).mp hz)
  exact ⟨key i b,(key_mem_glue i hubD _).mpr hb,(key_adj i _ _).mpr ab⟩

private theorem glue_connected {t : ℕ} {D : Finset A} (hubD : (1:A)∈D)
    (h : ChordalForces.InConnected D) : InConnected (glueSeed t D) := by
  let S := glueSeed t D
  have H (z : V t) (hz : z∈S) : (Restr S).Reachable hub z := by
    cases z with
    | inl z => cases z; exact .rfl
    | inr z =>
      obtain ⟨i,v⟩ := z
      have hv : v.val∈D := (node_mem_glue i v D).mp hz
      let f : ChordalForces.Restr D →g Restr S := ⟨key i, fun e => by
        exact ⟨(key_mem_glue i hubD _).mpr e.1,(key_mem_glue i hubD _).mpr e.2.1,
          (key_adj i _ _).mpr e.2.2⟩⟩
      obtain ⟨p⟩ := h 1 hubD v.val hv
      have E := (p.map f).reachable
      change (Restr S).Reachable (key i 1) (key i v.val) at E
      change (Restr S).Reachable hub (node i v)
      simpa only [key_hub,key_private] using E
  exact fun u hu v hv => (H u hu).symm.trans (H v hv)

theorem exact_total {t : ℕ} (ht : 0<t) :
    ∃ S : Finset (V t), S.card=4*t+1 ∧ Total S ∧ Forcing S := by
  refine ⟨glueSeed t ChordalForces.totalWitness,?_,
    glue_total ht (by decide) ChordalForces.total_upper.2.1,glue_forces (by decide) total_no_hub⟩
  rw [glue_size (by decide),ChordalForces.total_upper.1]
  omega

theorem exact_connected {t : ℕ} :
    ∃ S : Finset (V t), S.card=5*t+1 ∧ InConnected S ∧ Forcing S := by
  refine ⟨glueSeed t ChordalForces.connectedWitness,?_,
    glue_connected (by decide) ChordalForces.connected_upper.2.1,glue_forces (by decide) connected_no_hub⟩
  rw [glue_size (by decide),ChordalForces.connected_upper.1]
  omega


private theorem cycle_neighbors {n : ℕ} (i : Fin (n+4)) :
    let a := i-1
    let b := i+1
    (cycleGraph (n+4)).Adj i a ∧ (cycleGraph (n+4)).Adj i b ∧
    a ≠ b ∧ ¬(cycleGraph (n+4)).Adj a b := by
  dsimp only
  have two : ((1 : Fin (n+4))+1).val=2 := by
    change (1+1)%(n+4)=2
    exact Nat.mod_eq_of_lt (by omega)
  have th : ((1 : Fin (n+4))+1+1).val=3 := by
    rw [Fin.val_add,two]
    change (2+1)%(n+4)=3
    exact Nat.mod_eq_of_lt (by omega)
  have e0 : ((1 : Fin (n+4))+1) ≠ 0 := by
    intro e
    have := congrArg Fin.val e
    rw [two] at this
    change 2=0 at this
    omega
  have e1 : ((1 : Fin (n+4))+1) ≠ 1 := by
    intro e
    have := congrArg Fin.val e
    rw [two] at this
    change 2=1 at this
    omega
  have e3 : ((1 : Fin (n+4))+1+1) ≠ 0 := by
    intro e
    have := congrArg Fin.val e
    rw [th] at this
    change 3=0 at this
    omega
  constructor
  · rw [cycleGraph_adj]
    exact Or.inl (sub_sub_cancel i 1)
  constructor
  · rw [cycleGraph_adj]
    exact Or.inr (add_sub_cancel_left i 1)
  constructor
  · intro e
    have h : i = (i+1)+1 := (sub_eq_iff_eq_add).mp e
    rw [add_assoc] at h
    exact e0 (add_left_cancel (h.symm.trans (add_zero i).symm))
  · intro he
    rw [cycleGraph_adj] at he
    rcases he with h|h
    · have h' : i-1=(i+1)+1 := (sub_eq_iff_eq_add').mp h
      have hh : i=((i+1)+1)+1 := (sub_eq_iff_eq_add).mp h'
      simp only [add_assoc] at hh
      exact e3 (add_left_cancel (hh.symm.trans (add_zero i).symm))
    · have h' : i+1=(i-1)+1 := (sub_eq_iff_eq_add').mp h
      rw [sub_add_cancel] at h'
      exact e1 (by
        have H : (1 : Fin (n+4))=0 := add_left_cancel (h'.trans (add_zero i).symm)
        simp [H])

/-- No induced cycle of length at least four. -/
theorem chordal (t : ℕ) (n : ℕ) : IsEmpty (cycleGraph (n+4) ↪g G t) := by
  classical
  refine ⟨fun f => ?_⟩
  obtain ⟨i,_,hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (n+4)))
    (fun j => rank (f j)) Finset.univ_nonempty
  have hb (j : Fin (n+4)) (ne : i≠j) : rank (f i) < rank (f j) := by
    have l := hmin j (mem_univ j)
    by_contra hn
    exact ne (f.injective (rank_inj (by omega)))
  obtain ⟨e₁,e₂,d,nh⟩ := cycle_neighbors i
  have E₁ : (G t).Adj (f i) (f (i-1)) := f.map_rel_iff.mpr e₁
  have E₂ : (G t).Adj (f i) (f (i+1)) := f.map_rel_iff.mpr e₂
  exact nh (f.map_rel_iff.mp
    (later (hb _ e₁.ne) (hb _ e₂.ne) (fun h => d (f.injective h)) E₁ E₂))


theorem order_exact (t : ℕ) : Fintype.card (V t)=9*t+1 := by
  have PCard : Fintype.card P=9 := by decide
  simp [PCard,Nat.mul_comm,Nat.add_comm]

/-- On the rooted wedge the gap between the connected and total minima
is exactly the number of copies. -/
theorem exact_family {t : ℕ} (ht : 2≤t) :
    (G t).Connected ∧ (∀ n, IsEmpty (cycleGraph (n+4) ↪g G t)) ∧
    (∀ v, Even ((G t).degree v)) ∧
    Fintype.card (V t)=9*t+1 ∧
    (∃ S : Finset (V t), S.card=4*t+1 ∧ Total S ∧ Forcing S) ∧
    (∀ S : Finset (V t), Total S → Forcing S → 4*t+1≤S.card) ∧
    (∃ S : Finset (V t), S.card=5*t+1 ∧ InConnected S ∧ Forcing S) ∧
    (∀ S : Finset (V t), InConnected S → Forcing S → 5*t+1≤S.card) :=
  ⟨connected t,chordal t,even_degree,order_exact t,exact_total (by omega),
    fun _ hT hF=>total_min (by omega) hF hT, exact_connected,fun _ hC hF=>connected_min ht hF hC⟩

#print axioms exact_family
end WedgeForces
