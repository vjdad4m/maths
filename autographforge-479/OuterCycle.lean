import DegreeTwoRainbowLower
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Logic.Equiv.Fin.Basic

namespace OuterCycle
open Finset SimpleGraph DegreeTwoMatching DegreeTwoRainbow DegreeTwoRainbowLower
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def outside (D : Finset V) : Finset V := univ\D
def OuterDominates (D : Finset V) : Prop :=
  Dominates G D ∧ (G.induce ((outside D : Finset V) : Set V)).Connected

noncomputable def outerDomination : ℕ :=
  sInf {n | ∃ D : Finset V,D.card=n ∧ OuterDominates G D}

private theorem walk_closed {X : Type*} (H : SimpleGraph X) (s : X→Prop)
    (h : ∀ {a b},s a → H.Adj a b → s b) {a b : X} (p : H.Walk a b) (ha : s a) : s b := by
  induction p with
  | nil => exact ha
  | cons e _ ih => exact ih (h ha e)

omit [DecidableRel G.Adj] [DecidableEq V] in
private theorem small_connected {X : Type*} [Fintype X] (H : SimpleGraph X)
    (h : H.Connected) (uniq : ∀ x y z,H.Adj x y → H.Adj x z → y=z) :
    Fintype.card X≤2 := by
  classical
  obtain ⟨a⟩ := h.nonempty
  by_cases e : ∃ b,H.Adj a b
  · obtain ⟨b,ab⟩ := e
    have cl {x y : X} (hx : x=a ∨ x=b) (xy : H.Adj x y) : y=a ∨ y=b := by
      rcases hx with rfl|rfl
      · exact Or.inr (uniq _ _ _ xy ab)
      · exact Or.inl (uniq _ _ _ xy ab.symm)
    have sub : (univ : Finset X)⊆{a,b} := by
      intro x _
      exact (mem_insert.mpr ((walk_closed H (fun x=>x=a ∨ x=b) cl (h a x).some
        (Or.inl rfl)).imp_right fun E=>mem_singleton.mpr E))
    exact (by rw [←card_univ]; exact (card_le_card sub).trans card_le_two)
  · have cl {x y : X} (hx : x=a) (xy : H.Adj x y) : y=a := by
      subst x
      exact False.elim (e ⟨y,xy⟩)
    have sub : (univ : Finset X)⊆{a} := by
      intro x _
      exact mem_singleton.mpr (walk_closed H (fun x=>x=a) cl (h a x).some rfl)
    rw [←card_univ]
    exact (card_le_card sub).trans (by simp)

theorem outer_complement_at_most_two {D : Finset V} (deg : ∀ v,G.degree v≤2)
    (hd : OuterDominates G D) : (outside D).card≤2 := by
  classical
  let W := (outside D : Set V)
  have uniq (x y z : W) (e : (G.induce W).Adj x y) (f : (G.induce W).Adj x z) : y=z := by
    apply Subtype.ext
    by_contra ne
    obtain ⟨a,ha,adj⟩ := hd.1 x.val (mem_sdiff.mp x.prop).2
    have ya : y.val≠a := fun r=>(mem_sdiff.mp y.prop).2 (r.symm ▸ ha)
    have za : z.val≠a := fun r=>(mem_sdiff.mp z.prop).2 (r.symm ▸ ha)
    have T : ({a,y.val,z.val}:Finset V)⊆G.neighborFinset x.val := by
      intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · exact (G.mem_neighborFinset _ _).mpr adj
      · rcases mem_insert.mp hu with e'|e'
        · subst u; exact (G.mem_neighborFinset _ _).mpr e
        · have e'' := mem_singleton.mp e'
          subst u
          exact (G.mem_neighborFinset _ _).mpr f
    have card := card_le_card T
    rw [card_insert_of_notMem (by simp [Ne.symm ya,Ne.symm za]),card_pair ne,
      card_neighborFinset_eq_degree] at card
    have E := deg x.val
    omega
  have K : Fintype.card W≤2 := small_connected _ hd.2 uniq
  simpa [W] using K

private theorem outer_lower {D : Finset V} (deg : ∀ v,G.degree v≤2)
    (hd : OuterDominates G D) : Fintype.card V-2≤D.card := by
  have h := outer_complement_at_most_two G deg hd
  have s := card_sdiff_add_card_eq_card (subset_univ D)
  rw [card_univ] at s
  change (outside D).card + D.card=Fintype.card V at s
  omega

private theorem adj_idx {n : ℕ} (hn : 3≤n) {a b : Fin n} :
    (cycleGraph n).Adj a b ↔
      a.val+1=b.val ∨ b.val+1=a.val ∨
      (a.val=0 ∧ b.val+1=n) ∨ (b.val=0 ∧ a.val+1=n) := by
  rw [cycleGraph_adj']
  rcases lt_trichotomy a.val b.val with h|h|h
  · rw [Fin.coe_sub_iff_lt.mpr h,Fin.sub_val_of_le h.le]
    have := a.isLt
    have := b.isLt
    omega
  · have eq := Fin.ext h
    subst b
    let _ : NeZero n := ⟨by omega⟩
    rw [sub_self]
    simp only [Fin.val_zero]
    omega
  · rw [Fin.sub_val_of_le h.le,Fin.coe_sub_iff_lt.mpr h]
    have := a.isLt
    have := b.isLt
    omega

private abbrev n (t : ℕ) := 4*(t+1)
private abbrev C (t : ℕ) := cycleGraph (n t)
private theorem n_ge (t : ℕ) : 4≤n t := by change 4≤4*(t+1); omega

private theorem degree_two_general (m : ℕ) (h : 3≤m) (u : Fin m) :
    (cycleGraph m).degree u=2 := by
  match m with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | _+3 => exact cycleGraph_degree_three_le

theorem degree_two (t : ℕ) (u : Fin (n t)) : (C t).degree u=2 :=
  degree_two_general (n t) (by have h:=n_ge t; omega) u

theorem cycle_triangle_free (t : ℕ) : TriangleFree (C t) := by
  intro a b c e f g
  have A := a.isLt
  have B := b.isLt
  have D := c.isLt
  have H := n_ge t
  rw [adj_idx (by omega)] at e f g
  omega

theorem cycle_claw_free (t : ℕ) : ClawFree (C t) := by
  intro v a b c ea eb ec ab ac bc
  have H : ({a,b,c}:Finset (Fin (n t)))⊆(C t).neighborFinset v := by
    intro u hu
    rcases mem_insert.mp hu with e|h
    · exact (C t).mem_neighborFinset v u |>.mpr (e.symm ▸ ea)
    · rcases mem_insert.mp h with e|h
      · exact (C t).mem_neighborFinset v u |>.mpr (e.symm ▸ eb)
      · have e := mem_singleton.mp h
        exact (C t).mem_neighborFinset v u |>.mpr (e.symm ▸ ec)
  have K := card_le_card H
  rw [card_insert_of_notMem (by simp [ab,ac]),card_pair bc,card_neighborFinset_eq_degree,degree_two] at K
  omega

private theorem cycle_pair_cover (t : ℕ) : ∃ D : Finset (Fin (n t)),
    OuterDominates (C t) D ∧ D.card=n t-2 := by
  classical
  let a : Fin (n t) := ⟨0,by have H := n_ge t; omega⟩
  let b : Fin (n t) := ⟨1,by have H := n_ge t; omega⟩
  let c : Fin (n t) := ⟨2,by have H := n_ge t; omega⟩
  let d : Fin (n t) := ⟨n t-1,by have H := n_ge t; omega⟩
  let D := (univ : Finset (Fin (n t)))\{a,b}
  have ab : a≠b := by intro e; have h := congrArg Fin.val e; simp [a,b] at h
  have cD : c∈D := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rw [mem_insert,mem_singleton]
    rintro (e|e) <;> have ee := congrArg Fin.val e
    · change 2=0 at ee
      omega
    · change 2=1 at ee
      omega
  have dD : d∈D := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rw [mem_insert,mem_singleton]
    have hn := n_ge t
    rintro (e|e) <;> have ee := congrArg Fin.val e
    · change n t-1=0 at ee
      omega
    · change n t-1=1 at ee
      omega
  have abE : (C t).Adj a b := (adj_idx (by have H := n_ge t; omega)).mpr (Or.inl rfl)
  have eD : outside D=({a,b}:Finset _) := by
    ext x; simp [outside,D]
  refine ⟨D,⟨?_,?_⟩,?_⟩
  · intro x xD
    have h : x∈({a,b}:Finset _) := eD ▸ mem_sdiff.mpr ⟨mem_univ _,xD⟩
    rcases mem_insert.mp h with ea|hb
    · subst x
      refine ⟨d,dD,(adj_idx (by have H := n_ge t; omega)).mpr (Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩)))⟩
      change n t-1+1=n t
      have h := n_ge t
      omega
    · have h := mem_singleton.mp hb
      subst x
      exact ⟨c,cD,(adj_idx (by have H := n_ge t; omega)).mpr (Or.inl rfl)⟩
  · rw [eD]
    let W := (({a,b}:Finset (Fin (n t))) : Set (Fin (n t)))
    let aa : W := ⟨a,mem_insert_self _ _⟩
    let bb : W := ⟨b,mem_insert_of_mem (mem_singleton_self _)⟩
    have : Nonempty W := ⟨aa⟩
    have h : (C t).induce W |>.Adj aa bb := abE
    have options (v : W) : v=aa ∨ v=bb := by
      have vp : v.val∈({a,b}:Finset (Fin (n t))) := v.prop
      rcases mem_insert.mp vp with e|e
      · exact Or.inl (Subtype.ext e)
      · exact Or.inr (Subtype.ext (mem_singleton.mp e))
    exact ⟨fun x y=>by
      rcases options x with rfl|rfl <;> rcases options y with rfl|rfl
      · exact .rfl
      · exact h.reachable
      · exact h.symm.reachable
      · exact .rfl⟩
  · rw [card_sdiff_of_subset (subset_univ _),card_pair ab,card_univ,Fintype.card_fin]

theorem cycle_outer_exact (t : ℕ) : outerDomination (C t)=n t-2 := by
  let A : Set ℕ := {m | ∃ D : Finset (Fin (n t)),D.card=m ∧ OuterDominates (C t) D}
  obtain ⟨D,hd,hc⟩ := cycle_pair_cover t
  have U : (n t-2)∈A := ⟨D,hc,hd⟩
  obtain ⟨S,hs,se⟩ := Nat.sInf_mem (s:=A) ⟨_,U⟩
  have b := outer_lower (C t) (fun u=>(degree_two t u).le) se
  rw [Fintype.card_fin] at b
  change S.card=outerDomination (C t) at hs
  exact le_antisymm (Nat.sInf_le U) (hs ▸ b)

private def label (j : ℕ) : Finset (Fin 3) :=
  if j%4=0 then {0,1} else if j%4=2 then {2} else ∅

private theorem colors_two_bags (c : Fin 3) :
    c∈({0,1}:Finset (Fin 3)) ∨ c∈({2}:Finset (Fin 3)) := by
  have h : ∀ c : Fin 3,c∈({0,1}:Finset (Fin 3)) ∨ c∈({2}:Finset (Fin 3)) := by decide
  exact h c

private theorem cycle_label (t : ℕ) :
    Rainbow (C t) (fun u=>label u.val) := by
  intro i eq color
  have phase : i.val%4=1 ∨ i.val%4=3 := by
    have H : i.val%4≠0 ∧ i.val%4≠2 := by
      by_cases h : i.val%4=0
      · simp [label,h] at eq
      · have r : i.val%4≠2 := by intro e; simp [label,e] at eq
        exact ⟨h,r⟩
    omega
  have hi := i.isLt
  have i0 : 0 < i.val := by omega
  let a : Fin (n t) := ⟨i.val-1,by omega⟩
  let b : Fin (n t) := ⟨(i.val+1)%(n t),Nat.mod_lt _ (by have h:=n_ge t; omega)⟩
  have aa : (C t).Adj i a := (adj_idx (by have h:=n_ge t; omega)).mpr
    (Or.inr (Or.inl (by change i.val-1+1=i.val; omega)))
  have bb : (C t).Adj i b := by
    apply (adj_idx (by have h:=n_ge t; omega)).mpr
    by_cases h : i.val+1=n t
    · exact Or.inr (Or.inr (Or.inr ⟨by change (i.val+1)%(n t)=0; simp [h],h⟩))
    · have lt : i.val+1<n t := by omega
      exact Or.inl (by change _=(i.val+1)%(n t); rw [Nat.mod_eq_of_lt lt])
  have bmod : b.val%4=(i.val+1)%4 := by
    change ((i.val+1)%(n t))%4=(i.val+1)%4
    by_cases h : i.val+1=n t
    · simp [h,n]
    · have lt : i.val+1<n t := by omega
      rw [Nat.mod_eq_of_lt lt]
  have amod : a.val%4=(i.val-1)%4 := rfl
  rcases phase with p|p
  · have a0 : a.val%4=0 := by omega
    have b2 : b.val%4=2 := by omega
    rcases colors_two_bags color with hc|hc
    · exact ⟨a,aa,by simpa [label,a0] using hc⟩
    · exact ⟨b,bb,by simpa [label,b2] using hc⟩
  · have a2 : a.val%4=2 := by omega
    have b0 : b.val%4=0 := by omega
    rcases colors_two_bags color with hc|hc
    · exact ⟨b,bb,by simpa [label,b0] using hc⟩
    · exact ⟨a,aa,by simpa [label,a2] using hc⟩

private theorem cycle_weight (t : ℕ) :
    (∑ u : Fin (n t),(label u.val).card)=3*(t+1) := by
  let e : Fin (t+1) × Fin 4 ≃ Fin (n t) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm (t+1) 4))
  have p (a : Fin (t+1) × Fin 4) : (label (e a).val).card=(label a.2.val).card := by
    have H : (e a).val%4=a.2.val%4 := by
      have Q : (e a).val=a.2.val+4*a.1.val := rfl
      rw [Q]
      omega
    unfold label
    rw [H]
  calc
    _ = ∑ a : Fin (t+1) × Fin 4,(label (e a).val).card :=
      (e.sum_comp (fun i=>(label i.val).card)).symm
    _ = ∑ a : Fin (t+1) × Fin 4,(label a.2.val).card :=
      sum_congr rfl fun a _=>p a
    _ = _ := by
      rw [Fintype.sum_prod_type]
      have h : (∑ i : Fin 4,(label i.val).card)=3 := by decide
      simp [h,Nat.mul_comm]

theorem cycle_rainbow_exact (t : ℕ) : rainbowNumber (C t) 3=3*(t+1) := by
  have lo := rainbow_number_lower (C t) (fun u=>(degree_two t u).le)
  rw [Fintype.card_fin] at lo
  change 3*(4*(t+1))≤4*rainbowNumber (C t) 3 at lo
  have hi : rainbowNumber (C t) 3≤3*(t+1) := Nat.sInf_le
    (s:={m | ∃ f : Fin (n t)→Finset (Fin 3),(∑ u,(f u).card)=m ∧ Rainbow (C t) f})
       ⟨fun u=>label u.val,cycle_weight t,cycle_label t⟩
  omega

theorem cycle_connected (t : ℕ) : (C t).Connected := by
  have h (m : ℕ) (hm : 0<m) : (cycleGraph m).Connected := by
    cases m with
    | zero => omega
    | succ m => exact cycleGraph_connected
  exact h (n t) (by have H:=n_ge t; omega)

theorem set_valued_536_unbounded (t : ℕ) :
    (C t).Connected ∧ TriangleFree (C t) ∧ ClawFree (C t) ∧
    outerDomination (C t)=4*(t+1)-2 ∧ rainbowNumber (C t) 3=3*(t+1) ∧
    outerDomination (C t)+1=rainbowNumber (C t) 3+t := by
  refine ⟨cycle_connected t,cycle_triangle_free t,cycle_claw_free t,cycle_outer_exact t,
    cycle_rainbow_exact t,?_⟩
  rw [cycle_outer_exact,cycle_rainbow_exact]
  change 4*(t+1)-2+1=3*(t+1)+t
  omega

def SingletonRainbow (f : V→Finset (Fin 3)) : Prop :=
  Rainbow G f ∧ ∀ u,(f u).card≤1

noncomputable def singletonRainbowNumber : ℕ :=
  sInf {m | ∃ f : V→Finset (Fin 3),(∑ u,(f u).card)=m ∧ SingletonRainbow G f}

omit [DecidableEq V] in
theorem singleton_rainbow_eq_order (deg : ∀u,G.degree u≤2) :
    singletonRainbowNumber G=Fintype.card V := by
  classical
  have every {f : V→Finset (Fin 3)} (hf : SingletonRainbow G f) :
      ∀ u,(f u).card=1 := by
    intro u
    by_contra ne
    have e : f u=∅ := card_eq_zero.mp (by have p := hf.2 u; omega)
    have cover : (G.neighborFinset u).biUnion f=univ := by
      apply eq_univ_of_forall
      intro i
      obtain ⟨v,a,b⟩ := hf.1 u e i
      exact mem_biUnion.mpr ⟨v,(G.mem_neighborFinset u v).mpr a,b⟩
    have c := card_biUnion_le_card_mul (G.neighborFinset u) f 1 (fun v _=>hf.2 v)
    rw [cover,card_univ,Fintype.card_fin,card_neighborFinset_eq_degree] at c
    have k := deg u
    omega
  let f : V→Finset (Fin 3) := fun _=>{0}
  let A : Set ℕ := {m | ∃ f : V→Finset (Fin 3),(∑ u,(f u).card)=m ∧ SingletonRainbow G f}
  have W : Fintype.card V∈A := by
    refine ⟨f,by simp [f],?_,fun u=>by simp [f]⟩
    intro u h
    exact (singleton_ne_empty _ h).elim
  obtain ⟨g,e,hg⟩ := Nat.sInf_mem (s:=A) ⟨_,W⟩
  have c := every hg
  change (∑ u,(g u).card)=singletonRainbowNumber G at e
  rw [←e]
  simp [c]

omit [DecidableEq V] in
theorem normalized_479_singleton (tri : TriangleFree G) (claw : ClawFree G) :
    restrainedNumber G≤singletonRainbowNumber G := by
  rw [singleton_rainbow_eq_order G (degree_le_two G tri claw)]
  exact Nat.sInf_le (s:={n | ∃ D : Finset V,D.card=n ∧ Restrained G D})
    ⟨univ,card_univ,fun v h=>False.elim (h (mem_univ v))⟩

theorem singleton_536 {x y : V} (adj : G.Adj x y)
    (tri : TriangleFree G) (claw : ClawFree G) :
    outerDomination G≤singletonRainbowNumber G-1 := by
  classical
  rw [singleton_rainbow_eq_order G (degree_le_two G tri claw)]
  let D := (univ : Finset V)\{x}
  have DX : outside D={x} := by ext v; simp [outside,D]
  have hD : OuterDominates G D := by
    constructor
    · intro v nv
      have q : v∈outside D := mem_sdiff.mpr ⟨mem_univ _,nv⟩
      rw [DX,mem_singleton] at q
      subst v
      exact ⟨y,mem_sdiff.mpr ⟨mem_univ _,by simpa using adj.ne.symm⟩,adj⟩
    · rw [DX]
      let W := (({x} : Finset V) : Set V)
      have := (show Nonempty W from ⟨⟨x,mem_singleton_self _⟩⟩)
      exact ⟨fun a b=>by
        have h : a=b := Subtype.ext ((mem_singleton.mp a.prop).trans (mem_singleton.mp b.prop).symm)
        subst b; exact .rfl⟩
  have C : D.card=Fintype.card V-1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_singleton]
  exact Nat.sInf_le (s:={n | ∃ D : Finset V,D.card=n ∧ OuterDominates G D}) ⟨D,C,hD⟩

theorem normalized_536_singleton (tri : TriangleFree G) (claw : ClawFree G)
    (defined : ∃ D : Finset V, OuterDominates G D) :
    outerDomination G≤singletonRainbowNumber G-1 := by
  obtain ⟨D,hD⟩ := defined
  obtain ⟨v⟩ := hD.2.nonempty
  have no : v.val∉D := (mem_sdiff.mp v.prop).2
  obtain ⟨y,_,e⟩ := hD.1 v.val no
  exact singleton_536 G e tri claw

#print axioms singleton_rainbow_eq_order
#print axioms normalized_479_singleton
#print axioms normalized_536_singleton
#print axioms cycle_rainbow_exact
#print axioms set_valued_536_unbounded
#print axioms outer_complement_at_most_two
#print axioms cycle_outer_exact
end OuterCycle
