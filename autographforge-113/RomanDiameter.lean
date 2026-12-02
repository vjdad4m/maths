import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Lattice.Nat

namespace RomanDiameter
open Finset SimpleGraph
open scoped Classical

private theorem index_gap {V : Type*} {H : SimpleGraph V} {u v : V}
    {p : H.Walk u v} (hp : p.length=H.dist u v) (i j : Fin (p.length+1))
    {x : V} (a : H.Walk (p.getVert i.val) x) (b : H.Walk x (p.getVert j.val)) :
    j.val ≤ i.val+a.length+b.length := by
  let q := (p.take i.val).append (a.append (b.append (p.drop j.val)))
  have h := H.dist_le q
  rw [← hp] at h
  change p.length ≤ ((p.take i.val).append (a.append (b.append (p.drop j.val)))).length at h
  simp only [Walk.length_append,Walk.take_length,Walk.drop_length] at h
  rw [Nat.min_eq_left (by have := i.isLt; omega)] at h
  have hj := j.isLt
  omega

private theorem near_walk {V : Type*} {H : SimpleGraph V} {u v : V}
    (h : u=v ∨ H.Adj u v) : ∃ w : H.Walk u v, w.length ≤ 1 := by
  rcases h with rfl|ha
  · exact ⟨.nil,by simp⟩
  · exact ⟨.cons ha .nil,by simp⟩

private theorem card_of_index_span {n k : ℕ} (S : Finset (Fin n))
    (h : ∀ i∈S,∀ j∈S, j.val ≤ i.val+k) : S.card ≤ k+1 := by
  by_cases hn : S.Nonempty
  · obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S Fin.val hn
    let f (j : S) : Fin (k+1) :=
      ⟨j.val.val-i.val,by have := h i hi j.val j.2; omega⟩
    have inj : Function.Injective f := by
      intro j l he
      have ht : j.val.val-i.val=l.val.val-i.val := congrArg Fin.val he
      have hj := hmin j.val j.2
      have hl := hmin l.val l.2
      exact Subtype.ext (Fin.ext (by omega))
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f inj
  · have e := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [e]

private theorem geodesic_ball_indices {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {u v : V} {p : H.Walk u v} (hp : p.length=H.dist u v) (x : V) :
    ((univ : Finset (Fin (p.length+1))).filter
      (fun i => p.getVert i.val=x ∨ H.Adj x (p.getVert i.val))).card ≤ 3 := by
  apply card_of_index_span (k:=2)
  intro i hi j hj
  obtain ⟨a,ha⟩ := near_walk ((mem_filter.mp hi).2.elim Or.inl (fun h => Or.inr h.symm))
  obtain ⟨b,hb⟩ := near_walk ((mem_filter.mp hj).2.elim (fun h => Or.inl h.symm) Or.inr)
  have he := index_gap hp i j a b
  omega

private theorem geodesic_fiber_indices {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {u v : V} {p : H.Walk u v} (hp : p.length=H.dist u v) (x : V) :
    ((univ : Finset (Fin (p.length+1))).filter (fun i => p.getVert i.val=x)).card ≤ 1 := by
  apply card_of_index_span (k:=0)
  intro i hi j hj
  have ea := (mem_filter.mp hi).2
  have eb := (mem_filter.mp hj).2
  let a : H.Walk (p.getVert i.val) x := Walk.nil.copy rfl ea
  let b : H.Walk x (p.getVert j.val) := Walk.nil.copy rfl eb.symm
  have h := index_gap hp i j a b
  simpa [a,b] using h

def Roman {V : Type*} (H : SimpleGraph V) (f : V→ℕ) : Prop :=
  (∀ v, f v ≤ 2) ∧ ∀ v, f v=0 → ∃ w, H.Adj w v ∧ f w=2

noncomputable def romanNumber {V : Type*} [Fintype V] (H : SimpleGraph V) : ℕ :=
  sInf {s | ∃ f : V→ℕ,(∑v,f v)=s ∧ Roman H f}

/-- Every Roman labeling on any finite graph pays for every geodesic. -/
theorem roman_geodesic_budget {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {u v : V} {p : H.Walk u v} (hp : p.length=H.dist u v) {f : V→ℕ} (hf : Roman H f) :
    2*(p.length+1) ≤ 3*(∑ x,f x) := by
  classical
  let I := Fin (p.length+1)
  let B (x : V) : Finset I :=
    if f x=2 then univ.filter (fun i => p.getVert i.val=x ∨ H.Adj x (p.getVert i.val))
    else if f x=1 then univ.filter (fun i => p.getVert i.val=x) else ∅
  have hcard (x : V) : 2*(B x).card ≤ 3*f x := by
    by_cases h2 : f x=2
    · have h : (B x).card ≤ 3 := by
        dsimp only [B]
        rw [if_pos h2]
        exact geodesic_ball_indices hp x
      omega
    · by_cases h1 : f x=1
      · have h : (B x).card ≤ 1 := by
          dsimp only [B]
          rw [if_neg h2,if_pos h1]
          exact geodesic_fiber_indices hp x
        omega
      · simp [B,h2,h1]
  have cover : (univ : Finset V).biUnion B=univ := by
    apply eq_univ_of_forall
    intro i
    let y := p.getVert i.val
    by_cases h0 : f y=0
    · obtain ⟨x,ha,h2⟩ := hf.2 y h0
      refine mem_biUnion.mpr ⟨x,mem_univ _,?_⟩
      simp only [B,if_pos h2]
      exact mem_filter.mpr ⟨mem_univ _,Or.inr ha⟩
    · have hb := hf.1 y
      have h : f y=1 ∨ f y=2 := by omega
      refine mem_biUnion.mpr ⟨y,mem_univ _,?_⟩
      rcases h with h1|h2
      · have ne2 : f y≠2 := by omega
        simp only [B,if_neg ne2,if_pos h1]
        exact mem_filter.mpr ⟨mem_univ _,rfl⟩
      · simp only [B,if_pos h2]
        exact mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩
  have hUn : p.length+1 ≤ ∑ x,(B x).card := by
    have h := card_biUnion_le (s:=(univ : Finset V)) (t:=B)
    rw [cover,card_univ] at h
    simpa only [I,Fintype.card_fin] using h
  calc
    _ ≤ 2*(∑ x,(B x).card) := Nat.mul_le_mul_left _ hUn
    _ = ∑ x,2*(B x).card := Finset.mul_sum ..
    _ ≤ ∑ x,3*f x := sum_le_sum (fun x _ => hcard x)
    _ = _ := (Finset.mul_sum ..).symm

/-- Normalized AutoGraphForge row 113, in the integer-scaled form
2(diameter+1) ≤ 3× Roman domination. -/
theorem normalized_113
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (H : SimpleGraph V) :
    2*(H.diam+1) ≤ 3*romanNumber H := by
  let A : Set ℕ := {n | ∃ f : V→ℕ,(∑v,f v)=n ∧ Roman H f}
  have hw : (∑ _v : V,(1:ℕ))∈A := by
    refine ⟨fun _ => 1,rfl,?_⟩
    exact ⟨fun _ => (show (1:ℕ) ≤ 2 by decide),fun _ h => by change (1:ℕ)=0 at h; omega⟩
  obtain ⟨f,hf,hR⟩ := Nat.sInf_mem (s:=A) ⟨_,hw⟩
  change (∑v,f v)=romanNumber H at hf
  obtain ⟨u,v,hd⟩ := H.exists_dist_eq_diam
  by_cases hr : H.Reachable u v
  · obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
    have h := roman_geodesic_budget hp hR
    rw [hp,hd,hf] at h
    exact h
  · have hz : H.diam=0 := hd.symm.trans (H.dist_eq_zero_of_not_reachable hr)
    have h := roman_geodesic_budget (H:=H) (p:=(.nil : H.Walk u u)) (by simp) hR
    rw [hz,← hf]
    exact h

#print axioms roman_geodesic_budget
#print axioms normalized_113
end RomanDiameter

namespace RomanDiameter
open Finset SimpleGraph
open scoped Classical

def DoubleRoman {V : Type*} (H : SimpleGraph V) (f : V→ℕ) : Prop :=
  (∀ v, f v ≤ 3) ∧
  (∀ v, f v=0 → (∃ w, H.Adj w v ∧ f w=3) ∨
    ∃ a b, a≠b ∧ H.Adj a v ∧ H.Adj b v ∧ f a=2 ∧ f b=2) ∧
  ∀ v, f v=1 → ∃ w, H.Adj w v ∧ 2 ≤ f w

noncomputable def doubleRomanNumber {V : Type*} [Fintype V] (H : SimpleGraph V) : ℕ :=
  sInf {s | ∃ f : V→ℕ,(∑v,f v)=s ∧ DoubleRoman H f}

private theorem indicator_sum {α : Type*} [Fintype α] (P : α→Prop) [DecidablePred P] (m : ℕ) :
    (∑ x, if P x then m else 0) = ((univ : Finset α).filter P).card*m := by
  rw [← sum_filter]
  simp only [sum_const_nat]

/-- Every double Roman labeling pays at least the number of vertices on
any geodesic. A label-2 vertex pays one credit to every closed-ball position
and an extra credit to its own position; these costs are at most 3+1. -/
theorem double_roman_geodesic_budget
    {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {u v : V} {p : H.Walk u v} (hp : p.length=H.dist u v) {f : V→ℕ} (hf : DoubleRoman H f) :
    p.length+1 ≤ ∑ x,f x := by
  classical
  let I := Fin (p.length+1)
  let own (x : V) (i : I) := p.getVert i.val=x
  let ball (x : V) (i : I) := own x i ∨ H.Adj x (p.getVert i.val)
  let pay (x : V) (i : I) : ℕ :=
    if f x=3 then (if ball x i then 2 else 0)
    else if f x=2 then ((if ball x i then 1 else 0)+(if own x i then 1 else 0))
    else if f x=1 then (if own x i then 2 else 0)
    else 0
  have row (x : V) : (∑ i,pay x i) ≤ 2*f x := by
    have hc1 : ((univ : Finset I).filter (own x)).card ≤ 1 := geodesic_fiber_indices hp x
    have hc3 : ((univ : Finset I).filter (ball x)).card ≤ 3 := geodesic_ball_indices hp x
    by_cases h3 : f x=3
    · have e (i : I) : pay x i = if ball x i then 2 else 0 := by simp [pay,h3]
      simp_rw [e]
      rw [indicator_sum,h3]
      omega
    · by_cases h2 : f x=2
      · have e (i : I) : pay x i =
            (if ball x i then 1 else 0)+(if own x i then 1 else 0) := by simp [pay,h2]
        simp_rw [e]
        rw [sum_add_distrib,indicator_sum,indicator_sum,h2]
        omega
      · by_cases h1 : f x=1
        · have e (i : I) : pay x i = if own x i then 2 else 0 := by simp [pay,h1]
          simp_rw [e]
          rw [indicator_sum,h1]
          omega
        · simp [pay,h3,h2,h1]
  have col (i : I) : 2 ≤ ∑ x,pay x i := by
    let y := p.getVert i.val
    by_cases hz : f y=0
    · rcases hf.2.1 y hz with ⟨x,hx,h3⟩|⟨a,b,hab,ha,hb,h2a,h2b⟩
      · have hb : ball x i := Or.inr hx
        have hpay : pay x i=2 := by simp [pay,h3,hb]
        have hl : pay x i ≤ ∑ t,pay t i := single_le_sum (f:=fun x : V => pay x i) (fun _ _ => Nat.zero_le _) (mem_univ _)
        omega
      · have ba : ball a i := Or.inr ha
        have bb : ball b i := Or.inr hb
        have hpa : 1 ≤ pay a i := by simp [pay,h2a,ba]
        have hpb : 1 ≤ pay b i := by simp [pay,h2b,bb]
        have pair : pay a i+pay b i ≤ ∑ x,pay x i := by
          have h := sum_le_sum_of_subset_of_nonneg (f:=fun x=>pay x i)
            (subset_univ ({a,b}:Finset V)) (fun _ _ _ => Nat.zero_le _)
          simpa [sum_pair hab] using h
        omega
    · have h := hf.1 y
      have hy : f y=1 ∨ f y=2 ∨ f y=3 := by omega
      have owny : own y i := rfl
      have bally : ball y i := Or.inl owny
      have hp : pay y i=2 := by
        rcases hy with he|he|he <;> simp [pay,he,owny,bally]
      have ht : pay y i ≤ ∑ x,pay x i := single_le_sum (f:=fun x : V => pay x i) (fun _ _ => Nat.zero_le _) (mem_univ _)
      omega
  have total : 2*(p.length+1) ≤ 2*(∑x,f x) := calc
    _ = ∑ _i : I, (2:ℕ) := by simp [I,Nat.mul_comm]
    _ ≤ ∑ i,∑ x,pay x i := sum_le_sum (fun i _ => col i)
    _ = ∑ x,∑ i,pay x i := sum_comm
    _ ≤ ∑ x,2*f x := sum_le_sum (fun x _ => row x)
    _ = _ := (Finset.mul_sum ..).symm
  omega

/-- Normalized AutoGraphForge row 112. -/
theorem normalized_112
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (H : SimpleGraph V) :
    H.diam+1 ≤ doubleRomanNumber H := by
  let A : Set ℕ := {n | ∃ f : V→ℕ,(∑v,f v)=n ∧ DoubleRoman H f}
  have hw : (∑ _v : V,(2:ℕ))∈A := by
    refine ⟨fun _ => 2,rfl,?_⟩
    exact ⟨fun _ => (show (2:ℕ) ≤ 3 by decide),
      fun _ h => by change (2:ℕ)=0 at h; omega,
      fun _ h => by change (2:ℕ)=1 at h; omega⟩
  obtain ⟨f,hf,hR⟩ := Nat.sInf_mem (s:=A) ⟨_,hw⟩
  change (∑v,f v)=doubleRomanNumber H at hf
  obtain ⟨u,v,hd⟩ := H.exists_dist_eq_diam
  by_cases hr : H.Reachable u v
  · obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
    have h := double_roman_geodesic_budget hp hR
    rw [hp,hd,hf] at h
    exact h
  · have hz : H.diam=0 := hd.symm.trans (H.dist_eq_zero_of_not_reachable hr)
    have h := double_roman_geodesic_budget (H:=H) (p:=(.nil : H.Walk u u)) (by simp) hR
    rw [hz,← hf]
    exact h

#print axioms double_roman_geodesic_budget
#print axioms normalized_112
end RomanDiameter

namespace RomanDiameter
open Finset SimpleGraph
open scoped Classical

private theorem path_height {n : ℕ} {u v : Fin n} (p : (pathGraph n).Walk u v) :
    v.val ≤ u.val+p.length := by
  induction p with
  | nil => simp
  | @cons a b c h w ih =>
    obtain e|e := pathGraph_adj.mp h
    · simp only [Walk.length_cons]
      omega
    · simp only [Walk.length_cons]
      omega

private theorem paths_order_bound (k : ℕ) (hk : 0<k) :
    3*k ≤ (pathGraph (3*k)).diam+1 := by
  let a : Fin (3*k) := ⟨0,by omega⟩
  let b : Fin (3*k) := ⟨3*k-1,by omega⟩
  let _ : Nonempty (Fin (3*k)) := ⟨a⟩
  have hc : (pathGraph (3*k)).Connected := by
    have e : 3*k=3*k-1+1 := by omega
    exact e.symm ▸ pathGraph_connected (3*k-1)
  obtain ⟨w,hw⟩ := hc.exists_walk_length_eq_dist a b
  have h := path_height w
  change 3*k-1 ≤ 0+w.length at h
  rw [hw] at h
  have hD := (pathGraph (3*k)).dist_le_diam
    ((pathGraph (3*k)).connected_iff_ediam_ne_top.mp hc) (u:=a) (v:=b)
  omega

private def centres (k : ℕ) : Finset (Fin (3*k)) :=
  univ.filter (fun i => i.val%3=1)

private theorem centres_card (k : ℕ) : (centres k).card=k := by
  let g (j : Fin k) : Fin (3*k) := ⟨3*j.val+1,by have := j.isLt; omega⟩
  have h : centres k=univ.image g := by
    ext x
    simp only [centres,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro he
      let q : Fin k := ⟨x.val/3,by have := x.isLt; omega⟩
      refine ⟨q,?_⟩
      apply Fin.ext
      change 3*(x.val/3)+1=x.val
      omega
    · rintro ⟨j,rfl⟩
      change (3*j.val+1)%3=1
      omega
  have inj : Function.Injective g := by
    intro x y he
    have h := congrArg Fin.val he
    change 3*x.val+1=3*y.val+1 at h
    exact Fin.ext (by omega)
  rw [h,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

private theorem noncentre_near (k : ℕ) (i : Fin (3*k)) (hi : i ∉ centres k) :
    ∃ j∈centres k,(pathGraph (3*k)).Adj j i := by
  have hn : i.val%3≠1 := fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩)
  have hc : i.val%3=0 ∨ i.val%3=2 := by omega
  rcases hc with h0|h2
  · let j : Fin (3*k) := ⟨i.val+1,by have := i.isLt; omega⟩
    refine ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,pathGraph_adj.mpr (Or.inr rfl)⟩
    change (i.val+1)%3=1
    omega
  · let j : Fin (3*k) := ⟨i.val-1,by have := i.isLt; omega⟩
    refine ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,pathGraph_adj.mpr (Or.inl ?_)⟩
    · change (i.val-1)%3=1
      omega
    · change i.val-1+1=i.val
      omega

/-- The two diameter inequalities are both sharp on every path of order
a positive multiple of three. -/
theorem paths_multiple_three_sharp (k : ℕ) (hk : 0<k) :
    (pathGraph (3*k)).diam+1=3*k ∧
      romanNumber (pathGraph (3*k))=2*k ∧ doubleRomanNumber (pathGraph (3*k))=3*k := by
  let H := pathGraph (3*k)
  let a : Fin (3*k) := ⟨0,by omega⟩
  let _ : Nonempty (Fin (3*k)) := ⟨a⟩
  let labeling (w : ℕ) (v : Fin (3*k)) := if v∈centres k then w else 0
  have wsum (w : ℕ) : (∑v,labeling w v)=k*w := by
    rw [show (∑v,labeling w v)=∑v : Fin (3*k), if v∈centres k then w else 0 from rfl,indicator_sum]
    have eq : ((univ : Finset (Fin (3*k))).filter (fun v => v∈centres k))=centres k := by ext v; simp
    rw [eq,centres_card]
  have hRoman : Roman H (labeling 2) := by
    constructor
    · intro v
      by_cases h : v∈centres k <;> simp [labeling,h]
    · intro v hz
      have h : v∉centres k := by intro h; simp [labeling,h] at hz
      obtain ⟨j,hj,ha⟩ := noncentre_near k v h
      exact ⟨j,ha,by simp [labeling,hj]⟩
  have hDRoman : DoubleRoman H (labeling 3) := by
    refine ⟨?_,?_,?_⟩
    · intro v
      by_cases h : v∈centres k <;> simp [labeling,h]
    · intro v hz
      have h : v∉centres k := by intro h; simp [labeling,h] at hz
      obtain ⟨j,hj,ha⟩ := noncentre_near k v h
      exact Or.inl ⟨j,ha,by simp [labeling,hj]⟩
    · intro v he
      by_cases h : v∈centres k <;> simp [labeling,h] at he
  have hu : romanNumber H ≤ k*2 := Nat.sInf_le
    (s:={n | ∃ f : Fin (3*k)→ℕ,(∑v,f v)=n ∧ Roman H f}) ⟨_,wsum _,hRoman⟩
  have hv : doubleRomanNumber H ≤ k*3 := Nat.sInf_le
    (s:={n | ∃ f : Fin (3*k)→ℕ,(∑v,f v)=n ∧ DoubleRoman H f}) ⟨_,wsum _,hDRoman⟩
  have r := normalized_113 H
  have d := normalized_112 H
  have diff : 3*k ≤ H.diam+1 := paths_order_bound k hk
  change H.diam+1=3*k ∧ romanNumber H=2*k ∧ doubleRomanNumber H=3*k
  omega

#print axioms paths_multiple_three_sharp
end RomanDiameter

namespace RomanDiameter
open Finset SimpleGraph
open scoped Classical

def TotalDominates {V : Type*} (H : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x, ∃ u∈S,H.Adj u x

noncomputable def totalDomination {V : Type*} (H : SimpleGraph V) : ℕ :=
  sInf {n | ∃ S : Finset V,S.card=n ∧ TotalDominates H S}

/-- Each component of the graph induced by a total dominating set meets a
geodesic at at most twice as many positions as it contributes seeds. -/
theorem total_geodesic_budget
    {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {u v : V} {p : H.Walk u v} (hp : p.length=H.dist u v)
    {S : Finset V} (hS : TotalDominates H S) :
    p.length+1 ≤ 2*S.card := by
  classical
  let K := H.induce (S : Set V)
  let _ : Fintype K.ConnectedComponent := Fintype.ofFinite _
  let _ (C : K.ConnectedComponent) : Fintype C := Fintype.ofFinite _
  let I := Fin (p.length+1)
  let B (C : K.ConnectedComponent) : Finset I :=
    univ.filter (fun i => ∃ x : C, H.Adj (x.val : V) (p.getVert i.val))
  have large (C : K.ConnectedComponent) : 2 ≤ Fintype.card C := by
    obtain ⟨x,hx⟩ := C.connected_toSimpleGraph.nonempty
    obtain ⟨y,hy,ha⟩ := hS x
    let y' : S := ⟨y,hy⟩
    have ay : K.Adj x y' := ha.symm
    let z : C := ⟨y',C.mem_supp_of_adj_mem_supp hx ay⟩
    let w : C := ⟨x,hx⟩
    let _ : Nontrivial C := ⟨⟨w,z,fun e => ha.ne (congrArg (fun t : C => (t.val:V)) e).symm⟩⟩
    exact Fintype.one_lt_card
  have cap (C : K.ConnectedComponent) : (B C).card ≤ 2*Fintype.card C := by
    have h : (B C).card ≤ Fintype.card C+1+1 := by
      apply card_of_index_span (k:=Fintype.card C+1)
      intro i hi j hj
      obtain ⟨x,hx⟩ := (mem_filter.mp hi).2
      obtain ⟨y,hy⟩ := (mem_filter.mp hj).2
      obtain ⟨w,hw⟩ := C.connected_toSimpleGraph.exists_isPath x y
      let g : C.toSimpleGraph →g H :=
        (SimpleGraph.Embedding.induce (S : Set V)).toHom.comp C.toSimpleGraph_hom
      let W : H.Walk (x.val:V) (y.val:V) := w.map g
      have hwlen : W.length < Fintype.card C := by
        exact lt_of_eq_of_lt (Walk.length_map g w) hw.length_lt
      let a : H.Walk (p.getVert i.val) (x.val:V) := .cons hx.symm .nil
      let b : H.Walk (x.val:V) (p.getVert j.val) := W.append (.cons hy .nil)
      have hd := index_gap hp i j a b
      simp only [a,b,Walk.length_append,Walk.length_cons,Walk.length_nil] at hd
      omega
    have h2 := large C
    omega
  have cov : (univ : Finset K.ConnectedComponent).biUnion B=univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨x,hx,ha⟩ := hS (p.getVert i.val)
    let y : S := ⟨x,hx⟩
    let C := K.connectedComponentMk y
    have hy : y∈C := ConnectedComponent.connectedComponentMk_mem
    exact mem_biUnion.mpr ⟨C,mem_univ _,mem_filter.mpr ⟨mem_univ _,⟨⟨y,hy⟩,ha⟩⟩⟩
  have pair : (∑ C : K.ConnectedComponent,Fintype.card C)=S.card := by
    let e : (Σ C : K.ConnectedComponent, C) ≃ S :=
      { toFun := fun a => a.2.val
        invFun := fun v => ⟨K.connectedComponentMk v,⟨v,ConnectedComponent.connectedComponentMk_mem⟩⟩
        left_inv := by
          rintro ⟨C,⟨v,hv⟩⟩
          change K.connectedComponentMk v=C at hv
          cases hv
          rfl
        right_inv := fun _ => rfl }
    have h := Fintype.card_congr e
    simpa only [Fintype.card_sigma,Fintype.card_coe] using h
  have hcov := card_biUnion_le (s:=(univ : Finset K.ConnectedComponent)) (t:=B)
  rw [cov,card_univ] at hcov
  calc
    _ ≤ ∑ C,(B C).card := by simpa only [I,Fintype.card_fin] using hcov
    _ ≤ ∑ C : K.ConnectedComponent,2*Fintype.card C := sum_le_sum (fun C _ => cap C)
    _ = _ := by rw [← Finset.mul_sum,pair]

/-- AutoGraphForge normalized row 108 on the entire domain where total
domination is defined. -/
theorem normalized_108
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (H : SimpleGraph V)
    (ht : ∃ S : Finset V,TotalDominates H S) :
    H.diam+1 ≤ 2*totalDomination H := by
  let A : Set ℕ := {n | ∃ S : Finset V,S.card=n ∧ TotalDominates H S}
  have hw : A.Nonempty := by
    obtain ⟨S,hS⟩ := ht
    exact ⟨S.card,S,rfl,hS⟩
  obtain ⟨S,hS,hT⟩ := Nat.sInf_mem (s:=A) hw
  change S.card=totalDomination H at hS
  obtain ⟨u,v,hd⟩ := H.exists_dist_eq_diam
  by_cases hr : H.Reachable u v
  · obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
    have hh := total_geodesic_budget hp hT
    rw [hp,hd,hS] at hh
    exact hh
  · have hz : H.diam=0 := hd.symm.trans (H.dist_eq_zero_of_not_reachable hr)
    have hh := total_geodesic_budget (H:=H) (p:=(.nil : H.Walk u u)) (by simp) hT
    rw [hz,← hS]
    exact hh

#print axioms total_geodesic_budget
#print axioms normalized_108
end RomanDiameter

namespace RomanDiameter
open Finset SimpleGraph
open scoped Classical

private theorem path4_diam_lower (k : ℕ) (hk : 0<k) :
    4*k ≤ (pathGraph (4*k)).diam+1 := by
  let a : Fin (4*k) := ⟨0,by omega⟩
  let b : Fin (4*k) := ⟨4*k-1,by omega⟩
  let _ : Nonempty (Fin (4*k)) := ⟨a⟩
  have hc : (pathGraph (4*k)).Connected := by
    have e : 4*k=4*k-1+1 := by omega
    exact e.symm ▸ pathGraph_connected (4*k-1)
  obtain ⟨w,hw⟩ := hc.exists_walk_length_eq_dist a b
  have h := path_height w
  change 4*k-1 ≤ 0+w.length at h
  rw [hw] at h
  have hD := (pathGraph (4*k)).dist_le_diam
    ((pathGraph (4*k)).connected_iff_ediam_ne_top.mp hc) (u:=a) (v:=b)
  omega

/-- The total-domination diameter inequality is sharp on every path of
order a positive multiple of four. -/
theorem paths_multiple_four_sharp (k : ℕ) (hk : 0<k) :
    (pathGraph (4*k)).diam+1=4*k ∧ totalDomination (pathGraph (4*k))=2*k := by
  let H := pathGraph (4*k)
  let a : Fin (4*k) := ⟨0,by omega⟩
  let _ : Nonempty (Fin (4*k)) := ⟨a⟩
  let g (j : Fin k × Bool) : Fin (4*k) :=
    ⟨4*j.1.val+(if j.2 then 2 else 1),by have := j.1.isLt; split <;> omega⟩
  let S := (univ : Finset (Fin k × Bool)).image g
  have inj : Function.Injective g := by
    rintro ⟨x,b⟩ ⟨y,c⟩ he
    have hv := congrArg Fin.val he
    change 4*x.val+(if b then 2 else 1)=4*y.val+(if c then 2 else 1) at hv
    have exyc : x=y := by
      cases b <;> cases c <;> simp only [Bool.false_eq_true,if_false,if_true] at hv <;>
      exact Fin.ext (by omega)
    subst y
    cases b <;> cases c <;> simp_all
  have hc : S.card=2*k := by
    rw [show S=univ.image g from rfl,card_image_of_injective _ inj,card_univ,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.mul_comm]
  have dom : TotalDominates H S := by
    intro i
    let j : Fin k := ⟨i.val/4,by have := i.isLt; omega⟩
    have hm : i.val%4=0 ∨ i.val%4=1 ∨ i.val%4=2 ∨ i.val%4=3 := by omega
    rcases hm with he|he|he|he
    · refine ⟨g (j,false),mem_image.mpr ⟨(j,false),mem_univ _,rfl⟩,pathGraph_adj.mpr (Or.inr ?_)⟩
      change i.val+1=4*(i.val/4)+1
      omega
    · refine ⟨g (j,true),mem_image.mpr ⟨(j,true),mem_univ _,rfl⟩,pathGraph_adj.mpr (Or.inr ?_)⟩
      change i.val+1=4*(i.val/4)+2
      omega
    · refine ⟨g (j,false),mem_image.mpr ⟨(j,false),mem_univ _,rfl⟩,pathGraph_adj.mpr (Or.inl ?_)⟩
      change 4*(i.val/4)+1+1=i.val
      omega
    · refine ⟨g (j,true),mem_image.mpr ⟨(j,true),mem_univ _,rfl⟩,pathGraph_adj.mpr (Or.inl ?_)⟩
      change 4*(i.val/4)+2+1=i.val
      omega
  have hu : totalDomination H ≤ 2*k := Nat.sInf_le
    (s:={n | ∃ T : Finset (Fin (4*k)),T.card=n ∧ TotalDominates H T}) ⟨S,hc,dom⟩
  have hb := normalized_108 H ⟨S,dom⟩
  have hD : 4*k ≤ H.diam+1 := path4_diam_lower k hk
  change H.diam+1=4*k ∧ totalDomination H=2*k
  omega

#print axioms paths_multiple_four_sharp
end RomanDiameter
