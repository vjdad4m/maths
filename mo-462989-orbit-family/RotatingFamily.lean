import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! An infinite family of pairs in the same automorphism orbit with
isomorphic deleted cards, but without an automorphism transposing them. -/
namespace RotatingFamily
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

variable (m : ℕ) [NeZero m]
abbrev V := Fin m⊕(Fin m⊕Fin m)
abbrev A (i : Fin m) : V m := .inl i
abbrev B (i : Fin m) : V m := .inr (.inl i)
abbrev C (i : Fin m) : V m := .inr (.inr i)

def adj : V m→V m→Prop
  | .inl a,.inl b => a≠b
  | .inr (.inl a),.inr (.inl b) => a≠b
  | .inr (.inr _),.inr (.inr _) => False
  | .inl a,.inr (.inl b) => a=b
  | .inr (.inl b),.inl a => a=b
  | .inr (.inl a),.inr (.inr b) => a=b
  | .inr (.inr b),.inr (.inl a) => a=b
  | .inl a,.inr (.inr b) => a=b+1
  | .inr (.inr b),.inl a => a=b+1

def G : SimpleGraph (V m) where
  Adj := adj m
  symm := ⟨by rintro (a|(a|a)) (b|(b|b)) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (a|(a|a)) h <;> first | exact h | exact h rfl⟩

instance : DecidableRel (G m).Adj := by
  rintro (a|(a|a)) (b|(b|b)) <;> simp only [G,adj] <;> infer_instance

abbrev shift : Fin m≃Fin m := finRotate m

noncomputable def rotation : G m ≃g G m where
  toEquiv := (shift m).sumCongr ((shift m).sumCongr (shift m))
  map_rel_iff' := by
    rintro (i|(i|i)) (j|(j|j))
    all_goals simp [G,adj,shift,finRotate_apply]

theorem deletion_isomorphism :
    Nonempty ((G m).induce {x : V m | x≠A m 0} ≃g
      (G m).induce {x : V m | x≠A m 1}) := by
  let R : G m ≃g G m := rotation m
  have r : R (A m 0)=A m 1 := by simp [R,rotation,shift,finRotate_apply]
  have p (v : V m) : v≠A m 0 ↔ R v≠A m 1 := by
    refine ⟨fun h z=>h (R.injective (z.trans r.symm)),fun h z=>h (z.symm ▸ r)⟩
  refine ⟨⟨R.toEquiv.subtypeEquiv p,?_⟩⟩
  intro a b
  exact R.map_rel_iff

private theorem Cdegree (i : Fin m) : (G m).degree (C m i)=2 := by
  have desc : (G m).neighborFinset (C m i)={B m i,A m (i+1)} := by
    ext x
    rcases x with (a|(b|c))
    all_goals rw [mem_neighborFinset]
    all_goals simp [G,adj,eq_comm]
  rw [←card_neighborFinset_eq_degree,desc,card_pair (by simp)]

private theorem Bdegree (i : Fin m) : (G m).degree (B m i)=m+1 := by
  let N := ((univ : Finset (Fin m)).erase i).image (B m)
  have desc : (G m).neighborFinset (B m i)=insert (C m i) (insert (A m i) N) := by
    ext x
    rcases x with (a|(b|c))
    all_goals rw [mem_neighborFinset]
    all_goals simp [G,adj,N,eq_comm,mem_image]
  have alpha : A m i∉N := by simp [N,mem_image]
  have gamma : C m i∉insert (A m i) N := by simp [N,mem_image]
  have base : N.card=m-1 := by
    dsimp only [N]
    rw [card_image_of_injective _ (fun j k eq=>Sum.inl.inj (Sum.inr.inj eq)),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  rw [←card_neighborFinset_eq_degree,desc,card_insert_of_notMem gamma,card_insert_of_notMem alpha,base]
  have h : 0<m := Nat.pos_of_ne_zero (NeZero.ne m)
  omega

private theorem deg_iso (f : G m ≃g G m) (x : V m) : (G m).degree (f x)=(G m).degree x := by
  rw [←card_neighborSet_eq_degree,←card_neighborSet_eq_degree]
  let E : (G m).neighborSet (f x) ≃ (G m).neighborSet x :=
    { toFun := fun y=>⟨f.symm y.val,by
        have h:=f.symm.map_rel_iff.mpr y.prop
        rw [f.symm_apply_apply] at h
        exact h⟩
      invFun := fun y=>⟨f y.val,f.map_rel_iff.mpr y.prop⟩
      left_inv := fun y=>Subtype.ext (f.apply_symm_apply y.val)
      right_inv := fun y=>Subtype.ext (f.symm_apply_apply y.val) }
  exact Fintype.card_congr E

theorem no_conjugation (n : 3≤m) :
    ¬∃ f : G m ≃g G m,f (A m 0)=A m 1 ∧ f (A m 1)=A m 0 := by
  rintro ⟨f,h0,h1⟩
  have ne01 : (0 : Fin m)≠1 := by
    intro e
    have q := congrArg Fin.val e
    change 0=1%m at q
    rw [Nat.mod_eq_of_lt (by omega)] at q
    omega
  have no02 : (0 : Fin m)≠(1+1) := by
    intro e
    have v := congrArg Fin.val e
    have z : ((1:Fin m)+(1:Fin m)).val=2 := by
      rw [Fin.val_add]
      have one : (1:Fin m).val=1 := by
        change 1%m=1
        exact Nat.mod_eq_of_lt (by omega)
      simp only [one]
      exact Nat.mod_eq_of_lt (by omega)
    rw [z] at v
    exact (by decide : (0:ℕ)≠2) v
  have image_A (i : Fin m) : ∃ j,f (A m i)=A m j := by
    by_cases q0 : i=0
    · exact ⟨1,q0.symm ▸ h0⟩
    by_cases q1 : i=1
    · exact ⟨0,q1.symm ▸ h1⟩
    have l : (G m).Adj (A m 1) (f (A m i)) := h0 ▸ f.map_rel_iff.mpr (fun z=>q0 z.symm)
    have r : (G m).Adj (A m 0) (f (A m i)) := h1 ▸ f.map_rel_iff.mpr (fun z=>q1 z.symm)
    rcases eq : f (A m i) with (j|(j|j))
    · exact ⟨j,rfl⟩
    · rw [eq] at l r
      change (1:Fin m)=j at l
      change (0:Fin m)=j at r
      exact False.elim (ne01 (r.trans l.symm))
    · rw [eq] at l r
      change (1:Fin m)=j+1 at l
      change (0:Fin m)=j+1 at r
      exact False.elim (ne01 (r.trans l.symm))
  choose p hp using image_A
  have inj : Function.Injective p := by
    intro i j e
    exact Sum.inl.inj (f.injective ((hp i).trans (e ▸ (hp j).symm)))
  have surj := Finite.injective_iff_surjective.mp inj
  have avoid {x : V m} (h : ∀j,x≠A m j) (i : Fin m) : f x≠A m i := by
    intro q
    obtain ⟨j,eq⟩ := surj i
    exact h j (f.injective (q.trans (eq ▸ (hp j).symm)))
  have B0 : f (B m 0)=B m 1 := by
    have H : (G m).Adj (A m 1) (f (B m 0)) := h0 ▸ f.map_rel_iff.mpr rfl
    have D : (G m).degree (f (B m 0))=m+1 := (deg_iso m f _).trans (Bdegree m 0)
    rcases e : f (B m 0) with (j|(j|j))
    · exact False.elim (avoid (fun _=>Sum.inr_ne_inl) j e)
    · rw [e] at H
      change (1:Fin m)=j at H
      exact congrArg (B m) H.symm
    · rw [e,Cdegree] at D
      omega
  have C0 : f (C m 0)=C m 1 := by
    have H : (G m).Adj (B m 1) (f (C m 0)) := B0 ▸ f.map_rel_iff.mpr rfl
    have D : (G m).degree (f (C m 0))=2 := (deg_iso m f _).trans (Cdegree m 0)
    rcases e : f (C m 0) with (j|(j|j))
    · exact False.elim (avoid (fun _=>Sum.inr_ne_inl) j e)
    · rw [e,Bdegree] at D
      omega
    · rw [e] at H
      change (1:Fin m)=j at H
      exact congrArg (C m) H.symm
  have edge : (G m).Adj (A m 1) (C m 0) := by change (1:Fin m)=0+1; simp
  have impossible : (G m).Adj (A m 0) (C m 1) := by
    have e := f.map_rel_iff.mpr edge
    rwa [h1,C0] at e
  exact no02 impossible

/-- Translation of all three index sets by the same element. -/
def translateIndex (c : Fin m) : Fin m ≃ Fin m where
  toFun i := i+c
  invFun i := i-c
  left_inv i := add_sub_cancel_right i c
  right_inv i := sub_add_cancel i c

noncomputable def translation (c : Fin m) : G m ≃g G m where
  toEquiv := (translateIndex m c).sumCongr ((translateIndex m c).sumCongr (translateIndex m c))
  map_rel_iff' := by
    rintro (i|(i|i)) (j|(j|j))
    all_goals simp [G,adj,translateIndex,add_right_comm _ c 1]

theorem deletion_isomorphism_for_any_pair (a b : Fin m) :
    Nonempty ((G m).induce {x : V m | x≠A m a} ≃g
      (G m).induce {x : V m | x≠A m b}) := by
  let R : G m ≃g G m := translation m (b-a)
  have r : R (A m a)=A m b := by simp [R,translation,translateIndex,add_comm]
  have p (v : V m) : v≠A m a ↔ R v≠A m b := by
    refine ⟨fun h z=>h (R.injective (z.trans r.symm)),fun h z=>h (z.symm ▸ r)⟩
  refine ⟨⟨R.toEquiv.subtypeEquiv p,?_⟩⟩
  intro i j
  exact R.map_rel_iff

/-- Two vertices on the first clique force that whole clique to be preserved. -/
theorem first_clique_of_two {f : G m ≃g G m} {a b u v : Fin m}
    (_ab : a≠b) (uv : u≠v) (ha : f (A m a)=A m u) (hb : f (A m b)=A m v)
    (i : Fin m) : ∃ j,f (A m i)=A m j := by
  by_cases ia : i=a
  · exact ⟨u,ia.symm ▸ ha⟩
  by_cases ib : i=b
  · exact ⟨v,ib.symm ▸ hb⟩
  have l : (G m).Adj (A m u) (f (A m i)) := ha ▸ f.map_rel_iff.mpr (fun z=>ia z.symm)
  have r : (G m).Adj (A m v) (f (A m i)) := hb ▸ f.map_rel_iff.mpr (fun z=>ib z.symm)
  rcases eq : f (A m i) with (j|(j|j))
  · exact ⟨j,rfl⟩
  · rw [eq] at l r
    change u=j at l
    change v=j at r
    exact False.elim (uv (l.trans r.symm))
  · rw [eq] at l r
    change u=j+1 at l
    change v=j+1 at r
    exact False.elim (uv (l.trans r.symm))

theorem first_clique_only_translations (n : 3≤m) (f : G m ≃g G m)
    (h : ∀ i, ∃ j,f (A m i)=A m j) : ∃ c,∀ i,f (A m i)=A m (i+c) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  choose p hp using h
  have inj : Function.Injective p := by
    intro i j e
    exact Sum.inl.inj (f.injective ((hp i).trans (e ▸ (hp j).symm)))
  have surj := Finite.injective_iff_surjective.mp inj
  have avoid {x : V (k+1)} (h : ∀j,x≠A (k+1) j) (i : Fin (k+1)) : f x≠A (k+1) i := by
    intro q
    obtain ⟨j,eq⟩ := surj i
    exact h j (f.injective (q.trans (eq ▸ (hp j).symm)))
  have Bs (i : Fin (k+1)) : f (B (k+1) i)=B (k+1) (p i) := by
    have H : (G (k+1)).Adj (A (k+1) (p i)) (f (B (k+1) i)) := (hp i) ▸ f.map_rel_iff.mpr rfl
    have D : (G (k+1)).degree (f (B (k+1) i))=(k+1)+1 := (deg_iso (k+1) f _).trans (Bdegree (k+1) i)
    rcases e : f (B (k+1) i) with (j|(j|j))
    · exact False.elim (avoid (fun _=>Sum.inr_ne_inl) j e)
    · rw [e] at H
      change p i=j at H
      exact congrArg (B (k+1)) H.symm
    · rw [e,Cdegree] at D
      omega
  have Cs (i : Fin (k+1)) : f (C (k+1) i)=C (k+1) (p i) := by
    have H : (G (k+1)).Adj (B (k+1) (p i)) (f (C (k+1) i)) := (Bs i) ▸ f.map_rel_iff.mpr rfl
    have D : (G (k+1)).degree (f (C (k+1) i))=2 := (deg_iso (k+1) f _).trans (Cdegree (k+1) i)
    rcases e : f (C (k+1) i) with (j|(j|j))
    · exact False.elim (avoid (fun _=>Sum.inr_ne_inl) j e)
    · rw [e,Bdegree] at D
      omega
    · rw [e] at H
      change p i=j at H
      exact congrArg (C (k+1)) H.symm
  have step (i : Fin (k+1)) : p (i+1)=p i+1 := by
    have E : (G (k+1)).Adj (A (k+1) (i+1)) (C (k+1) i) := rfl
    have F := f.map_rel_iff.mpr E
    rw [hp,Cs] at F
    exact F
  refine ⟨p 0,?_⟩
  intro i
  rw [hp]
  congr 1
  apply Fin.induction (motive:=fun j : Fin (k+1)=>p j=j+p 0)
  · simp
  · intro j ih
    have v : j.succ = (j.castSucc : Fin (k+1))+1 := by
      apply Fin.ext
      rw [Fin.val_add]
      have one : (1:Fin (k+1)).val=1 := by
        change 1%(k+1)=1
        exact Nat.mod_eq_of_lt (by omega)
      rw [one]
      exact (Nat.mod_eq_of_lt j.succ.isLt).symm
    rw [v,step,ih]
    ac_rfl

theorem swap_iff_half_turn (n : 3≤m) {a b : Fin m} (ab : a≠b) :
    (∃ f : G m ≃g G m,f (A m a)=A m b ∧ f (A m b)=A m a) ↔
      (b-a)+(b-a)=0 := by
  constructor
  · rintro ⟨f,ha,hb⟩
    obtain ⟨c,hc⟩ := first_clique_only_translations m n f
      (first_clique_of_two m ab (fun h=>ab h.symm) ha hb)
    have x : a+c=b := Sum.inl.inj ((hc a).symm.trans ha)
    have y : b+c=a := Sum.inl.inj ((hc b).symm.trans hb)
    have z : b-a=c := by rw [←x,add_comm a c,add_sub_cancel_right]
    rw [z]
    apply add_left_cancel (a:=a)
    rw [←add_assoc,x,y,add_zero]
  · intro zero
    let T := translation m (b-a)
    have x : a+(b-a)=b := by rw [add_comm,sub_add_cancel]
    refine ⟨T,?_,?_⟩
    · change A m (a+(b-a))=A m b
      rw [x]
    · change A m (b+(b-a))=A m a
      have y : b+(b-a)=a := calc
        _ = (a+(b-a))+(b-a) := congrArg (·+(b-a)) x.symm
        _ = a := by rw [add_assoc,zero,add_zero]
      exact congrArg (A m) y

theorem order : Fintype.card (V m)=3*m := by
  simp [V]
  omega

theorem connected : (G m).Connected := by
  let : Nonempty (V m) := ⟨A m 0⟩
  have as (i : Fin m) : (G m).Reachable (A m 0) (A m i) := by
    by_cases h : i=0
    · subst i
      exact Reachable.refl _
    · exact (show (G m).Adj (A m 0) (A m i) from fun e=>h e.symm).reachable
  have bs (i : Fin m) : (G m).Reachable (A m 0) (B m i) :=
    (as i).trans (show (G m).Adj (A m i) (B m i) from rfl).reachable
  have reach (x : V m) : (G m).Reachable (A m 0) x := by
    rcases x with (a|(b|c))
    · exact as a
    · exact bs b
    · exact (bs c).trans (show (G m).Adj (B m c) (C m c) from rfl).reachable
  exact ⟨fun a b=>(reach a).symm.trans (reach b)⟩

#print axioms order
#print axioms connected
#print axioms deletion_isomorphism_for_any_pair
#print axioms swap_iff_half_turn
#print axioms deletion_isomorphism
#print axioms no_conjugation
end RotatingFamily
