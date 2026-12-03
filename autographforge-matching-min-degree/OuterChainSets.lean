import OuterConnectedBasis
import ParametricClawFreeChain
import Mathlib.Data.Finset.Sum

namespace OuterChainSets
open SimpleGraph MatchingTotal Finset
open MaximumMatchingAugment.NonplanarOrderRowsFurther
open CubicAttachment.BranchAssembly ClawFreeChain

private theorem outer_join {U V : Type*} (G : SimpleGraph U) (H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] {A : Finset U} {B : Finset V}
    {p : U} {q : V} (hp : p∉A) (hq : q∉B)
    (left : OuterConnected G A) (right : OuterConnected H B) :
    OuterConnected (join G H p q) (A.disjSum B) := by
  constructor
  · rintro (a|b)
    · rcases left.1 a with m|⟨c,m,e⟩
      · exact .inl (inl_mem_disjSum.mpr m)
      · exact .inr ⟨.inl c,inl_mem_disjSum.mpr m,e⟩
    · rcases right.1 b with m|⟨c,m,e⟩
      · exact .inl (inr_mem_disjSum.mpr m)
      · exact .inr ⟨.inr c,inr_mem_disjSum.mpr m,e⟩
  · let J := (join G H p q).induce {x | x∉A.disjSum B}
    let s (a : {x : U // x∉A}) : {x : U⊕V // x∉A.disjSum B} :=
      ⟨.inl a.val,fun h=>a.prop (inl_mem_disjSum.mp h)⟩
    let t (b : {x : V // x∉B}) : {x : U⊕V // x∉A.disjSum B} :=
      ⟨.inr b.val,fun h=>b.prop (inr_mem_disjSum.mp h)⟩
    let L : G.induce {x | x∉A} →g J := ⟨s,fun h=>h⟩
    let R : H.induce {x | x∉B} →g J := ⟨t,fun h=>h⟩
    let p' := s ⟨p,hp⟩
    let q' := t ⟨q,hq⟩
    have pq : J.Adj p' q' := ⟨rfl,rfl⟩
    have point (x : {x : U⊕V // x∉A.disjSum B}) : J.Reachable x p' := by
      obtain ⟨x,hx⟩ := x
      cases x with
      | inl a =>
        have aA : a∉A := fun h=>hx (inl_mem_disjSum.mpr h)
        exact (left.2 ⟨a,aA⟩ ⟨p,hp⟩).map L
      | inr b =>
        have bB : b∉B := fun h=>hx (inr_mem_disjSum.mpr h)
        exact ((right.2 ⟨b,bB⟩ ⟨q,hq⟩).map R).trans pq.reachable.symm
    have : Nonempty ↥({x : U⊕V | x∉A.disjSum B} : Set (U⊕V)) := ⟨p'⟩
    exact ⟨fun x y=>(point x).trans (point y).symm⟩

private theorem outer_with_parent {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n))
    (d : Dominates G D) {r : Fin n} (rD : r∉D)
    (step : ∀ a,a∉D → a=r ∨ ∃ b,b∉D ∧ G.Adj a b ∧ b.val<a.val) :
    OuterConnected G D := by
  refine ⟨d,?_⟩
  let J := G.induce {v | v∉D}
  have track (a : Fin n) (ha : a∉D) : J.Reachable ⟨a,ha⟩ ⟨r,rD⟩ := by
    induction e : a.val using Nat.strong_induction_on generalizing a with
    | h k ih =>
      rcases step a ha with rfl|⟨b,hb,ab,low⟩
      · exact .rfl
      · have d : b.val<k := e ▸ low
        exact (show J.Adj ⟨a,ha⟩ ⟨b,hb⟩ from ab).reachable.trans (ih b.val d b hb rfl)
  have : Nonempty ↥({v : Fin n | v∉D} : Set (Fin n)) := ⟨⟨r,rD⟩⟩
  exact ⟨fun a b=>(track a.val a.prop).trans (track b.val b.prop).symm⟩

def capSet : Finset (Fin 7) := {0,4}
def diamondSet : Finset (Fin 4) := {1}

private theorem capOuter : OuterConnected cap capSet := by
  refine outer_with_parent cap capSet ?_ (r:=1) (by decide) (by decide)
  unfold Dominates
  decide

private theorem diamondOuter : OuterConnected diamond diamondSet := by
  refine outer_with_parent diamond diamondSet ?_ (r:=0) (by decide) (by decide)
  unfold Dominates
  decide

def armSet : (m : ℕ) → Finset (Arm m)
  | 0=>capSet
  | m+1=>diamondSet.disjSum (armSet m)

private theorem armPort (m : ℕ) : port m∉armSet m := by
  cases m with
  | zero => decide
  | succ m => exact fun h=>(by decide : (0:Fin 4)∉diamondSet) (inl_mem_disjSum.mp h)

theorem armOuter (m : ℕ) : OuterConnected (arm m) (armSet m) := by
  induction m with
  | zero => exact capOuter
  | succ m ih =>
    change OuterConnected (join diamond (arm m) 3 (port m)) (diamondSet.disjSum (armSet m))
    exact outer_join diamond (arm m) (by decide : (3:Fin 4)∉diamondSet) (armPort m) diamondOuter ih

private theorem armSize (m : ℕ) : (armSet m).card=m+2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    change (diamondSet.disjSum (armSet m)).card=m+1+2
    rw [card_disjSum,ih,show diamondSet.card=1 by decide]
    omega

def chainSet (m : ℕ) : Finset (Whole m) := capSet.disjSum (armSet m)

theorem chainOuter (m : ℕ) : OuterConnected (chain m) (chainSet m) :=
  outer_join cap (arm m) (by decide : (6:Fin 7)∉capSet) (armPort m) capOuter (armOuter m)

theorem chain_bound (m : ℕ) : outerNumber (chain m)≤m+4 := by
  have eq : (chainSet m).card=m+4 := by
    change (capSet.disjSum (armSet m)).card=m+4
    rw [card_disjSum,armSize,show capSet.card=2 by decide]
    omega
  exact Nat.sInf_le (s:={n | ∃ D : Finset (Whole m),D.card=n ∧ OuterConnected (chain m) D})
    ⟨chainSet m,eq,chainOuter m⟩

#print axioms chain_bound
end OuterChainSets
