import PrismTotalCover
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

namespace TriangleNecklace
open Finset SimpleGraph ClawFreeTree CompleteCycle
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false

abbrev B (k : ℕ) := Fin (k+1)×Bool
abbrev V (k : ℕ) := B k×Fin 3

def cross {k : ℕ} : V k→V k
  | ((i,b),j)=>((if j=2 then if b then i-1 else i+1 else i,!b),j)

theorem cross_side {k : ℕ} (x : V k) : (cross x).1.2=(!x.1.2) := by
  rcases x with ⟨⟨i,b⟩,j⟩
  rfl
theorem cross_port {k : ℕ} (x : V k) : (cross x).2=x.2 := by
  rcases x with ⟨⟨i,b⟩,j⟩
  rfl
theorem cross_invol {k : ℕ} : Function.Involutive (cross (k:=k)) := by
  rintro ⟨⟨i,b⟩,j⟩
  cases b <;> by_cases e : j=2 <;> simp [cross,e]
theorem cross_distinct_base {k : ℕ} (x : V k) : (cross x).1≠x.1 := by
  intro e
  have h := congrArg Prod.snd e
  rw [cross_side] at h
  exact (by decide : ∀ b : Bool,(!b)≠b) _ h

def G (k : ℕ) : SimpleGraph (V k) where
  Adj a b := a≠b ∧ (a.1=b.1 ∨ cross a=b)
  symm := ⟨fun a _ e=>⟨e.1.symm,e.2.elim
    (fun s=>Or.inl s.symm) (fun s=>Or.inr (s ▸ cross_invol a))⟩⟩
  loopless := ⟨fun _ e=>e.1 rfl⟩
instance (k : ℕ) : DecidableRel (G k).Adj := fun a b=>
  inferInstanceAs (Decidable (a≠b ∧ (a.1=b.1 ∨ cross a=b)))

theorem inside {k : ℕ} (p : B k) (a b : Fin 3) (ne : a≠b) :
    (G k).Adj (p,a) (p,b) := ⟨fun e=>ne (congrArg Prod.snd e),Or.inl rfl⟩
theorem across {k : ℕ} (x : V k) : (G k).Adj x (cross x) :=
  ⟨fun e=>cross_distinct_base x (congrArg Prod.fst e.symm),Or.inr rfl⟩

private def oneTriangle {k : ℕ} (p : B k) : Fin 3 ↪ V k :=
  ⟨fun i=>(p,i),fun _ _ e=>congrArg Prod.snd e⟩

theorem neighbors {k : ℕ} (x : V k) :
    (G k).neighborFinset x =
      insert (cross x) (((univ : Finset (Fin 3)).erase x.2).map (oneTriangle x.1)) := by
  ext y
  rw [(G k).mem_neighborFinset x y,mem_insert,mem_map]
  constructor
  · rintro ⟨nx,nx'|ext⟩
    · refine Or.inr ⟨y.2,mem_erase.mpr ⟨?_,mem_univ _⟩,?_⟩
      · exact fun e=>nx (Prod.ext nx' e.symm)
      · exact Prod.ext nx' rfl
    · exact Or.inl ext.symm
  · rintro (rfl|⟨i,im,e⟩)
    · exact across x
    · have j := (mem_erase.mp im).1
      have yb : y.1=x.1 := (congrArg (fun v : V k=>v.1) e).symm
      have yp : i=y.2 := congrArg (fun v : V k=>v.2) e
      exact ⟨fun q=>j (yp.trans (congrArg Prod.snd q.symm)),Or.inl yb.symm⟩

theorem cubic {k : ℕ} (x : V k) : (G k).degree x=3 := by
  rw [←card_neighborFinset_eq_degree,neighbors,card_insert_of_notMem,card_map,card_erase_of_mem (mem_univ _)]
  · decide
  · intro e
    obtain ⟨i,_,q⟩ := mem_map.mp e
    exact cross_distinct_base x (congrArg (fun v : V k=>v.1) q).symm

private theorem neigh_not_adj {k : ℕ} (x y : V k)
    (base : x.1=y.1) (ne : x≠y) : ¬(G k).Adj (cross x) y := by
  rintro ⟨_,h|h⟩
  · exact cross_distinct_base x (h.trans base.symm)
  · exact ne ((cross_invol x).symm.trans h)

theorem k4_free (k : ℕ) : (G k).CliqueFree 4 := by
  intro S q
  obtain ⟨x,hx⟩ := card_pos.mp (by rw [q.card_eq]; decide : 0<S.card)
  have incl : S.erase x⊆(G k).neighborFinset x := by
    intro y hy
    obtain ⟨ne,ym⟩ := mem_erase.mp hy
    exact ((G k).mem_neighborFinset x y).mpr (q.isClique hx ym ne.symm)
  have eq := eq_of_subset_of_card_le incl (by rw [card_neighborFinset_eq_degree,cubic,card_erase_of_mem hx,q.card_eq])
  have edge : cross x∈(G k).neighborFinset x := ((G k).mem_neighborFinset _ _).mpr (across x)
  let y : V k := (x.1,x.2+1)
  have ne : x≠y := by
    intro he
    have kq := congrArg (fun v : V k=>v.2) he
    have bad : ∀ j : Fin 3,j≠j+1 := by decide +kernel
    exact bad _ kq
  have yedge : y∈(G k).neighborFinset x :=
    ((G k).mem_neighborFinset _ _).mpr ⟨ne,Or.inl rfl⟩
  rw [←eq] at edge yedge
  have z : cross x≠y := by
    intro e
    have ep : (cross x).1=y.1 := congrArg (fun z : V k=>z.1) e
    exact cross_distinct_base x ep
  exact neigh_not_adj x y rfl ne (q.isClique (mem_erase.mp edge).2 (mem_erase.mp yedge).2 z)

def key {k : ℕ} (i : Fin (k+1)) (b : Bool) (j : Fin 3) : V k := ((i,b),j)
private theorem reach_within {k : ℕ} (p : B k) (a b : Fin 3) :
    (G k).Reachable (p,a) (p,b) := by
  by_cases h : a=b
  · subst b; exact .rfl
  · exact (inside p a b h).reachable

private theorem local_reach {k : ℕ} (i : Fin (k+1)) (b : Bool) (j : Fin 3) :
    (G k).Reachable (key i false 0) (key i b j) := by
  cases b
  · exact reach_within (i,false) 0 j
  · have e : (G k).Adj (key i false 0) (key i true 0) := across _
    exact e.reachable.trans (reach_within (i,true) 0 j)

private theorem hop {k : ℕ} (i : Fin (k+1)) :
    (G k).Reachable (key i false 0) (key (i+1) false 0) := by
  have e : (G k).Adj (key i false 2) (key (i+1) true 2) := across _
  exact (local_reach i false 2).trans (e.reachable.trans (local_reach (i+1) true 2).symm)

theorem connected (k : ℕ) : (G k).Connected := by
  have lvl (j : ℕ) : ∀ i : Fin (k+1), i.val=j →
      (G k).Reachable (key 0 false 0) (key i false 0) := by
    induction j with
    | zero =>
      intro i e
      have h : i=0 := Fin.ext e
      subst i
      exact .rfl
    | succ j ih =>
      intro i e
      let p : Fin (k+1) := ⟨j,by have :=i.isLt; omega⟩
      have t : p+1=i := by
        apply Fin.ext
        rw [Fin.val_add,Fin.val_one']
        change (j+1%(k+1))%(k+1)=i.val
        have u : 1<k+1 := by have :=i.isLt; omega
        rw [Nat.mod_eq_of_lt u,Nat.mod_eq_of_lt (by have :=i.isLt; omega)]
        exact e.symm
      exact (ih p rfl).trans (t ▸ hop p)
  have h (v : V k) : (G k).Reachable (key 0 false 0) v := by
    rcases v with ⟨⟨i,b⟩,j⟩
    exact (lvl i.val i rfl).trans (local_reach i b j)
  exact ⟨fun a b=>(h a).symm.trans (h b)⟩

#print axioms cubic
#print axioms k4_free
#print axioms connected
end TriangleNecklace
