import DagDisconnected

open Finset SimpleGraph
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagKelly DagDisconnected

namespace DagLoopSwitch
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

/-- Apply the reciprocal-pair/nonedge swap only when a symmetric rule on the two
loop labels permits it. One-way arcs, including their directions, are unchanged. -/
def switch (s : Bool → Bool → Bool) (G : Graph n) (a b : Fin n) : Bool :=
  if a=b then G a b else if s (G a a) (G b b) then !(G b a) else G a b

theorem switch_diag (s : Bool→Bool→Bool) (G : Graph n) (a : Fin n) :
    switch s G a a=G a a := by simp [switch]

theorem involutive (s : Bool→Bool→Bool) (symm : ∀ x y,s x y=s y x)
    (G : Graph n) : switch s (switch s G)=G := by
  funext a b
  by_cases e : a=b
  · subst b
    simp only [switch_diag]
  · have ne : b≠a := fun h=>e h.symm
    by_cases t : s (G a a) (G b b)=true
    · have q := (symm (G a a) (G b b)).symm.trans t
      simp only [switch,if_neg e,if_neg ne,if_true,if_pos t,if_pos q,Bool.not_not]
    · have q : s (G b b) (G a a)≠true := by rwa [←symm (G a a) (G b b)]
      simp only [switch,if_neg e,if_true,if_neg t]

theorem switch_iso (s : Bool→Bool→Bool) {G H : Graph n} (x : Iso G H) :
    Iso (switch s G) (switch s H) := by
  obtain ⟨e,h⟩ := x
  refine ⟨e,fun a b=>?_⟩
  have eq : e a=e b ↔ a=b := e.injective.eq_iff
  simp only [switch,eq,←h]

theorem switch_card (s : Bool→Bool→Bool) (G : Graph (n+1)) (p : Fin (n+1)) :
    card (switch s G) p=switch s (card G p) := by
  funext a b
  have eq : p.succAbove a=p.succAbove b ↔ a=b :=
    (Fin.strictMono_succAbove p).injective.eq_iff
  by_cases h : a=b
  · simp [DagPathSquare.card,switch,eq,h]
  · by_cases t : s (G (p.succAbove a) (p.succAbove a))
        (G (p.succAbove b) (p.succAbove b)) = true <;>
      simp [DagPathSquare.card,switch,eq,h,t]

theorem switch_deck (s : Bool→Bool→Bool) {G H : Graph (n+1)} (d : SameDeck G H) :
    SameDeck (switch s G) (switch s H) := by
  obtain ⟨π,match_card⟩ := d
  refine ⟨π,fun p=>?_⟩
  rw [switch_card,switch_card]
  exact switch_iso s (match_card p)

theorem reconstruct (s : Bool→Bool→Bool) (symm : ∀ x y,s x y=s y x)
    {G H : Graph (n+1)} (hn : 2≤n) (d : SameDeck G H)
    (sep : ¬WeakConnected (switch s G) univ) : Iso G H := by
  have e := switch_iso s (DagDisconnected.reconstruct hn (switch_deck s d) sep)
  rwa [involutive s symm,involutive s symm] at e

private theorem cross_empty_disconnect {G : Graph n} {C : Finset (Fin n)}
    (pos : C.Nonempty) (rem : ((univ : Finset (Fin n))\C).Nonempty)
    (z : NoCross G univ C) : ¬WeakConnected G univ := by
  intro h
  obtain cut|cut := connected_subset_side (G:=G) (S:=univ) (C:=C) (U:=univ) (by simp) z h
  · obtain ⟨q,m⟩ := rem
    exact (mem_sdiff.mp m).2 (cut (mem_univ q))
  · obtain ⟨p,m⟩ := pos
    exact (mem_sdiff.mp (cut (mem_univ p))).2 m

/-- If every arc across one cut follows a symmetric loop-label rule, the
graph is reconstructible regardless of the arcs within either part. -/
theorem reconstruct_loop_pattern (s : Bool→Bool→Bool) (symm : ∀ x y,s x y=s y x)
    {G H : Graph (n+1)} (hn : 2≤n) (d : SameDeck G H) {C : Finset (Fin (n+1))}
    (pos : C.Nonempty) (rem : ((univ : Finset (Fin (n+1)))\C).Nonempty)
    (cut : ∀ a∈C,∀ b∈(univ : Finset (Fin (n+1)))\C,
       G a b=s (G a a) (G b b) ∧ G b a=s (G a a) (G b b)) : Iso G H := by
  apply reconstruct s symm hn d (cross_empty_disconnect pos rem ?_)
  intro a am b bm
  have ne : a≠b := fun e=>(mem_sdiff.mp bm).2 (e ▸ am)
  obtain ⟨x,y⟩ := cut a am b bm
  have h : s (G b b) (G a a)=s (G a a) (G b b) := symm _ _
  cases q : s (G a a) (G b b) <;>
    simp [switch,ne,ne.symm, show G a b = _ from x.trans q,
      show G b a = _ from y.trans q, h,q]

def sameLoop (a b : Bool) : Bool := decide (a=b)

theorem sameLoop_symm (a b : Bool) : sameLoop a b=sameLoop b a := by
  cases a <;> cases b <;> rfl

/-- A bidirected path on four vertices, with loops at 0 and 1. -/
def examplePath : Graph 4 := fun a b =>
  if a=b then decide (a.val<2) else decide (a.val+1=b.val ∨ b.val+1=a.val)

theorem example_switch_disconnected : ¬WeakConnected (switch sameLoop examplePath) univ := by
  let S : Finset (Fin 4) := {0,3}
  have l : S.Nonempty := ⟨0,by decide⟩
  have r : ((univ : Finset (Fin 4))\S).Nonempty := ⟨1,by decide⟩
  apply cross_empty_disconnect l r
  intro a ha b hb
  fin_cases a <;> fin_cases b <;> first | (exfalso; revert ha hb; decide) | decide

private theorem connected_of_root {G : Graph 4} {r : Fin 4}
    (reach : ∀ i,(weakSimple G).Reachable r i) : WeakConnected G univ :=
  (weak_univ_iff G).mpr ⟨fun a b=>(reach a).symm.trans (reach b)⟩

theorem example_connected : WeakConnected examplePath univ := by
  apply connected_of_root (r:=0)
  have a : (weakSimple examplePath).Reachable 0 1 := Adj.reachable (by
    change (0:Fin 4)≠1 ∧ (examplePath 0 1=true ∨ examplePath 1 0=true)
    decide)
  have b : (weakSimple examplePath).Reachable 1 2 := Adj.reachable (by
    change (1:Fin 4)≠2 ∧ (examplePath 1 2=true ∨ examplePath 2 1=true)
    decide)
  have c : (weakSimple examplePath).Reachable 2 3 := Adj.reachable (by
    change (2:Fin 4)≠3 ∧ (examplePath 2 3=true ∨ examplePath 3 2=true)
    decide)
  intro i
  fin_cases i
  · exact Reachable.rfl
  · exact a
  · exact a.trans b
  · exact (a.trans b).trans c

theorem example_uniform_swap_connected :
    WeakConnected (switch (fun _ _ => true) examplePath) univ := by
  let G := switch (fun _ _ => true) examplePath
  change WeakConnected G univ
  apply connected_of_root (r:=0)
  have a : (weakSimple G).Reachable 0 2 := Adj.reachable (by
    change (0:Fin 4)≠2 ∧ (G 0 2=true ∨ G 2 0=true)
    decide)
  have b : (weakSimple G).Reachable 0 3 := Adj.reachable (by
    change (0:Fin 4)≠3 ∧ (G 0 3=true ∨ G 3 0=true)
    decide)
  have c : (weakSimple G).Reachable 3 1 := Adj.reachable (by
    change (3:Fin 4)≠1 ∧ (G 3 1=true ∨ G 1 3=true)
    decide)
  intro i
  fin_cases i
  · exact Reachable.rfl
  · exact b.trans c
  · exact a
  · exact b

#print axioms reconstruct_loop_pattern
#print axioms example_switch_disconnected
#print axioms example_connected
#print axioms example_uniform_swap_connected
end DagLoopSwitch
