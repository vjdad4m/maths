import DagLoopSwitch

open Finset SimpleGraph
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagKelly DagDisconnected

namespace DagOrderedLoopSwitch
set_option maxHeartbeats 2200000

/-- XOR by an arbitrary ordered loop-label template off the diagonal. -/
def toggle (s : Bool→Bool→Bool) (G : Graph n) (a b : Fin n) : Bool :=
  if a=b then G a b else xor (G a b) (s (G a a) (G b b))

theorem toggle_diag (s : Bool→Bool→Bool) (G : Graph n) (a : Fin n) :
    toggle s G a a=G a a := by simp [toggle]

theorem toggle_twice (s : Bool→Bool→Bool) (G : Graph n) :
    toggle s (toggle s G)=G := by
  funext a b
  by_cases d : a=b
  · subst b
    simp only [toggle_diag]
  · unfold toggle
    simp only [d,if_false,if_true]
    cases (G a b) <;> cases (s (G a a) (G b b)) <;> rfl

theorem toggle_iso (s : Bool→Bool→Bool) {G H : Graph n} (e : Iso G H) :
    Iso (toggle s G) (toggle s H) := by
  obtain ⟨f,h⟩ := e
  refine ⟨f,fun a b=>?_⟩
  have q : f a=f b ↔ a=b := f.injective.eq_iff
  by_cases d : a=b <;> simp [toggle,q,←h,d]

theorem toggle_card (s : Bool→Bool→Bool) (G : Graph (n+1)) (p : Fin (n+1)) :
    card (toggle s G) p=toggle s (card G p) := by
  funext a b
  have q : p.succAbove a=p.succAbove b ↔ a=b :=
    (Fin.strictMono_succAbove p).injective.eq_iff
  by_cases d : a=b <;> simp [DagPathSquare.card,toggle,q,d]

theorem toggle_deck (s : Bool→Bool→Bool) {G H : Graph (n+1)} (d : SameDeck G H) :
    SameDeck (toggle s G) (toggle s H) := by
  obtain ⟨π,e⟩ := d
  refine ⟨π,fun p=>?_⟩
  rw [toggle_card,toggle_card]
  exact toggle_iso s (e p)

theorem reconstruct (s : Bool→Bool→Bool) {G H : Graph (n+1)} (hn : 2≤n)
    (d : SameDeck G H) (sep : ¬WeakConnected (toggle s G) univ) : Iso G H := by
  have e := toggle_iso s (DagDisconnected.reconstruct hn (toggle_deck s d) sep)
  rwa [toggle_twice,toggle_twice] at e

private theorem cut_disconnect {G : Graph n} {C : Finset (Fin n)}
    (pos : C.Nonempty) (rem : ((univ : Finset (Fin n))\C).Nonempty)
    (z : NoCross G univ C) : ¬WeakConnected G univ := by
  intro h
  obtain c|c := connected_subset_side (G:=G) (S:=univ) (C:=C) (U:=univ) (by simp) z h
  · obtain ⟨q,m⟩ := rem
    exact (mem_sdiff.mp m).2 (c (mem_univ q))
  · obtain ⟨p,m⟩ := pos
    exact (mem_sdiff.mp (c (mem_univ p))).2 m

/-- The two cross-arc directions may follow different Boolean values, so a
one-way cross arc is allowed when the endpoints have different loop labels. -/
theorem reconstruct_ordered_cut (s : Bool→Bool→Bool) {G H : Graph (n+1)} (hn : 2≤n)
    (d : SameDeck G H) {C : Finset (Fin (n+1))} (pos : C.Nonempty)
    (rem : ((univ : Finset (Fin (n+1)))\C).Nonempty)
    (cut : ∀ a∈C,∀ b∈(univ : Finset (Fin (n+1)))\C,
      G a b=s (G a a) (G b b) ∧ G b a=s (G b b) (G a a)) : Iso G H := by
  apply reconstruct s hn d (cut_disconnect pos rem ?_)
  intro a ha b hb
  have ne : a≠b := fun e=>(mem_sdiff.mp hb).2 (e ▸ ha)
  obtain ⟨x,y⟩ := cut a ha b hb
  unfold toggle
  simp only [if_neg ne,if_neg ne.symm,x,y,Bool.xor_self,true_and]

/-- Example with every separating cut containing a one-way arc. -/
def inward : Graph 3 := fun _a b => decide (b=2)

def intoLoops (u v : Bool) : Bool := !u && v

theorem inward_reconstruct {H : Graph 3} (d : SameDeck inward H) : Iso inward H := by
  let C : Finset (Fin 3) := {2}
  apply reconstruct_ordered_cut intoLoops (by decide : 2≤2) d
    (C:=C) (by decide) (by decide)
  intro a ha b hb
  fin_cases a <;> fin_cases b <;> first | (exfalso; revert ha hb; decide) | decide

theorem inward_not_symmetric_cut {C : Finset (Fin 3)} (pos : C.Nonempty)
    (rem : ((univ : Finset (Fin 3))\C).Nonempty) :
    ¬(∀ a∈C,∀ b∈(univ : Finset (Fin 3))\C, inward a b=inward b a) := by
  intro sy
  by_cases h : (2:Fin 3)∈C
  · obtain ⟨b,hb⟩ := rem
    have ne : b≠2 := fun e=>(mem_sdiff.mp hb).2 (e.symm ▸ h)
    have t := sy 2 h b hb
    simp [inward,ne] at t
  · obtain ⟨a,ha⟩ := pos
    have ne : a≠2 := fun e=>h (e ▸ ha)
    have t := sy a ha 2 (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    simp [inward,ne] at t

#print axioms reconstruct_ordered_cut
#print axioms inward_reconstruct
#print axioms inward_not_symmetric_cut
end DagOrderedLoopSwitch
