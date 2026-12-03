import DagDisconnected

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagKelly DagDisconnected

namespace DagReciprocalJoin
set_option maxHeartbeats 2500000

/-- Exchange reciprocal pairs and nonedges; keep one-way arcs unchanged. -/
def dual (G : Graph n) (a b : Fin n) : Bool :=
  if a=b then G a b else !(G b a)

theorem dual_dual (G : Graph n) : dual (dual G)=G := by
  funext a b
  by_cases e : a=b
  · subst b
    simp [dual]
  · have ne : b≠a := fun h=>e h.symm
    simp [dual,e,ne]

theorem dual_iso {G H : Graph n} (x : Iso G H) : Iso (dual G) (dual H) := by
  obtain ⟨e,h⟩ := x
  refine ⟨e,fun a b=>?_⟩
  have eq : e a=e b ↔ a=b := e.injective.eq_iff
  simp [dual,eq,h]

theorem dual_card (G : Graph (n+1)) (p : Fin (n+1)) :
    card (dual G) p=dual (card G p) := by
  funext a b
  have eq : p.succAbove a=p.succAbove b ↔ a=b := (Fin.strictMono_succAbove p).injective.eq_iff
  simp [DagPathSquare.card,dual,eq]

theorem dual_deck {G H : Graph (n+1)} (d : SameDeck G H) :
    SameDeck (dual G) (dual H) := by
  obtain ⟨π,match_card⟩ := d
  refine ⟨π,fun p=>?_⟩
  rw [dual_card,dual_card]
  exact dual_iso (match_card p)

theorem reconstruct {G H : Graph (n+1)} (hn : 2≤n) (d : SameDeck G H)
    (g : ¬WeakConnected (dual G) univ) : Iso G H := by
  have e := dual_iso (DagDisconnected.reconstruct hn (dual_deck d) g)
  rwa [dual_dual,dual_dual] at e

private theorem cross_empty_disconnect {G : Graph n} {C : Finset (Fin n)}
    (pos : C.Nonempty) (rem : ((univ : Finset (Fin n))\C).Nonempty)
    (z : NoCross G univ C) : ¬WeakConnected G univ := by
  intro h
  obtain cut|cut := connected_subset_side (G:=G) (S:=univ) (C:=C) (U:=univ) (by simp) z h
  · obtain ⟨q,m⟩ := rem
    exact (mem_sdiff.mp m).2 (cut (mem_univ q))
  · obtain ⟨p,m⟩ := pos
    exact (mem_sdiff.mp (cut (mem_univ p))).2 m

/-- Any digraph obtained by joining two nonempty parts by all arcs in both
directions across the cut is reconstructible, even with arbitrary internal arcs. -/
theorem reconstruct_reciprocal_join {G H : Graph (n+1)} (hn : 2≤n) (d : SameDeck G H)
    {C : Finset (Fin (n+1))} (pos : C.Nonempty)
    (rem : ((univ : Finset (Fin (n+1)))\C).Nonempty)
    (join : ∀ a∈C,∀ b∈(univ : Finset (Fin (n+1)))\C,G a b=true ∧ G b a=true) :
    Iso G H := by
  apply reconstruct hn d (cross_empty_disconnect pos rem ?_)
  intro a am b bm
  have ne : a≠b := fun e=>(mem_sdiff.mp bm).2 (e ▸ am)
  have z := join a am b bm
  simp [dual,ne,ne.symm,z.1,z.2]

#print axioms reconstruct_reciprocal_join
end DagReciprocalJoin
