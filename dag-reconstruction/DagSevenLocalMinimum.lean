import DagSevenAdjacentSwap

open DagPathSquare
namespace DagSeven

def swapAdjacent (i : Fin 6) : Equiv.Perm (Fin 7) := Equiv.swap i.castSucc i.succ

def lowerSwapMask (m : Mask) (i : Fin 6) : Mask :=
  pack (rename (graph m) (swapAdjacent i))

def IsLocalMinimum (m : Mask) : Prop :=
  ∀ i : Fin 6, graph m i.castSucc i.succ=false → m≤lowerSwapMask m i

theorem lower_swap_iso (m : Mask) (i : Fin 6) (miss : graph m i.castSucc i.succ=false) :
    Iso (graph m) (graph (lowerSwapMask m i)) := by
  have sw : Forward (rename (graph m) (swapAdjacent i)) :=
    adjacent_swap_preserves_forward (graph_forward m) rfl miss
  rw [lowerSwapMask,unpack _ sw]
  refine ⟨swapAdjacent i,fun a b=>?_⟩
  simp only [rename,swapAdjacent,Equiv.swap_apply_self]

theorem local_minima_suffice (decodeKey : Nat→Mask)
    (cert : ∀ m : Mask, IsLocalMinimum m → Iso (graph m) (graph (decodeKey (key (graph m)))))
    (m : Mask) : Iso (graph m) (graph (decodeKey (key (graph m)))) := by
  classical
  induction m using Fin.strong_induction_on with
  | h m ih =>
    by_cases low : IsLocalMinimum m
    · exact cert m low
    · unfold IsLocalMinimum at low
      push Not at low
      obtain ⟨i,miss,lt⟩ := low
      have iso := lower_swap_iso m i miss
      have same := key_eq (sameDeck_of_iso iso)
      obtain ⟨p,hp⟩ := iso
      obtain ⟨q,hq⟩ := ih (lowerSwapMask m i) lt
      rw [←same] at hq
      exact ⟨p.trans q,fun u v=>(hp u v).trans (hq _ _)⟩

#print axioms local_minima_suffice
end DagSeven
