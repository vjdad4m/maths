import CubicHubTreeMatching

namespace CubicHubTreeModel
open Finset SimpleGraph ClawFreeTree
open private edge_iff from MatchingTotal
open private classification part_half from CubicHubTreeMatching
open scoped BigOperators
set_option maxHeartbeats 1700000
set_option linter.unusedSimpArgs false

noncomputable section
local instance (t : ℕ) : DecidableEq (V t) := Classical.decEq _

abbrev Slot (t : ℕ) := Hub t ⊕ (Fin t ⊕ (Leaf t × Fin 4))

def assigned {t : ℕ} : Hub t→Leaf t
  | .inl v => .inl (.inl v)
  | .inr v => .inr (v,false)

private theorem assigned_ok {t : ℕ} (x : Hub t) : leafHub (assigned x)=x := by
  cases x <;> rfl

def capLeft : Fin 4→Fin 9
  | 0 => 0
  | 1 => 3
  | 2 => 6
  | _ => 5

def capRight : Fin 4→Fin 9
  | 0 => 1
  | 1 => 4
  | 2 => 7
  | _ => 8

private theorem cap_edge : ∀ i,localAdj (capLeft i) (capRight i) := by decide +kernel

private def localKey : Fin 9→Fin 4
  | 0 | 1 => 0
  | 3 | 4 => 1
  | 6 | 7 => 2
  | _ => 3

private theorem local_keys : ∀ i,
    capLeft i≠2 ∧ capRight i≠2 ∧ localKey (capLeft i)=i ∧ localKey (capRight i)=i :=
  by decide +kernel

def left {t : ℕ} : Slot t→V t
  | .inl x => .inl x
  | .inr (.inl c) => tri c 0
  | .inr (.inr (c,i)) => leaf c (capLeft i)

def right {t : ℕ} : Slot t→V t
  | .inl x => leaf (assigned x) 2
  | .inr (.inl c) => tri c 1
  | .inr (.inr (c,i)) => leaf c (capRight i)

def paired {t : ℕ} (i : Slot t) : Finset (V t) := {left i,right i}

private def slotKey {t : ℕ} : V t→Slot t
  | .inl x => .inl x
  | .inr (.inl (c,_)) => .inr (.inl c)
  | .inr (.inr (c,p)) =>
    if p=2 then .inl (leafHub c) else .inr (.inr (c,localKey p))

private theorem left_key {t : ℕ} (i : Slot t) : slotKey (left i)=i := by
  rcases i with h|c|⟨c,p⟩
  · rfl
  · rfl
  · simp [slotKey,left,leaf,(local_keys p).1,(local_keys p).2.2.1]

private theorem right_key {t : ℕ} (i : Slot t) : slotKey (right i)=i := by
  rcases i with h|c|⟨c,p⟩
  · simp [slotKey,right,leaf,assigned_ok]
  · rfl
  · simp [slotKey,right,leaf,(local_keys p).2.1,(local_keys p).2.2.2]

private theorem unique_slot {t : ℕ} {v : V t} {i : Slot t} (h : v∈paired i) : slotKey v=i := by
  rcases (by simpa [paired] using h : v=left i ∨ v=right i) with e|e
  · exact e.symm ▸ left_key i
  · exact e.symm ▸ right_key i

private theorem chosen_edges {t : ℕ} (i : Slot t) : (G t).Adj (left i) (right i) := by
  rcases i with h|c|⟨c,p⟩
  · exact ⟨(assigned_ok h).symm,rfl⟩
  · exact inner_tri c (by decide : (0:Fin 3)≠1)
  · exact ⟨rfl,cap_edge p⟩

theorem matching_exact (t : ℕ) : matchingNumber (G t)=15*t+13 := by
  apply le_antisymm (matching_bound t)
  let M := (univ : Finset (Slot t)).image paired
  have count : M.card=15*t+13 := by
    have inj : Function.Injective (paired (t:=t)) := by
      intro i j eq
      have a : left i∈paired i := mem_insert_self _ _
      have b : left i∈paired j := eq ▸ a
      exact (unique_slot a).symm.trans (unique_slot b)
    rw [show M.card=((univ : Finset (Slot t)).image paired).card from rfl,
      card_image_of_injective _ inj,card_univ]
    simp [Slot,Hub,Fintype.card_sum,Fintype.card_prod,leaves_card]
    omega
  have sub : M⊆MatchingTotal.edges (G t) := by
    intro p h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (edge_iff (G t) _).mpr ⟨_,_,chosen_edges i,rfl⟩
  have m : MatchingTotal.Matching M := by
    intro p ph q qh ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp ph
    obtain ⟨j,_,rfl⟩ := mem_image.mp qh
    apply Finset.disjoint_left.mpr
    intro w a b
    exact ne (congrArg paired ((unique_slot a).symm.trans (unique_slot b)))
  let A : Set ℕ := {k|∃ M : MatchingTotal.Family (V t),M⊆MatchingTotal.edges (G t) ∧ MatchingTotal.Matching M ∧ M.card=k}
  have bdd : BddAbove A := by
    refine ⟨15*t+13,?_⟩
    rintro _ ⟨P,ps,pm,rfl⟩
    have q := MatchingSeparatorPacking.cap (G t) (hubs t) piece classification P ps pm
    rw [hubs_card,part_half] at q
    omega
  exact le_csSup bdd ⟨M,sub,m,count⟩

#print axioms matching_exact
end
end CubicHubTreeModel
