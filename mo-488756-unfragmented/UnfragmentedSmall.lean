import UnfragmentedFourObstruction
import Mathlib.Data.Fintype.Fin

/-! Small sets, the sharpness of the four-point bound, and a local recognizer. -/
namespace UnfragmentedSets
open Finset
set_option linter.unusedSectionVars false

variable {X W : Type*} [DecidableEq X] [LinearOrder W]
variable (w : X→X→W)

theorem singleton_fragmented (a : X) : Fragmented (·≤·) w {a} := by
  have h : Removable (·≤·) w (insert a ∅) a := by
    intro y hy ny
    simp at hy
    exact (ny hy).elim
  simpa only [insert_empty_eq] using
    (Fragmented.insert (notMem_empty a) h (Fragmented.empty (le:=(·≤·)) (w:=w)))

theorem pair_fragmented {a b : X} (ab : a≠b) : Fragmented (·≤·) w {a,b} := by
  refine Fragmented.insert (fun h=>ab (mem_singleton.mp h)) ?_ (singleton_fragmented w b)
  intro _ _ _ x hx na y hy nb xy
  simp only [mem_insert,mem_singleton] at hx hy
  exact (xy ((hx.resolve_left na).trans (hy.resolve_left nb).symm)).elim

private theorem triple_opposite_largest {a b c : X} (sym : SymmetricWeights w)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (ub : w a b≤w b c) (uc : w a c≤w b c) :
    Fragmented (·≤·) w {a,b,c} := by
  refine Fragmented.insert (by simp [ab,ac]) ?_ (pair_fragmented w bc)
  intro y hy ny x hx nx z hz nz no
  have mem (t : X) (ht : t∈({a,b,c} : Finset X)) (vt : t≠a) : t=b∨t=c := by
    simp only [mem_insert,mem_singleton] at ht
    exact ht.resolve_left vt
  rcases mem x hx nx with xB|xC <;> rcases mem z hz nz with zB|zC
  · exact (no (xB.trans zB.symm)).elim
  · rw [xB,zC]
    rcases mem y hy ny with yB|yC
    · simpa [yB] using ub
    · simpa [yC] using uc
  · rw [xC,zB,sym c b]
    rcases mem y hy ny with yB|yC
    · simpa [yB] using ub
    · simpa [yC] using uc
  · exact (no (xC.trans zC.symm)).elim

theorem triple_fragmented (sym : SymmetricWeights w) {a b c : X}
    (ab : a≠b) (ac : a≠c) (bc : b≠c) : Fragmented (·≤·) w {a,b,c} := by
  rcases le_total (w a b) (w b c) with x|x
  · rcases le_total (w a c) (w b c) with y|y
    · exact triple_opposite_largest w sym ab ac bc x y
    · have h := triple_opposite_largest w sym ab.symm bc ac
        (show w b a≤w a c by rw [sym b a]; exact x.trans y) y
      have e : ({b,a,c} : Finset X)={a,b,c} := insert_comm _ _ _
      exact e ▸ h
  · rcases le_total (w a c) (w a b) with y|y
    · have h := triple_opposite_largest w sym ac.symm bc.symm ab
        (show w c a≤w a b by rwa [sym c a])
        (show w c b≤w a b by rwa [sym c b])
      have e : ({c,a,b} : Finset X)={a,b,c} := by ext t; simp; tauto
      exact e ▸ h
    · have h := triple_opposite_largest w sym ab.symm bc ac
        (show w b a≤w a c by rwa [sym b a]) (x.trans y)
      have e : ({b,a,c} : Finset X)={a,b,c} := insert_comm _ _ _
      exact e ▸ h

theorem small_fragmented (sym : SymmetricWeights w) {s : Finset X} (size : s.card≤3) :
    Fragmented (·≤·) w s := by
  by_cases h0 : s.card=0
  · rw [card_eq_zero.mp h0]
    exact .empty
  · by_cases h1 : s.card=1
    · obtain ⟨a,rfl⟩ := card_eq_one.mp h1
      exact singleton_fragmented w a
    · by_cases h2 : s.card=2
      · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp h2
        exact pair_fragmented w ab
      · obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp (show s.card=3 by omega)
        exact triple_fragmented w sym ab ac bc

theorem four_fragmented_iff_move (sym : SymmetricWeights w) {s : Finset X} (size : s.card=4) :
    Fragmented (·≤·) w s ↔ ∃ x∈s,Removable (·≤·) w s x := by
  constructor
  · intro h
    cases h with
    | empty => simp at size
    | @insert t x _ r _ => exact ⟨x,mem_insert_self _ _,r⟩
  · rintro ⟨x,xs,r⟩
    have eq : insert x (s.erase x)=s := insert_erase xs
    have i : Removable (·≤·) w (insert x (s.erase x)) x :=
      (congrArg (fun t=>Removable (·≤·) w t x) eq).mpr r
    have h := card_erase_add_one xs
    exact eq ▸ Fragmented.insert (notMem_erase x s) i (small_fragmented w sym (by omega))

/-- A set is fragmented exactly when each four-subset has a possible first move. -/
theorem fragmented_iff_local_moves (sym : SymmetricWeights w) (inj : DistinctWeights w)
    (s : Finset X) : Fragmented (·≤·) w s ↔
      ∀ t⊆s,t.card=4→∃ x∈t,Removable (·≤·) w t x := by
  constructor
  · intro h t sub n
    exact (four_fragmented_iff_move w sym n).mp (h.subset sub)
  · intro forallMove
    by_contra h
    obtain ⟨t,ts,n,bad⟩ := (unfragmented_iff_four w sym inj).mp h
    exact bad ((four_fragmented_iff_move w sym n).mpr (forallMove t ts n))

def exampleWeights (a b : Fin 4) : ℕ :=
  if (min a.val b.val,max a.val b.val)=(0,1) then 0
  else if (min a.val b.val,max a.val b.val)=(2,3) then 1
  else 2+4*(min a.val b.val)+max a.val b.val

theorem four_is_sharp :
    SymmetricWeights exampleWeights ∧ DistinctWeights exampleWeights ∧
    ¬Fragmented (·≤·) exampleWeights (univ : Finset (Fin 4)) ∧
    ∀ s : Finset (Fin 4),s.card≤3→Fragmented (·≤·) exampleWeights s := by
  have hsym : SymmetricWeights exampleWeights := by
    change ∀ a b : Fin 4,exampleWeights a b=exampleWeights b a
    decide
  have hinj : DistinctWeights exampleWeights := by
    change ∀ a b c d : Fin 4,a≠b→c≠d→exampleWeights a b=exampleWeights c d→_
    decide
  have ex : Four (0 : Fin 4) 1 2 3=univ := by decide
  refine ⟨hsym,hinj,?_,fun _ sz=>small_fragmented exampleWeights hsym sz⟩
  rw [←ex]
  exact two_disjoint_low exampleWeights (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms fragmented_iff_local_moves
#print axioms four_is_sharp
end UnfragmentedSets
