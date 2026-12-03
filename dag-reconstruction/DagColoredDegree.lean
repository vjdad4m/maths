import DagArcCount
import Mathlib.Data.Fintype.Option

open Finset
open scoped BigOperators
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails
open private offdiag from DagJointDegree

namespace DagColoredDegree
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {C V W : Type} [Fintype C] [DecidableEq C] [DecidableEq V] [DecidableEq W]

def fiber (E : V→V→Option C) (S : Finset V) (v : V) (x : Option C) : Finset V :=
  (S.erase v).filter (fun w=>E v w=x)

def vec (E : V→V→Option C) (S : Finset V) (v : V) (c : C) : ℕ :=
  (fiber E S v (some c)).card

def mass (x : C→ℕ) := ∑ c,x c

def down (x : C→ℕ) (c : C) (j : C) : ℕ := if j=c then x j-1 else x j

def up (x : C→ℕ) (c : C) (j : C) : ℕ := if j=c then x j+1 else x j

theorem vec_of_delete_none (E : V→V→Option C) (S : Finset V) (v p : V)
    (h : E v p=none) : vec E (S.erase p) v=vec E S v := by
  funext c
  unfold vec fiber
  rw [erase_right_comm,filter_erase]
  rw [erase_eq_of_notMem (by simp [h])]

theorem vec_of_delete_some (E : V→V→Option C) (S : Finset V) (v p : V)
    (c : C) (h : p∈fiber E S v (some c)) :
    vec E (S.erase p) v=down (vec E S v) c := by
  have color := (mem_filter.mp h).2
  funext j
  unfold vec fiber down
  rw [erase_right_comm,filter_erase]
  by_cases jc : j=c
  · subst j
    rw [if_pos rfl,card_erase_of_mem (show p∈(S.erase v).filter (fun w=>E v w=some c) from h)]
  · rw [if_neg jc,erase_eq_of_notMem (by simp [color,Ne.symm jc])]

theorem mass_eq (E : V→V→Option C) (S : Finset V) (v : V) :
    mass (vec E S v)=((S.erase v).filter (fun w=>E v w≠none)).card := by
  let T : Finset (Option C) := univ.map ⟨some,Option.some_injective _⟩
  have eq := sum_card_fiberwise_eq_card_filter (S.erase v) T (E v)
  simp only [T,sum_map,Function.Embedding.coeFn_mk,mem_map,mem_univ,true_and] at eq
  unfold mass vec fiber
  rw [eq]
  congr 1
  ext p
  cases h : E v p <;> simp [h]

theorem none_count (E : V→V→Option C) (S : Finset V) (v : V) :
    (fiber E S v none).card=(S.erase v).card-mass (vec E S v) := by
  rw [mass_eq]
  let N := (S.erase v).filter (fun w=>E v w≠none)
  have eq : fiber E S v none=(S.erase v)\N := by
    ext p
    simp only [fiber,N,mem_filter,mem_sdiff]
    tauto
  rw [eq,card_sdiff_of_subset (filter_subset _ _)]

theorem transform_one {M : Type} [AddCommMonoid M]
    (E : V→V→Option C) (S : Finset V) (v : V) (f : (C→ℕ)→M) :
    (∑ p∈S.erase v,f (vec E (S.erase p) v))=
     ((S.erase v).card-mass (vec E S v)) • f (vec E S v) +
     ∑ c, (vec E S v c) • f (down (vec E S v) c) := by
  classical
  rw [←sum_fiberwise (S.erase v) (E v)]
  have one : (∑ p∈fiber E S v none,f (vec E (S.erase p) v))=
      ((S.erase v).card-mass (vec E S v)) • f (vec E S v) := by
    rw [←none_count,←sum_const]
    apply sum_congr rfl
    intro p hp
    rw [vec_of_delete_none E S v p (mem_filter.mp hp).2]
  have many (c : C) : (∑ p∈fiber E S v (some c),f (vec E (S.erase p) v))=
      (vec E S v c) • f (down (vec E S v) c) := by
    change _=(fiber E S v (some c)).card • f (down (vec E S v) c)
    rw [←sum_const]
    apply sum_congr rfl
    intro p hp
    rw [vec_of_delete_some E S v p c hp]
  change (∑ j : Option C,∑ p∈fiber E S v j,f (vec E (S.erase p) v))=_
  rw [Fintype.sum_option,one]
  simp_rw [many]

theorem deletion_transform {M : Type} [AddCommMonoid M] (E : Fin (n+1)→Fin (n+1)→Option C)
    (f : (C→ℕ)→M) :
    (∑ p : Fin (n+1),∑ v∈univ.erase p,f (vec E (univ.erase p) v))=
      ∑ v : Fin (n+1), ((n-mass (vec E univ v)) • f (vec E univ v) +
        ∑ c,vec E univ v c • f (down (vec E univ v) c)) := by
  rw [offdiag]
  apply sum_congr rfl
  intro v _
  rw [transform_one]
  simp

#print axioms deletion_transform
end DagColoredDegree
