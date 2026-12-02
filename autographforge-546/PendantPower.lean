import PendantChain
import PowerBurn
import Mathlib.Data.Fintype.Option

namespace BurningForts
open Finset SimpleGraph PowerBurn
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {m : ℕ}

private theorem twin4_slots : ∀ a : Fin 6,localAdj a 4→a=3∨a=5 := by decide
private theorem twin5_slots : ∀ a : Fin 6,localAdj a 5→a=3∨a=4 := by decide
private theorem at0_slots : ∀ a : Fin 6,localAdj 0 a→a=1∨a=2 := by decide
private theorem at1_slots : ∀ a : Fin 6,localAdj 1 a→a=0∨a=2 := by decide
private theorem to0_slots : ∀ a : Fin 6,localAdj a 0→a=1∨a=2 := by decide
private theorem to1_slots : ∀ a : Fin 6,localAdj a 1→a=0∨a=2 := by decide

private theorem to4 {i : Fin m} {u : V m} (e : (G m).Adj u (i,4)) :
    u=(i,3) ∨ u=(i,5) := by
  obtain ⟨j,a⟩ := u
  rcases e with ⟨eq,h⟩|⟨_,_,h⟩|⟨_,_,h⟩
  · have E : j=i := eq
    subst j
    rcases twin4_slots a h with rfl|rfl <;> simp
  · cases h
  · cases h

private theorem to5 {i : Fin m} {u : V m} (e : (G m).Adj u (i,5)) :
    u=(i,3) ∨ u=(i,4) := by
  obtain ⟨j,a⟩ := u
  rcases e with ⟨eq,h⟩|⟨_,_,h⟩|⟨_,_,h⟩
  · have E : j=i := eq
    subst j
    rcases twin5_slots a h with rfl|rfl <;> simp
  · cases h
  · cases h

private theorem private_fort (S : Finset (V m)) (i : Fin m)
    (miss : ∀ u∈S,u.1=i → u.2.val<3) :
    ∀ t,¬Observed (G m) S t (i,4) ∧ ¬Observed (G m) S t (i,5) := by
  intro t
  induction t with
  | zero =>
    have n3 : (i,(3:Fin 6))∉S := fun t=>by have E := miss _ t rfl; contradiction
    have n4 : (i,(4:Fin 6))∉S := fun t=>by have E := miss _ t rfl; contradiction
    have n5 : (i,(5:Fin 6))∉S := fun t=>by have E := miss _ t rfl; contradiction
    constructor
    · rintro (e|⟨u,eu,adj⟩)
      · exact n4 e
      · rcases to4 adj with rfl|rfl
        · exact n3 eu
        · exact n5 eu
    · rintro (e|⟨u,eu,adj⟩)
      · exact n5 e
      · rcases to5 adj with rfl|rfl
        · exact n3 eu
        · exact n4 eu
  | succ t ih =>
    constructor
    · rintro (e|⟨u,obs,adj,uniq⟩)
      · exact ih.1 e
      · rcases to4 adj with rfl|rfl
        · have e := uniq (i,5) (inside i (by decide)) ih.2
          exact (by decide : (5:Fin 6)≠4) (congrArg Prod.snd e)
        · exact ih.2 obs
    · rintro (e|⟨u,obs,adj,uniq⟩)
      · exact ih.2 e
      · rcases to5 adj with rfl|rfl
        · have e := uniq (i,4) (inside i (by decide)) ih.1
          exact (by decide : (4:Fin 6)≠5) (congrArg Prod.snd e)
        · exact ih.1 obs

private theorem scaffold_fort (S : Finset (V m)) (miss : ∀ u∈S,3≤u.2.val) :
    ∀ t i,¬Observed (G m) S t (i,0) ∧ ¬Observed (G m) S t (i,1) := by
  intro t
  induction t with
  | zero =>
    intro i
    constructor
    · rintro (e|⟨⟨j,a⟩,seed,adj⟩)
      · have d := miss _ e; contradiction
      · have lt := miss _ seed
        rcases adj with ⟨_,h⟩|⟨_,h,_⟩|⟨_,h,_⟩
        · rcases to0_slots a h with rfl|rfl <;> contradiction
        · have E : a=1 := h; subst a; contradiction
        · have E : a=0 := h; subst a; contradiction
    · rintro (e|⟨⟨j,a⟩,seed,adj⟩)
      · have d := miss _ e; contradiction
      · have lt := miss _ seed
        rcases adj with ⟨_,h⟩|⟨_,h,_⟩|⟨_,h,_⟩
        · rcases to1_slots a h with rfl|rfl <;> contradiction
        · have E : a=1 := h; subst a; contradiction
        · have E : a=0 := h; subst a; contradiction
  | succ t ih =>
    intro i
    constructor
    · rintro (e|⟨⟨j,a⟩,seen,adj,uniq⟩)
      · exact (ih i).1 e
      · rcases adj with ⟨eq,h⟩|⟨_,h,_⟩|⟨_,h,_⟩
        · have E : j=i := eq; subst j
          rcases to0_slots a h with rfl|rfl
          · exact (ih i).2 seen
          · have e := uniq (i,1) (inside i (by decide)) (ih i).2
            exact (by decide : (1:Fin 6)≠0) (congrArg Prod.snd e)
        · have E : a=1 := h; subst a
          exact (ih j).2 seen
        · have E : a=0 := h; subst a
          exact (ih j).1 seen
    · rintro (e|⟨⟨j,a⟩,seen,adj,uniq⟩)
      · exact (ih i).2 e
      · rcases adj with ⟨eq,h⟩|⟨_,h,_⟩|⟨_,h,_⟩
        · have E : j=i := eq; subst j
          rcases to1_slots a h with rfl|rfl
          · exact (ih i).1 seen
          · have e := uniq (i,0) (inside i (by decide)) (ih i).1
            exact (by decide : (0:Fin 6)≠1) (congrArg Prod.snd e)
        · have E : a=1 := h; subst a
          exact (ih j).2 seen
        · have E : a=0 := h; subst a
          exact (ih j).1 seen

theorem power_lower (pos : 0<m) {S : Finset (V m)} (hs : PowerDominates (G m) S) :
    m+1≤S.card := by
  let label (u : S) : Option (Fin m) := if u.val.2.val<3 then none else some u.val.1
  have surj : Function.Surjective label := by
    rintro (_|i)
    · by_contra! h
      have miss : ∀ u∈S,3≤u.2.val := by
        intro u hu
        by_contra! x
        exact h ⟨u,hu⟩ (by simp [label,x])
      obtain ⟨t,ht⟩ := hs (⟨0,pos⟩,0)
      exact (scaffold_fort S miss t ⟨0,pos⟩).1 ht
    · by_contra! h
      have miss : ∀ u∈S,u.1=i → u.2.val<3 := by
        intro u hu e
        by_contra! x
        exact h ⟨u,hu⟩ (by simp [label,not_lt.mpr x,e])
      obtain ⟨t,ht⟩ := hs (i,4)
      exact (private_fort S i miss t).1 ht
  simpa using Fintype.card_le_of_surjective label surj

#print axioms power_lower
end BurningForts
