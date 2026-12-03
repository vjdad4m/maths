import DagColoredHistogram

open Finset
open scoped BigOperators
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails DagDegreeSignatures

namespace DagColoredDegree
set_option maxHeartbeats 9000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {C V : Type} [Fintype C] [DecidableEq C] [DecidableEq V]

def cut (t : C→ℕ) : Option C→(C→ℕ)
  | none => t
  | some c => down t c

def Feasible (t : C→ℕ) : Option C→Prop
  | none => True
  | some c => 0<t c

theorem cut_of_delete (E : V→V→Option C) (S : Finset V)
    {v p : V} (hp : p∈S) (ne : p≠v) :
    vec E (S.erase p) v=cut (vec E S v) (E v p) := by
  cases h : E v p with
  | none => simpa [cut,h] using vec_of_delete_none E S v p h
  | some c =>
    have hc : p∈fiber E S v (some c) := mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hp⟩,h⟩
    simpa [cut,h] using vec_of_delete_some E S v p c hc

theorem feasible_edge (E : V→V→Option C) (S : Finset V)
    {v p : V} (hp : p∈S) (ne : p≠v) :
    Feasible (vec E S v) (E v p) := by
  cases h : E v p with
  | none => simp [Feasible]
  | some c =>
    rw [Feasible,vec]
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hp⟩,h⟩⟩

def SeparatesAt (E : Fin (n+1)→Fin (n+1)→Option C) (p : Fin (n+1)) : Prop :=
  ∀ a b,a≠p → ∀ k,Feasible (vec E univ b) k →
    cut (vec E univ a) (E a p)=cut (vec E univ b) k → E a p=k

theorem matched_histogram {E F : Fin (n+1)→Fin (n+1)→Option C}
    (d : SameColoredDeck E F) (eS : ∀ v,mass (vec E univ v)<n)
    (fS : ∀ v,mass (vec F univ v)<n) :
    ∃ e : Equiv.Perm (Fin (n+1)),∀ v,vec F univ (e v)=vec E univ v :=
  colorEquiv (vec E univ) (vec F univ) (histogram_recover d eS fS)

theorem deletion_colors {E F : Fin (n+1)→Fin (n+1)→Option C}
    (d : SameColoredDeck E F) (eS : ∀ v,mass (vec E univ v)<n)
    (fS : ∀ v,mass (vec F univ v)<n)
    {p q : Fin (n+1)} (sep : SeparatesAt E p)
    (e : (univ.erase p : Finset _)≃(univ.erase q : Finset _))
    (he : ∀ a b : (univ.erase p : Finset _),E a b=F (e a) (e b)) :
    ∀ a : (univ.erase p : Finset _),E a p=F (e a) q := by
  obtain ⟨ρ,hρ⟩ := matched_histogram d eS fS
  intro a
  have ap := (mem_erase.mp a.prop).1
  have bq := (mem_erase.mp (e a).prop).1
  have vv : vec F univ (e a)=vec E univ (ρ.symm (e a)) := by
    simpa only [ρ.apply_symm_apply] using hρ (ρ.symm (e a))
  have ec := vec_iso e he a
  rw [cut_of_delete E univ (mem_univ _) ap.symm,cut_of_delete F univ (mem_univ _) bq.symm,vv] at ec
  have f := feasible_edge F univ (mem_univ q) bq.symm
  rw [vv] at f
  exact sep a (ρ.symm (e a)) ap _ f ec

def characteristic {A : Type} [AddCommGroup A] (w : C→A) (x : C→ℕ) : A :=
  ∑ c,x c • w c

def delta {A : Type} [AddCommGroup A] (w : C→A) : Option C→A
  | none => 0
  | some c => w c

theorem characteristic_cut {A : Type} [AddCommGroup A] (w : C→A) (x : C→ℕ)
    (k : Option C) (f : Feasible x k) :
    characteristic w (cut x k)+delta w k=characteristic w x := by
  cases k with
  | none => simp [cut,delta]
  | some c =>
    change 0<x c at f
    unfold characteristic
    simp only [cut,delta]
    rw [←sum_erase_add univ (fun j=>down x c j • w j) (mem_univ c),
      ←sum_erase_add univ (fun j=>x j • w j) (mem_univ c)]
    have eq : (∑ j∈univ.erase c,down x c j • w j)=∑ j∈univ.erase c,x j • w j := by
      apply sum_congr rfl
      intro j hj
      simp [down,(mem_erase.mp hj).1]
    have h : down x c c=x c-1 := if_pos rfl
    rw [eq,h,add_assoc]
    rw [←succ_nsmul,Nat.sub_add_cancel (by omega : 1≤x c)]

/-- A single constant additive characteristic suffices if its changes
distinguish the colors and also distinguish them from no adjacency. -/
theorem separates_characteristic {A : Type} [AddCommGroup A]
    {E : Fin (n+1)→Fin (n+1)→Option C} (w : C→A) (k : A)
    (inj : Function.Injective (delta w))
    (constant : ∀ v,characteristic w (vec E univ v)=k) (p : Fin (n+1)) : SeparatesAt E p := by
  intro a b ap j fj eq
  have f := feasible_edge E univ (mem_univ p) ap.symm
  have e₁ := characteristic_cut w _ (E a p) f
  have e₂ := characteristic_cut w _ j fj
  rw [eq,constant] at e₁
  rw [constant] at e₂
  exact inj (add_left_cancel (e₁.trans e₂.symm))

#print axioms deletion_colors
#print axioms separates_characteristic
end DagColoredDegree
