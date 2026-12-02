import Std.Sat.CNF
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Init

/-! A small reflection checker for reverse unit propagation (RUP).
The meaning of the check is proved in Lean; the external solver's output is
only data. The checker stores earlier clauses by index, rather than a mutable
formula, and can be evaluated in independent chunks. -/
namespace RupLite
open Std.Sat

variable {α : Type*} [DecidableEq α]

def flip (l : Literal α) : Literal α := (l.1,!l.2)
def hit (a : α→Bool) (l : Literal α) : Bool := a l.1 == l.2

omit [DecidableEq α] in
@[simp] theorem hit_flip (a : α→Bool) (l : Literal α) : hit a (flip l)=!hit a l := by
  rcases l with ⟨n,b⟩
  unfold hit flip
  cases b <;> cases a n <;> rfl

def reduced (C A : List (Literal α)) : List (Literal α) :=
  C.filter (fun l=> decide (flip l ∉ A))

def rup (A : List (Literal α)) : List (List (Literal α))→Bool
  | [] => false
  | C::cs => match reduced C A with
      | [] => true
      | [z] => rup (z::A) cs
      | _ => false

omit [DecidableEq α] in
theorem sat_lit {a : α→Bool} {C : List (Literal α)} :
    CNF.Clause.eval a C=true ↔ ∃ z∈C,hit a z=true := by
  unfold CNF.Clause.eval
  exact List.any_eq_true

private theorem rup_impossible {a : α→Bool} {A : List (Literal α)}
    {hs : List (List (Literal α))} (good : ∀ z∈A,hit a z=true)
    (sat : ∀ C∈hs,CNF.Clause.eval a C=true) (test : rup A hs=true) : False := by
  induction hs generalizing A with
  | nil => simp [rup] at test
  | cons C cs ih =>
    obtain ⟨z,hz,sz⟩ := sat_lit.mp (sat C (List.mem_cons_self ..))
    have zR : z∈reduced C A := by
      apply List.mem_filter.mpr
      refine ⟨hz,decide_eq_true ?_⟩
      intro hx
      have h := good _ hx
      simp [hit_flip,sz] at h
    cases e : reduced C A with
    | nil => rw [e] at zR; cases zR
    | cons h t =>
      cases t with
      | nil =>
        have hz' : z=h := by simpa [e] using zR
        have next : ∀ l∈h::A,hit a l=true := by
          intro l hl
          rcases List.mem_cons.mp hl with rfl|hl
          · exact hz' ▸ sz
          · exact good l hl
        apply ih next (fun K hk=>sat K (List.mem_cons_of_mem _ hk))
        simpa [rup,e] using test
      | cons u us => simp [rup,e] at test

theorem rup_sound {a : α→Bool} {target : List (Literal α)} {hints : List (List (Literal α))}
    (valid : rup (target.map flip) hints=true) (sat : ∀ C∈hints,CNF.Clause.eval a C=true) :
    CNF.Clause.eval a target=true := by
  by_contra hn
  have H (z : Literal α) (hz : z∈target.map flip) : hit a z=true := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    have e : hit a u≠true := fun t=>hn (sat_lit.mpr ⟨u,hu,t⟩)
    have ef : hit a u=false := by cases h : hit a u <;> simp_all
    rw [hit_flip,ef]
    rfl
  exact rup_impossible H sat valid

structure Step (α : Type*) where
  target : List (Literal α)
  hints : List ℕ

structure Program (α : Type*) where
  inputCount : ℕ
  input : ℕ→List (Literal α)
  steps : ℕ→Step α
  count : ℕ

def get (P : Program α) (u : ℕ) : List (Literal α) :=
  if u<P.inputCount then P.input u else (P.steps (u-P.inputCount)).target

def checks (P : Program α) (i : ℕ) : Bool :=
  let step := P.steps i
  step.hints.all (fun j=>decide (j<P.inputCount+i)) &&
    rup (step.target.map flip) (step.hints.map (get P))

theorem all_proved {P : Program α} {a : α→Bool}
    (inputSat : ∀ u<P.inputCount,CNF.Clause.eval a (P.input u)=true)
    (valid : ∀ i<P.count,checks P i=true)
    (u : ℕ) (hu : u<P.inputCount+P.count) :
    CNF.Clause.eval a (get P u)=true := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases h : u<P.inputCount
    · simpa [get,h] using inputSat u h
    · let j := u-P.inputCount
      have h' : j<P.count := by dsimp [j]; omega
      have e : P.inputCount+j=u := by dsimp [j]; omega
      have V := valid j h'
      simp only [checks,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at V
      unfold get
      rw [if_neg h]
      apply rup_sound V.2
      intro C hc
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
      have ku : k<u := e ▸ V.1 k hk
      exact ih k ku (Nat.lt_trans ku hu)

#print axioms rup_sound
#print axioms all_proved
end RupLite
