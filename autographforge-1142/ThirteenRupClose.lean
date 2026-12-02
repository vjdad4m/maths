import RupLite
open Std.Sat

namespace RupLite
theorem false_of_checked_empty {α : Type*} [DecidableEq α] (P : Program α) (a : α→Bool)
    (sf : ∀ i<P.inputCount,CNF.Clause.eval a (P.input i)=true)
    (st : ∀ i<P.count,checks P i=true)
    (u : ℕ) (hu : u<P.inputCount+P.count) (empty : get P u=[]) : False := by
  have E := all_proved (P:=P) (a:=a) sf st u hu
  rw [empty,CNF.Clause.eval_nil] at E
  exact Bool.noConfusion E
#print axioms false_of_checked_empty
end RupLite
