import BurningPrismGraph

namespace BurningPrism
open Finset SimpleGraph BurningHeight
set_option maxHeartbeats 150000

def height (u : V) : ℕ := min u.1.val (224-u.1.val)

private theorem height_add (i : Core) (b : Bool) :
    height (i,b) ≤ height (i+1,b)+1 ∧ height (i+1,b) ≤ height (i,b)+1 := by
  have hv := ZMod.val_lt i
  have p := ZMod.val_add i (1:Core)
  change (i+1).val = (i.val+1)%224 at p
  unfold height
  change min i.val (224-i.val) ≤ min (i+1).val (224-(i+1).val)+1 ∧
    min (i+1).val (224-(i+1).val) ≤ min i.val (224-i.val)+1
  change i.val < 224 at hv
  rw [p]
  by_cases hn : i.val+1 < 224
  · rw [Nat.mod_eq_of_lt hn]
    omega
  · have e : i.val+1=224 := by omega
    rw [e, Nat.mod_self]
    omega

theorem burning_gt_seven : 7 < burningNumber graph := by
  let f (i : Fin 8) : V := ((i.val*15:ℕ),false)
  refine burning_gt_of_height graph connected height ?_ 7 f ?_
  · intro u v e
    obtain ⟨a,b⟩ := u
    obtain ⟨c,d⟩ := v
    rcases e with ⟨q,e⟩|⟨q,e⟩
    · change b=d at q
      subst d
      change c=a+1 ∨ a=c+1 at e
      rcases e with rfl|rfl
      · exact height_add a b
      · exact And.symm (height_add c b)
    · change a=c at q
      subst c
      exact ⟨Nat.le_succ _, Nat.le_succ _⟩
  · intro i
    change min ((i.val*15:ℕ):Core).val (224-((i.val*15:ℕ):Core).val) = i.val*15
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : i.val*15<224)]
    omega

end BurningPrism
