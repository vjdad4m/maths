import EightTwoExitBoardDefs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.NormNum

/-! Interpretation and explicit relabelings for the sorted two-exit boards. -/
namespace CubicAttachment.EightTwoExit
open Finset SimpleGraph
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option linter.unusedSimpArgs false

def fixed (a b : V) : Bool := decide ((a=0 ∧ 0<b.val ∧ b.val≤3) ∨ (b=0 ∧ 0<a.val ∧ a.val≤3))
def index (a b : V) : Fin 19 := ![![18,18,18,18,18,18,18,18],![18,18,18,18,0,1,2,3],![18,18,18,18,4,5,6,7],![18,18,18,18,8,9,10,11],![18,0,4,8,18,12,13,14],![18,1,5,9,12,18,15,16],![18,2,6,10,13,15,18,17],![18,3,7,11,14,16,17,18]] a b

def bit (w : Word) (a b : V) : Bool :=
  fixed a b || (if index a b=18 then false else x w (index a b).val)
private theorem index_symm : ∀ a b,index a b=index b a := by decide
private theorem fixed_symm : ∀ a b,fixed a b=fixed b a := by decide
private theorem loop : ∀ a,fixed a a=false ∧ index a a=18 := by decide

def model (w : Word) : SimpleGraph V where
  Adj a b := bit w a b=true
  symm := ⟨by intro a b h; simpa [bit,index_symm b a,fixed_symm b a] using h⟩
  loopless := ⟨by intro a h; simp [bit,(loop a).1,(loop a).2] at h⟩

instance (w : Word) : DecidableRel (model w).Adj :=
  fun a b => inferInstanceAs (Decidable (bit w a b=true))

def rep : Fin 5 → Word := ![76851#18,27811#18,52387#18,30822#18,15526#18]

private theorem mkIso (w q : Word) (f : V→V)
    (hi : Function.Injective f)
    (hc : ∀ a b, (model q).Adj (f a) (f b) ↔ (model w).Adj a b) :
    Nonempty (model w ≃g model q) :=
  ⟨{toEquiv := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩,
    map_rel_iff' := hc _ _}⟩

theorem board_words_isomorphism (w : Word) (h : BoardWords w) :
    ∃ p : Fin 5, Nonempty (model w ≃g model (rep p)) := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,mkIso _ _ ![0,1,2,3,4,5,6,7] (by decide) (by decide)⟩
  · exact ⟨0,mkIso _ _ ![0,1,2,3,4,5,7,6] (by decide) (by decide)⟩
  · exact ⟨1,mkIso _ _ ![0,1,2,3,4,5,6,7] (by decide) (by decide)⟩
  · exact ⟨1,mkIso _ _ ![0,3,2,1,6,7,4,5] (by decide) (by decide)⟩
  · exact ⟨2,mkIso _ _ ![0,1,2,3,4,5,6,7] (by decide) (by decide)⟩
  · exact ⟨1,mkIso _ _ ![1,0,5,4,3,2,7,6] (by decide) (by decide)⟩
  · exact ⟨1,mkIso _ _ ![1,0,5,4,3,2,6,7] (by decide) (by decide)⟩
  · exact ⟨0,mkIso _ _ ![0,3,1,2,6,7,4,5] (by decide) (by decide)⟩
  · exact ⟨0,mkIso _ _ ![0,3,1,2,7,6,4,5] (by decide) (by decide)⟩
  · exact ⟨1,mkIso _ _ ![1,4,0,5,7,6,3,2] (by decide) (by decide)⟩
  · exact ⟨1,mkIso _ _ ![1,4,0,5,6,7,3,2] (by decide) (by decide)⟩
  · exact ⟨0,mkIso _ _ ![3,0,6,7,1,2,4,5] (by decide) (by decide)⟩
  · exact ⟨1,mkIso _ _ ![1,4,5,0,7,6,3,2] (by decide) (by decide)⟩
  · exact ⟨1,mkIso _ _ ![1,4,5,0,6,7,3,2] (by decide) (by decide)⟩
  · exact ⟨2,mkIso _ _ ![1,0,5,4,3,6,2,7] (by decide) (by decide)⟩
  · exact ⟨2,mkIso _ _ ![1,5,0,4,6,3,2,7] (by decide) (by decide)⟩
  · exact ⟨1,mkIso _ _ ![0,1,3,2,4,6,5,7] (by decide) (by decide)⟩
  · exact ⟨1,mkIso _ _ ![0,3,1,2,6,4,7,5] (by decide) (by decide)⟩
  · exact ⟨2,mkIso _ _ ![0,1,3,2,4,6,5,7] (by decide) (by decide)⟩
  · exact ⟨1,mkIso _ _ ![1,0,4,5,3,7,6,2] (by decide) (by decide)⟩
  · exact ⟨1,mkIso _ _ ![1,0,4,5,3,6,7,2] (by decide) (by decide)⟩
  · exact ⟨0,mkIso _ _ ![1,0,4,5,3,6,7,2] (by decide) (by decide)⟩
  · exact ⟨0,mkIso _ _ ![1,4,0,5,6,3,7,2] (by decide) (by decide)⟩
  · exact ⟨0,mkIso _ _ ![1,4,5,0,6,7,3,2] (by decide) (by decide)⟩
  · exact ⟨2,mkIso _ _ ![1,0,4,5,3,7,6,2] (by decide) (by decide)⟩
  · exact ⟨2,mkIso _ _ ![1,5,4,0,6,7,3,2] (by decide) (by decide)⟩
  · exact ⟨0,mkIso _ _ ![3,6,0,7,4,1,2,5] (by decide) (by decide)⟩
  · exact ⟨2,mkIso _ _ ![1,4,0,5,7,3,6,2] (by decide) (by decide)⟩
  · exact ⟨2,mkIso _ _ ![1,4,5,0,7,6,3,2] (by decide) (by decide)⟩
  · exact ⟨0,mkIso _ _ ![3,6,7,0,4,5,1,2] (by decide) (by decide)⟩
  · exact ⟨3,mkIso _ _ ![0,1,2,3,4,5,6,7] (by decide) (by decide)⟩
  · exact ⟨0,mkIso _ _ ![4,1,2,6,7,5,0,3] (by decide) (by decide)⟩
  · exact ⟨0,mkIso _ _ ![4,1,2,6,7,0,5,3] (by decide) (by decide)⟩
  · exact ⟨4,mkIso _ _ ![0,1,2,3,4,5,6,7] (by decide) (by decide)⟩
  · exact ⟨4,mkIso _ _ ![0,2,1,3,4,5,7,6] (by decide) (by decide)⟩
  · exact ⟨4,mkIso _ _ ![0,2,3,1,4,7,5,6] (by decide) (by decide)⟩
  · exact ⟨4,mkIso _ _ ![2,5,0,7,6,4,1,3] (by decide) (by decide)⟩
  · exact ⟨1,mkIso _ _ ![3,0,7,6,5,1,2,4] (by decide) (by decide)⟩
  · exact ⟨4,mkIso _ _ ![2,5,7,0,6,4,1,3] (by decide) (by decide)⟩
  · exact ⟨1,mkIso _ _ ![3,0,6,7,5,1,2,4] (by decide) (by decide)⟩
  · exact ⟨1,mkIso _ _ ![0,2,1,3,4,5,6,7] (by decide) (by decide)⟩
  · exact ⟨1,mkIso _ _ ![0,2,3,1,6,7,4,5] (by decide) (by decide)⟩
  · exact ⟨2,mkIso _ _ ![0,2,1,3,4,5,6,7] (by decide) (by decide)⟩
  · exact ⟨3,mkIso _ _ ![1,5,6,0,7,4,3,2] (by decide) (by decide)⟩
  · exact ⟨4,mkIso _ _ ![2,0,7,5,6,3,4,1] (by decide) (by decide)⟩
  · exact ⟨1,mkIso _ _ ![2,0,5,7,6,1,4,3] (by decide) (by decide)⟩
  · exact ⟨3,mkIso _ _ ![1,0,5,6,7,3,4,2] (by decide) (by decide)⟩
  · exact ⟨1,mkIso _ _ ![1,5,0,4,3,2,7,6] (by decide) (by decide)⟩
  · exact ⟨1,mkIso _ _ ![1,5,0,4,3,2,6,7] (by decide) (by decide)⟩
  · exact ⟨4,mkIso _ _ ![2,7,0,5,6,3,4,1] (by decide) (by decide)⟩
  · exact ⟨1,mkIso _ _ ![2,5,0,7,6,1,4,3] (by decide) (by decide)⟩
  · exact ⟨3,mkIso _ _ ![0,3,1,2,4,7,5,6] (by decide) (by decide)⟩
  · exact ⟨0,mkIso _ _ ![4,6,1,2,7,3,5,0] (by decide) (by decide)⟩
  · exact ⟨0,mkIso _ _ ![4,6,1,2,7,3,0,5] (by decide) (by decide)⟩
  · exact ⟨0,mkIso _ _ ![0,1,3,2,6,7,4,5] (by decide) (by decide)⟩
  · exact ⟨0,mkIso _ _ ![0,1,3,2,7,6,4,5] (by decide) (by decide)⟩
  · exact ⟨4,mkIso _ _ ![2,0,5,7,6,4,1,3] (by decide) (by decide)⟩
  · exact ⟨1,mkIso _ _ ![2,0,7,5,6,4,3,1] (by decide) (by decide)⟩
  · exact ⟨3,mkIso _ _ ![1,5,0,6,7,3,4,2] (by decide) (by decide)⟩
  · exact ⟨3,mkIso _ _ ![0,1,3,2,4,7,5,6] (by decide) (by decide)⟩
  · exact ⟨0,mkIso _ _ ![4,1,6,2,7,3,5,0] (by decide) (by decide)⟩
  · exact ⟨0,mkIso _ _ ![4,1,6,2,7,3,0,5] (by decide) (by decide)⟩
  · exact ⟨4,mkIso _ _ ![2,7,5,0,6,4,3,1] (by decide) (by decide)⟩
  · exact ⟨1,mkIso _ _ ![3,6,0,7,5,1,4,2] (by decide) (by decide)⟩
  · exact ⟨1,mkIso _ _ ![1,5,4,0,7,6,3,2] (by decide) (by decide)⟩
  · exact ⟨1,mkIso _ _ ![1,5,4,0,6,7,3,2] (by decide) (by decide)⟩

#print axioms board_words_isomorphism
end CubicAttachment.EightTwoExit
