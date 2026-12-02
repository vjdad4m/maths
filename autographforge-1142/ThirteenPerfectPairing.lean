import ThirteenModels

/-! A perfect matching after any vertex deletion, certified by an involution
that pairs consecutive vertices on the surviving Hamiltonian path. -/
namespace CubicAttachment.ThirteenPort
open SimpleGraph
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def ring : Model → V → V := ![![12,0,2,4,9,7,8,3,11,6,10,5,1],![12,0,2,4,9,6,8,3,11,7,10,5,1],![12,0,2,4,10,8,6,7,11,9,3,5,1],![12,0,2,4,10,11,7,6,8,9,3,5,1],![12,0,2,4,11,7,6,9,3,8,10,5,1],![12,0,2,8,3,10,5,11,7,6,9,4,1],![12,0,2,5,11,7,6,9,3,8,10,4,1],![12,0,2,5,10,7,11,9,6,8,3,4,1],![12,0,2,5,10,8,3,9,6,7,11,4,1],![12,0,2,5,11,7,6,10,3,8,9,4,1],![12,0,2,4,5,10,7,11,9,6,8,3,1]]
def ringIndex : Model → V → V := ![![1,12,2,7,3,11,9,5,6,4,10,8,0],![1,12,2,7,3,11,5,9,6,4,10,8,0],![1,12,2,10,3,11,6,7,5,9,4,8,0],![1,12,2,10,3,11,7,6,8,9,4,5,0],![1,12,2,8,3,11,6,5,9,7,10,4,0],![1,12,2,4,11,6,9,8,3,10,5,7,0],![1,12,2,8,11,3,6,5,9,7,10,4,0],![1,12,2,10,11,3,8,5,9,7,4,6,0],![1,12,2,6,11,3,8,9,5,7,4,10,0],![1,12,2,8,11,3,6,5,9,10,7,4,0],![1,12,2,11,3,4,9,6,10,8,5,7,0]]

def mate (m : Model) (deleted x : V) : V :=
  if x=deleted then deleted else
  let i := (ringIndex m x).val
  let d := (ringIndex m deleted).val
  let r := (i+25-d)%13
  let j := if r%2=0 then i+1 else i+12
  ring m ⟨j%13, Nat.mod_lt _ (by decide)⟩

theorem mate_deleted (m : Model) (deleted : V) : mate m deleted deleted=deleted := by
  simp [mate]

theorem mate_certificate (m : Model) : ∀ d x : V,x≠d →
    mate m d x≠d ∧ (model m).Adj x (mate m d x) ∧ mate m d (mate m d x)=x := by
  fin_cases m <;> decide +kernel

theorem deleted_perfect_pairing (m : Model) (d : V) :
    ∃ f : {x : V // x≠d} → {x : V // x≠d}, Function.Involutive f ∧
      ∀ a, (model m).Adj a.val (f a).val := by
  let f (a : {x : V // x≠d}) : {x : V // x≠d} :=
    ⟨mate m d a.val,(mate_certificate m d a.val a.property).1⟩
  exact ⟨f,fun a => Subtype.ext (mate_certificate m d a.val a.property).2.2,
    fun a => (mate_certificate m d a.val a.property).2.1⟩

#print axioms deleted_perfect_pairing
end CubicAttachment.ThirteenPort
