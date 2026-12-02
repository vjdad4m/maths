import PortablePrisms
import Mathlib.Combinatorics.SimpleGraph.Matching

/-! All labeled seven-vertex one-port branches, after certifying a pair of
adjacent degree-three vertices and their disjoint neighborhoods. -/
namespace CubicAttachment
namespace SevenBranch
open Finset SimpleGraph
set_option maxHeartbeats 15000000
set_option maxRecDepth 18000

def bitModel (B : Fin 8 → Bool) (x y : Fin 7) : Bool :=
  match min x.val y.val,max x.val y.val with
  | 0,1 => true
  | 0,2 => true
  | 0,3 => true
  | 1,4 => true
  | 1,5 => true
  | 2,4 => B 0
  | 2,5 => B 1
  | 3,4 => B 2
  | 3,5 => B 3
  | 2,6 => B 4
  | 3,6 => B 5
  | 4,6 => B 6
  | 5,6 => B 7
  | _,_ => false

def Model (B : Fin 8→Bool) : SimpleGraph (Fin 7) where
  Adj a b := bitModel B a b=true
  symm := ⟨by intro a b h; simpa [bitModel,min_comm,max_comm] using h⟩
  loopless := ⟨by intro a h; fin_cases a <;> contradiction⟩

instance (B : Fin 8→Bool) : DecidableRel (Model B).Adj :=
  fun a b=>inferInstanceAs (Decidable (bitModel B a b=true))

def Good (B : Fin 8→Bool) : Prop :=
  (∃ p : Fin 7,∀ v,(Model B).degree v=if v=p then 2 else 3) ∧
  ∀ x y z,(Model B).Adj x y → (Model B).Adj x z → ¬(Model B).Adj y z

def maps : Fin 8 → (Fin 7→Fin 7) :=
  ![![0,4,6,5,1,2,3],![1,3,4,5,6,2,0],![1,4,3,5,0,2,6],![1,3,4,5,2,6,0],![1,4,3,5,2,0,6],![0,4,5,6,1,2,3],![1,4,5,3,0,2,6],![1,4,5,3,2,0,6]]

def Checks (B : Fin 8→Bool) (f : Fin 7→Fin 7) : Prop :=
  Function.Injective f ∧ ∀ x y,bitModel B x y=Prisms.p0.bit (f x) (f y)

private theorem classify_finite :
    ∀ B : Fin 8→Bool,Good B → ∃ j : Fin 8,Checks B (maps j) := by
  let _ : DecidablePred Good := fun _=>inferInstanceAs (Decidable (_ ∧ _))
  let _ : ∀ (B : Fin 8→Bool),DecidablePred (Checks B) := fun _ _=>inferInstanceAs (Decidable (_ ∧ _))
  decide

theorem model_iso {B : Fin 8→Bool} (good : Good B) : Nonempty (Model B ≃g Prisms.p0.G) := by
  obtain ⟨j,hj,H⟩ := classify_finite B good
  let f := maps j
  have surj : Function.Surjective f :=
    (Finite.injective_iff_surjective).mp hj
  let Q : Fin 7 ≃ Fin 7 := Equiv.ofBijective f ⟨hj,surj⟩
  refine ⟨⟨Q,?_⟩⟩
  intro u v
  change Prisms.p0.bit (f u) (f v)=true ↔ bitModel B u v=true
  rw [H u v]

#print axioms model_iso
end SevenBranch
end CubicAttachment
