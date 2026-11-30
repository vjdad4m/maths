import CardinalityGeneratedSharedPoint
import CardinalityTiedSharedBlock

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

theorem tiedOn_generated_family
    (H : Finset (Finset V)) (K : Finset V) (tied : tiedOn H K) :
    tiedOn (generatedFamily H) K := by
  classical
  intro A a
  obtain ⟨S,sH,rfl⟩ := mem_generatedFamily.mp a
  by_cases existsFull : ∃ B∈S,K⊆B
  · obtain ⟨B,b,sub⟩ := existsFull
    exact Or.inr (fun x xK => mem_biUnion.mpr ⟨B,b,sub xK⟩)
  refine Or.inl (Finset.disjoint_left.mpr ?_)
  intro x h xK
  obtain ⟨B,b,xb⟩ := mem_biUnion.mp h
  rcases tied B (sH b) with no|yes
  · exact Finset.disjoint_left.mp no xb xK
  · exact existsFull ⟨B,b,yes⟩

/-- A leaf generator may attach through any number of shared points
if those points always occur together in the remaining generators.
Every point of that block is a double witness. -/
theorem generated_leaf_tied_block_double_witness
    (H : Finset (Finset V)) (T K : Finset V) (tH : T∈H) (sub : K⊆T)
    (s : V) (sk : s∈K)
    (sep : Disjoint (T\K) (((H.erase T).biUnion id)\K))
    (tiedRest : tiedOn (H.erase T) K) :
    0≤score (generatedFamily H) s ∧
      0≤∑ A∈generatedFamily H,if s∈A then (1:ℤ) else -1 := by
  classical
  let L : Finset (Finset V) := {T}
  let R := H.erase T
  let W := R.biUnion id
  have sT := sub sk
  have same : L∪R=H := by
    dsimp [L,R]
    exact insert_erase tH
  have tg : tiedOn (generatedFamily L) K := by
    apply tiedOn_generated_family
    intro A a
    exact Or.inr ((mem_singleton.mp a).symm ▸ sub)
  have tj : tiedOn (generatedFamily R) K := tiedOn_generated_family R K tiedRest
  have g (A : Finset V) (a : A∈generatedFamily L) : A⊆T := by
    intro x h
    obtain ⟨B,b,xb⟩ := mem_biUnion.mp (generatedFamily_support a h)
    have eq : B=T := mem_singleton.mp b
    exact eq ▸ xb
  have j (A : Finset V) (a : A∈generatedFamily R) : A⊆W := generatedFamily_support a
  have notEmpty : (∅:Finset V)∉({T}:Finset (Finset V)) := by
    intro e
    exact notMem_empty s ((mem_singleton.mp e).symm ▸ sT)
  have weighted : 0≤score (generatedFamily L) s := by
    change 0≤score (generatedFamily {T}) s
    rw [generatedFamily_singleton,score,sum_insert notEmpty,sum_singleton]
    have a : contribution s (∅:Finset V)=-1 := by simp [contribution]
    have b : contribution s T=(T.card:ℤ) := by simp [contribution,sT]
    have p := card_pos.mpr (show T.Nonempty from ⟨s,sT⟩)
    rw [a,b]
    omega
  have ordinary : 0≤∑ A∈generatedFamily L,if s∈A then (1:ℤ) else -1 := by
    change 0≤∑ A∈generatedFamily ({T}:Finset (Finset V)),if s∈A then (1:ℤ) else -1
    rw [generatedFamily_singleton,sum_insert notEmpty,sum_singleton]
    simp [sT]
  rw [←same,generatedFamily_union_of_generators]
  exact tied_block_double_witness_union_product _ _ T W K s sk sep g j tg tj weighted ordinary

#print axioms tiedOn_generated_family
#print axioms generated_leaf_tied_block_double_witness
end UnionClosedBoundary
