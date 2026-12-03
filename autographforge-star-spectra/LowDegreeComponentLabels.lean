import LowDegreeComponentOrder
import PlanarComponentBand

open SimpleGraph Finset
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def localComponentIndex (cap : ∀ a,G.degree a≤2) (v : V) : ℕ :=
  ((componentOrder G cap (G.connectedComponentMk v)).order.symm ⟨v,rfl⟩).val

theorem localComponentIndex_read (cap : ∀ a,G.degree a≤2) (C : G.ConnectedComponent)
    (v : V) (hv : v∈C.supp) :
    localComponentIndex G cap v=((componentOrder G cap C).order.symm ⟨v,hv⟩).val := by
  have h := (C.mem_supp_iff v).mp hv
  subst C
  rfl

theorem localComponentIndex_lt (cap : ∀ a,G.degree a≤2) (v : V) :
    localComponentIndex G cap v<Fintype.card V+1 := by
  classical
  let C := G.connectedComponentMk v
  let E := (componentOrder G cap C).order
  have hle : Fintype.card (Fin (componentOrder G cap C).size)≤Fintype.card V :=
    Fintype.card_le_of_injective (fun i=>(E i:V))
      (fun a b h=>E.injective (Subtype.ext h))
  rw [Fintype.card_fin] at hle
  have h := (E.symm ⟨v,rfl⟩).isLt
  exact h.trans (Nat.lt_succ_of_le hle)

#print axioms localComponentIndex_lt
end LapComplement
