import CubicCoverMatchingModel

namespace CubicCoverMatchingCounterexample
open Finset SimpleGraph ClawFreeTree
open scoped Sym2 BigOperators
set_option maxHeartbeats 18000000
set_option maxRecDepth 25000
set_option linter.unusedSimpArgs false

private def mark (v : V) : Fin 10 :=
  if v=0 then 9 else ⟨(v.val-1)/3,by have h := v.isLt; omega⟩

private theorem mark_adj : ∀ a b : V,a≠b → mark a=mark b → G.Adj a b := by
  intro a; fin_cases a <;> decide +kernel

private def C : Finset V := univ \ {0,1,5,9,10,14,18,19,23,27}
private instance {S : Finset V} : Decidable (Covers G S) := by unfold Covers; infer_instance

theorem cover_exact : coverNumber G=18 := by
  let A : Set ℕ := {k|∃ S : Finset V,Covers G S ∧ S.card=k}
  have ex : 18∈A := ⟨C,by decide +kernel,by decide +kernel⟩
  refine le_antisymm (show coverNumber G≤18 from Nat.sInf_le ex) ?_
  obtain ⟨S,h,sz⟩ := Nat.sInf_mem (show A.Nonempty from ⟨_,ex⟩)
  change S.card=coverNumber G at sz
  let W := univ\S
  have inj : Function.Injective (fun v : W=>mark v.val) := by
    intro a b m
    apply Subtype.ext
    by_contra e
    rcases h _ _ (mark_adj _ _ e m) with u|v
    · exact (mem_sdiff.mp a.prop).2 u
    · exact (mem_sdiff.mp b.prop).2 v
  have k := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe,Fintype.card_fin] at k
  have f := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ,Fintype.card_fin] at f
  change W.card+S.card=28 at f
  omega

end CubicCoverMatchingCounterexample
