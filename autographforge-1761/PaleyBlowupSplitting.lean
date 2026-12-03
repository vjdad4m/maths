import PaleyBlowupRetention

namespace PaleySeventeen
open Finset SimpleGraph
set_option linter.unusedSectionVars false
set_option maxHeartbeats 15000000

private def keeping : Finset V := {0,1,6,7,12}
private def bucket (v : V) : Fin 3 := if v.val≤1 then 0 else if v.val≤7 then 1 else 2

private theorem fixed_order : keeping.card=5 := by decide +kernel
private theorem fixed_cover : ∀ a b : V,a∈keeping → b∈keeping → G.Adj a b → bucket a=bucket b :=
  by decide +kernel
private theorem bucket_cap : ∀ k : Fin 3,(keeping.filter fun v=>bucket v=k).card≤2 :=
  by decide +kernel

private def chosen (m : ℕ) : Finset (VT m) := keeping ×ˢ univ
private theorem chosen_size (m : ℕ) : (chosen m).card=5*m := by
  simp [chosen,fixed_order]

private theorem chosen_splits (m : ℕ) : BlowSplit (chosen m) := by
  let S := chosen m
  intro u
  let H := (blow m).induce (S : Set (VT m))
  have preserve {x y : S} (reach : H.Reachable x y) : bucket x.val.1=bucket y.val.1 := by
    obtain ⟨p⟩ := reach
    induction p with
    | nil => rfl
    | cons e p ih =>
      exact (fixed_cover _ _ (mem_product.mp (Subtype.prop _)).1
        (mem_product.mp (Subtype.prop _)).1 e).trans ih
  let T := S.filter (fun x=>bucket x.1=bucket u.val.1)
  let f (v : {y : S // H.Reachable u y}) : T :=
    ⟨v.val.val,mem_filter.mpr ⟨v.val.prop,(preserve v.prop).symm⟩⟩
  have inj : Function.Injective f := by
    intro a b eq
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : T=>x.val) eq
  have le := Nat.card_le_card_of_injective f inj
  rw [show Nat.card T=T.card by rw [Nat.card_eq_fintype_card,Fintype.card_coe]] at le
  have sub : proj T⊆keeping.filter (fun v=>bucket v=bucket u.val.1) := by
    intro x hx
    obtain ⟨v,vt,rfl⟩ := mem_image.mp hx
    obtain ⟨vs,b⟩ := mem_filter.mp vt
    exact mem_filter.mpr ⟨(mem_product.mp vs).1,b⟩
  have c : (proj T).card≤2 := (card_le_card sub).trans (bucket_cap _)
  have h := (projection_count T).trans (Nat.mul_le_mul_right m c)
  change Nat.card {v : S // H.Reachable u v}≤((chosen m).card+1)/2
  rw [chosen_size]
  omega

noncomputable def blowSplitting (m : ℕ) := sInf {n | ∃ S : Finset (VT m),
  S.card=n ∧ BlowSplit (univ \ S)}

private theorem order (m : ℕ) : Fintype.card (VT m)=17*m := by simp
theorem blow_splitting_exact (m : ℕ) (hm : 0<m) : blowSplitting m=12*m := by
  let S := (univ : Finset (VT m)) \ chosen m
  have reverse : (univ : Finset (VT m)) \ S=chosen m := by
    ext x
    simp [S]
  have so : S.card=12*m := by
    have h := card_sdiff_add_card_eq_card (subset_univ (chosen m))
    rw [chosen_size,card_univ,order] at h
    change S.card+5*m=17*m at h
    omega
  let X : Set ℕ := {n | ∃ S : Finset (VT m),S.card=n ∧ BlowSplit (univ \ S)}
  have yes : 12*m∈X := ⟨S,so,reverse.symm ▸ chosen_splits m⟩
  show sInf X=12*m
  apply le_antisymm (Nat.sInf_le yes)
  obtain ⟨D,dc,ok⟩ := Nat.sInf_mem (s:=X) ⟨_,yes⟩
  have sum := card_sdiff_add_card_eq_card (subset_univ D)
  rw [card_univ,order] at sum
  have h := blow_small hm (univ \ D) ok
  omega

theorem no_fixed_allowance (K : ℕ) :
    ∃ m,0<m ∧ 2*(blow m).indepNum+K<blowSplitting m := by
  refine ⟨K+1,by omega,?_⟩
  rw [blow_indep_exact,blow_splitting_exact _ (by omega)]
  omega

#print axioms blow_splitting_exact
#print axioms no_fixed_allowance
end PaleySeventeen
