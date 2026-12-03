import ClawFreeTreePath
import CycleTotalRadius

namespace ClawFreeTree
open Finset SimpleGraph CompleteCycle
set_option linter.unusedSectionVars false

private def ordinary (v : ℕ) : Prop := v%4=1 ∨ v%4=2
private instance (v : ℕ) : Decidable (ordinary v) := by unfold ordinary; infer_instance

def pathTotal (n : ℕ) : Finset (Fin n) := univ.filter (fun v=>ordinary v.val ∨ v.val=n-2)

theorem path_total_valid (n : ℕ) (hn : 2≤n) : TotalDominates (pathGraph n) (pathTotal n) := by
  intro v
  have vl := v.isLt
  by_cases prev : v.val%4=2 ∨ v.val%4=3 ∨ v.val+1=n
  · have pos : 0<v.val := by omega
    let w : Fin n := ⟨v.val-1,by omega⟩
    refine ⟨w,?_,pathGraph_adj.mpr (Or.inr (by dsimp [w]; omega))⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change ((v.val-1)%4=1 ∨ (v.val-1)%4=2) ∨ v.val-1=n-2
    omega
  · let w : Fin n := ⟨v.val+1,by omega⟩
    refine ⟨w,?_,pathGraph_adj.mpr (Or.inl rfl)⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change ((v.val+1)%4=1 ∨ (v.val+1)%4=2) ∨ v.val+1=n-2
    omega

private def code (n v : ℕ) : ℕ :=
  if ordinary v then 2*(v/4)+(v%4-1) else n/2

theorem path_total_small (n : ℕ) (hn : 2≤n) : (pathTotal n).card≤n/2+1 := by
  let f (v : pathTotal n) : Fin (n/2+1) := ⟨code n v.val.val,by
    have lt := v.val.isLt
    by_cases h : ordinary v.val.val
    · rw [code,if_pos h]
      unfold ordinary at h
      omega
    · rw [code,if_neg h]
      omega⟩
  have inj : Function.Injective f := by
    intro a b eq
    have h : code n a.val.val=code n b.val.val := congrArg Fin.val eq
    have aMem : ordinary a.val.val ∨ a.val.val=n-2 := (mem_filter.mp a.prop).2
    have bMem : ordinary b.val.val ∨ b.val.val=n-2 := (mem_filter.mp b.prop).2
    have aLt := a.val.isLt
    have bLt := b.val.isLt
    apply Subtype.ext
    apply Fin.ext
    by_cases aa : ordinary a.val.val <;> by_cases bb : ordinary b.val.val
    · simp only [code,if_pos aa,if_pos bb] at h
      unfold ordinary at aa bb
      omega
    · simp only [code,if_pos aa,if_neg bb] at h
      have zz := bMem.resolve_left bb
      unfold ordinary at aa bb
      omega
    · simp only [code,if_neg aa,if_pos bb] at h
      have zz := aMem.resolve_left aa
      unfold ordinary at aa bb
      omega
    · exact (aMem.resolve_left aa).trans ((bMem.resolve_left bb).symm)
  have c := Fintype.card_le_of_injective f inj
  rwa [Fintype.card_coe,Fintype.card_fin] at c

theorem total_le_half_plus_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (hn : 2≤n) (F : pathGraph n ≃g G) :
    totalNumber G≤n/2+1 := by
  let S := (pathTotal n).map F.toEquiv.toEmbedding
  have dom : TotalDominates G S := by
    intro x
    obtain ⟨v,rfl⟩ := F.surjective x
    obtain ⟨w,hw,hvw⟩ := path_total_valid n hn v
    exact ⟨F w,mem_map.mpr ⟨w,hw,rfl⟩,F.map_rel_iff.mpr hvw⟩
  have le : totalNumber G≤S.card := Nat.sInf_le ⟨S,dom,rfl⟩
  have h : S.card≤n/2+1 := by
    dsimp [S]
    rw [card_map]
    exact path_total_small n hn
  exact le.trans h

#print axioms total_le_half_plus_one
end ClawFreeTree
