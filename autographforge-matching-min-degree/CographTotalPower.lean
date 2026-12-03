import Normalized1816
import MatchingTotal
import SubcubicPowerTwoForcing

namespace CographTotalPower
open SimpleGraph MatchingTotal Finset
open AutoGraphPowerBurning (power Observed)
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem pair_on_component (cog : CographResidue1816.Cograph G)
    (noniso : ∀ v,∃ w,G.Adj v w) (a : V) :
    ∃ x y : V,∀ v,G.Reachable a v→G.Adj v x ∨ G.Adj v y := by
  classical
  let C := G.connectedComponentMk a
  let J := C.toSimpleGraph
  let F : C ↪ V := ⟨Subtype.val,fun _ _ h=>Subtype.ext h⟩
  let : Fintype C := Fintype.ofFinite _
  let a' : C := ⟨a,rfl⟩
  obtain ⟨b,e⟩ := noniso a
  let b' : C := ⟨b,C.mem_supp_of_adj_mem_supp a'.prop e⟩
  have large : 2≤Fintype.card C := by
    have ne : a'≠b' := fun h=>e.ne (congrArg Subtype.val h)
    have : Nontrivial C := ⟨⟨a',b',ne⟩⟩
    exact Fintype.one_lt_card
  have cub : CographResidue1816.Cograph J := by
    rintro ⟨f,ed⟩
    exact cog ⟨f.trans F,fun x y=>ed x y⟩
  obtain ⟨L,other,aL,bL,cross⟩ := CographResidue1816.join_at J large C.connected_toSimpleGraph cub a'
  refine ⟨a,other.val,fun v r=>?_⟩
  have cv : v∈C := ConnectedComponent.eq.mpr r.symm
  let v' : C := ⟨v,cv⟩
  by_cases inL : L v'
  · exact .inr (cross _ _ inL bL)
  · exact .inl ((cross _ _ aL inL).symm)

theorem bound (cog : CographResidue1816.Cograph G) (noniso : ∀ v,∃ w,G.Adj v w) :
    totalNumber G≤2*power G := by
  classical
  have ex : {n | ∃ S : Finset V,n=S.card ∧ ∀ v,Observed G S v}.Nonempty :=
    ⟨_,univ,rfl,fun _=>Observed.root (mem_univ _)⟩
  obtain ⟨S,eq,h⟩ := Nat.sInf_mem ex
  change power G=S.card at eq
  choose x y prop using pair_on_component G cog noniso
  let T := S.biUnion fun a=>({x a,y a}:Finset V)
  have size : T.card≤2*S.card := by
    calc _ ≤ ∑ a∈S,({x a,y a}:Finset V).card := card_biUnion_le
         _ ≤ ∑ _a∈S,(2:ℕ) := sum_le_sum (fun a _=>by
           by_cases eq : x a=y a
           · simp [eq]
           · simp [card_pair eq])
         _ = _ := by simp [Nat.mul_comm]
  have dom : TotalDom G T := by
    intro v
    obtain ⟨a,ma,ar⟩ := SubcubicPowerTwoForcing.reaches_seed G (h v)
    rcases prop a v ar with e|e
    · exact ⟨x a,mem_biUnion.mpr ⟨a,ma,by simp⟩,e⟩
    · exact ⟨y a,mem_biUnion.mpr ⟨a,ma,by simp⟩,e⟩
  have lo : totalNumber G≤T.card :=
    Nat.sInf_le (s:={n | ∃ D : Finset V,TotalDom G D ∧ D.card=n}) ⟨T,dom,rfl⟩
  omega

theorem row5481 (h : 2*power G<totalNumber G) : ¬CographResidue1816.Cograph G := by
  intro cog
  have noniso (v : V) : ∃ w,G.Adj v w := by
    by_contra! none
    have empty : {n | ∃ D : Finset V,TotalDom G D ∧ D.card=n} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro n ⟨D,dom,_⟩
      obtain ⟨w,_,e⟩ := dom v
      exact none w e
    unfold totalNumber at h
    rw [empty,Nat.sInf_empty] at h
    omega
  exact (bound G cog noniso).not_gt h

#print axioms row5481
end CographTotalPower
