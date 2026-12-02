import ThreeSpan
import ForestDegree
import RainbowPSD

/-! The three-point distance sum in any forest is bounded by twice the
weight of a singleton rainbow label with at least three colors. -/
namespace TreeTriameter
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
private theorem enough_neighbors {k : ℕ} {f : V→Finset (Fin k)} (hf : DegreeTwoRainbow.Rainbow G f)
    (one : ∀ u,(f u).card≤1) {x : V} (hx : f x=∅) :
    k≤((G.neighborFinset x).filter (fun u=>f u≠∅)).card := by
  classical
  let Q := (G.neighborFinset x).filter (fun u=>f u≠∅)
  have E : Q.biUnion f=univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨u,adj,c⟩ := hf x hx i
    have non : f u≠∅ := fun h=>by rw [h] at c; exact notMem_empty _ c
    exact mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨(G.mem_neighborFinset x u).mpr adj,non⟩,c⟩
  have C := card_biUnion_le_card_mul Q f 1 (fun u _=>one u)
  rw [E,card_univ,Fintype.card_fin,Nat.mul_one] at C
  exact C

theorem triple_weight_connected {k : ℕ} (hk : 3≤k) (acy : G.IsAcyclic)
    {f : V→Finset (Fin k)} (hf : DegreeTwoRainbow.Rainbow G f) (one : ∀ u,(f u).card≤1)
    (a b c : V) (ab : G.Reachable a b) (ca : G.Reachable c a) :
    G.dist a b+G.dist b c+G.dist c a≤2*(∑ x,(f x).card) := by
  classical
  obtain ⟨H,m,S,HC,mem,hm,degree,distance⟩ := span_def acy a b c ab ca
  let Q := S.erase m
  let B := (univ : Finset V).filter fun u=>f u≠∅
  have chooseColor (u : Q) : ∃ v, f v≠∅ ∧ (v=u.val ∨ (v∉S ∧ G.Adj u.val v)) := by
    by_cases h : f u.val=∅
    · have C := enough_neighbors G hf one h
      have bound := degree u.val (mem_erase.mp u.prop).2 (mem_erase.mp u.prop).1
      have T : ((G.neighborFinset u.val).filter (fun w=>f w≠∅)).card >
          (G.neighborFinset u.val ∩ S).card := by omega
      obtain ⟨v,hv,ng⟩ := exists_mem_notMem_of_card_lt_card T
      obtain ⟨vn,black⟩ := mem_filter.mp hv
      have vo : v∉S := fun t=>ng (mem_inter.mpr ⟨vn,t⟩)
      exact ⟨v,black,Or.inr ⟨vo,(G.mem_neighborFinset u.val v).mp vn⟩⟩
    · exact ⟨u.val,h,Or.inl rfl⟩
  choose color good using chooseColor
  let F (u : Q) : B := ⟨color u,mem_filter.mpr ⟨mem_univ _,(good u).1⟩⟩
  have inj : Function.Injective F := by
    intro u v h
    have E : color u=color v := congrArg Subtype.val h
    have uS := (mem_erase.mp u.prop).2
    have vS := (mem_erase.mp v.prop).2
    rcases (good u).2 with us|⟨uo,uedge⟩
    · rcases (good v).2 with vs|⟨vo,vedge⟩
      · exact Subtype.ext (us.symm.trans (E.trans vs))
      · exact False.elim (vo ((E.symm.trans us).symm ▸ uS))
    · rcases (good v).2 with vs|⟨vo,vedge⟩
      · exact False.elim (uo ((E.trans vs).symm ▸ vS))
      · exact Subtype.ext (outside_at_most_one acy HC ((mem u.val).mp uS) ((mem v.val).mp vS)
          (fun e=>uo ((mem _).mpr e)) uedge (E.symm ▸ vedge))
  have ineq := Fintype.card_le_of_injective F inj
  rw [Fintype.card_coe,Fintype.card_coe] at ineq
  have cQ : Q.card=S.card-1 := card_erase_of_mem hm
  have cw : B.card≤∑ x,(f x).card := by
    rw [card_filter]
    apply sum_le_sum
    intro x _
    by_cases e : f x=∅
    · simp [e]
    · have h := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr e)
      simpa [e] using h
  omega

theorem triple_weight {k : ℕ} (hk : 3≤k) (acy : G.IsAcyclic)
    {f : V→Finset (Fin k)} (hf : DegreeTwoRainbow.Rainbow G f) (one : ∀ u,(f u).card≤1)
    (a b c : V) : G.dist a b+G.dist b c+G.dist c a≤2*(∑ x,(f x).card) := by
  by_cases ab : G.Reachable a b
  · by_cases ca : G.Reachable c a
    · exact triple_weight_connected G hk acy hf one a b c ab ca
    · have bc : ¬G.Reachable b c := fun t=>ca (t.symm.trans ab.symm)
      have B := triple_weight_connected G hk acy hf one a b a ab .rfl
      rw [dist_eq_zero_of_not_reachable bc,dist_eq_zero_of_not_reachable ca]
      omega
  · by_cases bc : G.Reachable b c
    · have ca : ¬G.Reachable c a := fun t=>ab (t.symm.trans bc.symm)
      have B := triple_weight_connected G hk acy hf one b c b bc .rfl
      rw [dist_eq_zero_of_not_reachable ab,dist_eq_zero_of_not_reachable ca]
      omega
    · by_cases ca : G.Reachable c a
      · have B := triple_weight_connected G hk acy hf one c a c ca .rfl
        rw [dist_eq_zero_of_not_reachable ab,dist_eq_zero_of_not_reachable bc]
        omega
      · simp [dist_eq_zero_of_not_reachable ab,dist_eq_zero_of_not_reachable bc,
          dist_eq_zero_of_not_reachable ca]

theorem triple_singleton_number {k : ℕ} (hk : 3≤k) (acy : G.IsAcyclic) (a b c : V) :
    G.dist a b+G.dist b c+G.dist c a≤2*RainbowPSD.singletonNumber G k := by
  classical
  let S : Set ℕ := {n | ∃ f : V→Finset (Fin k),(∑ u,(f u).card)=n ∧
    DegreeTwoRainbow.Rainbow G f ∧ ∀ u,(f u).card≤1}
  let base : V→Finset (Fin k) := fun _=>{⟨0,by omega⟩}
  have hw : (∑ u,(base u).card)∈S := ⟨base,rfl,fun _ e=>False.elim (singleton_ne_empty _ e),
    fun _=>by simp [base]⟩
  obtain ⟨f,hf,hr,one⟩ := Nat.sInf_mem (s:=S) ⟨_,hw⟩
  change _=RainbowPSD.singletonNumber G k at hf
  rw [←hf]
  exact triple_weight G hk acy hr one a b c

theorem normalized_1150 (bip : G.IsBipartite)
    (ch : ∀ n : ℕ,IsEmpty (cycleGraph (n+4) ↪g G)) (a b c : V) :
    G.dist a b+G.dist b c+G.dist c a≤2*RainbowPSD.singletonNumber G 3 :=
  triple_singleton_number G (by decide) (ForestDegree.bipartite_chordal_acyclic G bip ch) a b c

#print axioms triple_weight
#print axioms normalized_1150
end TreeTriameter
