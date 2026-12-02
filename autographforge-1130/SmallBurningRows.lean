import BallPackingBurning
import DiamondCover
import SubTotalSlater
import ColorTokenCover
import CographDistances

/-! Three unbounded gaps on the connected cubic claw-free diamond chains. -/
namespace SmallBurningRows
open Finset SimpleGraph ClawRegularTriameter.DiamondChain
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

theorem rainbow_linear {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d k : ℕ} (hk : 0<k)
    (degree : ∀u,G.degree u≤d) :
    Fintype.card V≤(d+1)*RainbowClique.rainbowNumber G k := by
  classical
  let R : Set ℕ := {n | ∃ f : V→Finset (Fin k),(∑ u,(f u).card)=n ∧ DegreeTwoRainbow.Rainbow G f}
  let base : V→Finset (Fin k) := fun _=>{⟨0,hk⟩}
  have hw : (∑ u,(base u).card)∈R := ⟨base,rfl,fun _ e=>False.elim (singleton_ne_empty _ e)⟩
  obtain ⟨f,w,hf⟩ := Nat.sInf_mem (s:=R) ⟨_,hw⟩
  let P := (univ : Finset V).filter fun v=>f v≠∅
  let C (x : V) := insert x (G.neighborFinset x)
  have covers (v : V) : v∈P.biUnion C := by
    by_cases h : f v=∅
    · obtain ⟨u,e,label⟩ := hf v h ⟨0,hk⟩
      have ne : f u≠∅ := fun z=>by rw [z] at label; exact notMem_empty _ label
      exact mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,ne⟩,
        mem_insert_of_mem ((G.mem_neighborFinset u v).mpr e.symm)⟩
    · exact mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩,mem_insert_self _ _⟩
  have B : (P.biUnion C).card≤P.card*(d+1) :=
    card_biUnion_le_card_mul P C (d+1) (fun u _=>by
      dsimp [C]
      rw [card_insert_of_notMem (by simp),card_neighborFinset_eq_degree]
      exact Nat.succ_le_succ (degree u))
  have A : Fintype.card V≤(P.biUnion C).card := by
    rw [←card_univ]
    exact card_le_card (fun v _=>covers v)
  have L : P.card≤∑ u,(f u).card := by
    have H : (∑ _u∈P,1 : ℕ)≤∑ u∈P,(f u).card :=
      sum_le_sum (fun u h=>card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_filter.mp h).2))
    rw [sum_const,smul_eq_mul,mul_one] at H
    exact H.trans (sum_le_sum_of_subset (subset_univ _))
  change (∑ u,(f u).card)=RainbowClique.rainbowNumber G k at w
  exact A.trans (B.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (L.trans_eq w)))

theorem cubic_subtotal_exact {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (degree : ∀u,G.degree u=3) :
    SubTotalSlater.subTotalNumber G=(Fintype.card V+2)/3 := by
  classical
  let A : Set ℕ := {n | ∃ S : Finset V,S.card=n ∧ SubTotalSlater.SubTotalWitness G S}
  have T (S : Finset V) : SubTotalSlater.SubTotalWitness G S ↔ Fintype.card V≤3*S.card := by
    simp [SubTotalSlater.SubTotalWitness,degree,Nat.mul_comm]
  apply le_antisymm
  · obtain ⟨S,_,s⟩ := exists_subset_card_eq (s:=(univ : Finset V))
      (n:=(Fintype.card V+2)/3) (by rw [card_univ]; omega)
    exact Nat.sInf_le (s:=A) ⟨S,s,(T S).mpr (by omega)⟩
  · have existsW : A.Nonempty := ⟨_,univ,rfl,(T univ).mpr (by rw [card_univ]; omega)⟩
    obtain ⟨S,sz,h⟩ := Nat.sInf_mem (s:=A) existsW
    change S.card=SubTotalSlater.subTotalNumber G at sz
    have H := (T S).mp h
    omega

theorem chain_order (k : ℕ) : Fintype.card (Vertex k)=4*k+18 := by
  simp [Vertex,Nat.mul_comm]
  omega

theorem chain_triameter (k : ℕ) :
    6*k+14≤CographDistances.triameter (net k) := by
  have A := triple_lower k
  let F : Vertex k × Vertex k × Vertex k → ℕ :=
    fun p=>CographDistances.triScore (net k) p.1 p.2.1 p.2.2
  have E : {n | ∃ a b c,CographDistances.triScore (net k) a b c=n} = Set.range F := by
    ext n
    exact ⟨fun ⟨a,b,c,h⟩=>⟨(a,b,c),h⟩,fun ⟨⟨a,b,c⟩,h⟩=>⟨a,b,c,h⟩⟩
  have bdd : BddAbove {n | ∃ a b c,CographDistances.triScore (net k) a b c=n} := by
    rw [E]
    exact (Set.finite_range F).bddAbove
  have B : CographDistances.triScore (net k) (L 1) (L 0) (R 1)≤
      CographDistances.triameter (net k) := le_csSup bdd ⟨L 1,L 0,R 1,rfl⟩
  unfold CographDistances.triScore at B
  rw [dist_comm (u:=L 1) (v:=R 1)] at B
  omega

theorem three_unbounded_gaps (t : ℕ) :
    let k := 112*t+1800
    let G := net k
    (6*BurningForts.legalBurning G+t<SubTotalSlater.subTotalNumber G+10) ∧
    (7*BurningForts.legalBurning G+t<RainbowClique.rainbowNumber G 2+12) ∧
    (15*SubTotalSlater.subTotalNumber G+t<4*CographDistances.triameter G+6) := by
  let k := 112*t+1800
  let G := net k
  have n : Fintype.card (Vertex k)=4*k+18 := chain_order k
  have r := rainbow_linear G (d:=3) (k:=2) (by decide) (fun u=>(cubic u).le)
  have s := cubic_subtotal_exact G cubic
  have C := chain_triameter k
  have B := BallPackingBurning.packed_burning G (conn k) (r:=55) (by rw [n]; dsimp [k]; omega)
  change 6*BurningForts.legalBurning G+t<SubTotalSlater.subTotalNumber G+10 ∧
    7*BurningForts.legalBurning G+t<RainbowClique.rainbowNumber G 2+12 ∧
    15*SubTotalSlater.subTotalNumber G+t<4*CographDistances.triameter G+6
  change _≤4*RainbowClique.rainbowNumber G 2 at r
  change _≤CographDistances.triameter G at C
  rw [n] at r s B
  dsimp [k] at r s B C
  exact ⟨by omega,by omega,by omega⟩

theorem normalized_1120_1130_1131 (gap : ℕ) :
    ∃ k : ℕ,
      (net k).Connected ∧
      (∀ u,(net k).degree u=3) ∧
      (∀ x a b c,(net k).Adj x a → (net k).Adj x b → (net k).Adj x c →
        a≠b → a≠c → b≠c → (net k).Adj a b ∨ (net k).Adj a c ∨ (net k).Adj b c) ∧
      (6*BurningForts.legalBurning (net k)+gap<SubTotalSlater.subTotalNumber (net k)+10) ∧
      (7*BurningForts.legalBurning (net k)+gap<RainbowClique.rainbowNumber (net k) 2+12) ∧
      (15*SubTotalSlater.subTotalNumber (net k)+gap<4*CographDistances.triameter (net k)+6) := by
  refine ⟨112*gap+1800,conn _,cubic,?_,three_unbounded_gaps gap⟩
  intro x a b c xa xb xc ab ac bc
  exact clawfree x a b c xa xb xc ab ac bc

#print axioms normalized_1120_1130_1131
#print axioms rainbow_linear
#print axioms three_unbounded_gaps
end SmallBurningRows
