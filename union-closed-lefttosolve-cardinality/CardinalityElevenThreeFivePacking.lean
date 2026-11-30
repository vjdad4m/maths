import CardinalityFiniteInterval
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]

structure TriFiveProfile where
  ab : ℕ
  ac : ℕ
  bc : ℕ
  abc : ℕ
  deriving DecidableEq

def TriFiveProfile.size (p : TriFiveProfile) (i : ℕ) : ℕ :=
  if i=0 then 5-(p.ab+p.ac+p.abc)
  else if i=1 then 5-(p.ab+p.bc+p.abc)
  else if i=2 then 5-(p.ac+p.bc+p.abc)
  else if i=3 then p.ab else if i=4 then p.ac else if i=5 then p.bc else p.abc

def TriFiveProfile.block (p : TriFiveProfile) (i : ℕ) : ℕ :=
  full (p.size i) <<< blockPrefix p.size i

def TriFiveProfile.masks (p : TriFiveProfile) : List ℕ :=
  [p.block 0 ||| p.block 3 ||| p.block 4 ||| p.block 6,
    p.block 1 ||| p.block 3 ||| p.block 5 ||| p.block 6,
    p.block 2 ||| p.block 4 ||| p.block 5 ||| p.block 6]

def TriFiveProfile.valid (p : TriFiveProfile) : Prop :=
  p.ab≤p.ac ∧ p.ac≤p.bc ∧ p.bc+p.abc<5 ∧
  p.ab+p.ac+p.abc≤5 ∧ p.ab+p.bc+p.abc≤5 ∧ p.ac+p.bc+p.abc≤5 ∧
  blockPrefix p.size 7≤11

instance instDecidableTriFiveProfileValid (p : TriFiveProfile) : Decidable p.valid := by unfold TriFiveProfile.valid; infer_instance

private def triTag (i : Fin 7) : ℕ :=
  if i=0 then 1 else if i=1 then 2 else if i=2 then 4
  else if i=3 then 3 else if i=4 then 5 else if i=5 then 6 else 7

private theorem triTag_inj : Function.Injective triTag := by decide +kernel

private theorem proper_rank_five_inter {A B : Finset V} (a : A.card=5) (b : B.card=5)
    (ne : A≠B) : (A∩B).card<5 := by
  by_contra! h
  have ea := eq_of_subset_of_card_le (inter_subset_left : A∩B⊆A) (by omega)
  have eb := eq_of_subset_of_card_le (inter_subset_right : A∩B⊆B) (by omega)
  exact ne (ea.symm.trans eb)

/-- Pack the seven nonempty Venn regions of three distinct quintics. -/
theorem triFive_normalize
    (U A B C : Finset V) (u : U.card=11) (aU : A⊆U) (bU : B⊆U) (cU : C⊆U)
    (a5 : A.card=5) (b5 : B.card=5) (c5 : C.card=5) (bc : B≠C)
    (ab_ac : (A∩B).card≤(A∩C).card) (ac_bc : (A∩C).card≤(B∩C).card) :
    ∃ (p : TriFiveProfile) (f : Finset V → ℕ), p.valid ∧
      (∀ X, f X<2048) ∧ (∀ X⊆U, (decode 11 (f X)).card=X.card) ∧
      (∀ X Y, f (X∪Y)=f X|||f Y) ∧ (∀ X Y, f (X∩Y)=f X&&&f Y) ∧
      (∀ X⊆U, ∀ Y⊆U, f X=f Y → X=Y) ∧
      p.masks=[f A,f B,f C] := by
  classical
  let tag (x : V) : ℕ := (if x∈A then 1 else 0)+(if x∈B then 2 else 0)+(if x∈C then 4 else 0)
  let G (i : Fin 7) := U.filter (fun x => tag x=triTag i)
  have dis (i j : Fin 7) (ij : i≠j) : Disjoint (G i) (G j) := by
    apply disjoint_left.mpr
    intro x xi xj
    exact ij (triTag_inj ((mem_filter.mp xi).2.symm.trans (mem_filter.mp xj).2))
  have asplit : A=G 0∪G 3∪G 4∪G 6 := by
    ext x
    by_cases xu : x∈U
    · by_cases a : x∈A <;> by_cases b : x∈B <;> by_cases c : x∈C
      all_goals simp [G,tag,triTag,a,b,c,xu]
    · have n : x∉A := fun h => xu (aU h)
      simp [G,xu,n]
  have bsplit : B=G 1∪G 3∪G 5∪G 6 := by
    ext x
    by_cases xu : x∈U
    · by_cases a : x∈A <;> by_cases b : x∈B <;> by_cases c : x∈C
      all_goals simp [G,tag,triTag,a,b,c,xu]
    · have n : x∉B := fun h => xu (bU h)
      simp [G,xu,n]
  have csplit : C=G 2∪G 4∪G 5∪G 6 := by
    ext x
    by_cases xu : x∈U
    · by_cases a : x∈A <;> by_cases b : x∈B <;> by_cases c : x∈C
      all_goals simp [G,tag,triTag,a,b,c,xu]
    · have n : x∉C := fun h => xu (cU h)
      simp [G,xu,n]
  have absplit : A∩B=G 3∪G 6 := by
    ext x
    by_cases xu : x∈U
    · by_cases a : x∈A <;> by_cases b : x∈B <;> by_cases c : x∈C
      all_goals simp [G,tag,triTag,a,b,c,xu]
    · have n : x∉A := fun h => xu (aU h)
      simp [G,xu,n]
  have acsplit : A∩C=G 4∪G 6 := by
    ext x
    by_cases xu : x∈U
    · by_cases a : x∈A <;> by_cases b : x∈B <;> by_cases c : x∈C
      all_goals simp [G,tag,triTag,a,b,c,xu]
    · have n : x∉A := fun h => xu (aU h)
      simp [G,xu,n]
  have bcsplit : B∩C=G 5∪G 6 := by
    ext x
    by_cases xu : x∈U
    · by_cases a : x∈A <;> by_cases b : x∈B <;> by_cases c : x∈C
      all_goals simp [G,tag,triTag,a,b,c,xu]
    · have n : x∉B := fun h => xu (bU h)
      simp [G,xu,n]
  have four (i j k l : Fin 7) (ij : i≠j) (ik : i≠k) (il : i≠l)
      (jk : j≠k) (jl : j≠l) (kl : k≠l) :
      (G i∪G j∪G k∪G l).card=(G i).card+(G j).card+(G k).card+(G l).card := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr
      ⟨disjoint_union_left.mpr ⟨dis i l il,dis j l jl⟩,dis k l kl⟩),
      card_union_of_disjoint (disjoint_union_left.mpr ⟨dis i k ik,dis j k jk⟩),
      card_union_of_disjoint (dis i j ij)]
  have qa := four 0 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have qb := four 1 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have qc := four 2 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [←asplit,a5] at qa
  rw [←bsplit,b5] at qb
  rw [←csplit,c5] at qc
  let p : TriFiveProfile := ⟨(G 3).card,(G 4).card,(G 5).card,(G 6).card⟩
  have sz (i : Fin 7) : p.size i.val=(G i).card := by
    fin_cases i
    · change 5-((G 3).card+(G 4).card+(G 6).card)=(G 0).card; omega
    · change 5-((G 3).card+(G 5).card+(G 6).card)=(G 1).card; omega
    · change 5-((G 4).card+(G 5).card+(G 6).card)=(G 2).card; omega
    all_goals rfl
  obtain ⟨cap,f,lim,rank,_,join,inj,meet,packed⟩ :=
    encode_finite_interval_blocks U u G p.size (fun _ => filter_subset _ _) dis sz
  have ord1 : p.ab≤p.ac := by
    rw [absplit,acsplit,card_union_of_disjoint (dis 3 6 (by decide)),
      card_union_of_disjoint (dis 4 6 (by decide))] at ab_ac
    change (G 3).card≤(G 4).card
    omega
  have ord2 : p.ac≤p.bc := by
    rw [acsplit,bcsplit,card_union_of_disjoint (dis 4 6 (by decide)),
      card_union_of_disjoint (dis 5 6 (by decide))] at ac_bc
    change (G 4).card≤(G 5).card
    omega
  have lt := proper_rank_five_inter b5 c5 bc
  rw [bcsplit,card_union_of_disjoint (dis 5 6 (by decide))] at lt
  have vp : p.valid := by
    refine ⟨ord1,ord2,lt,?_,?_,?_,cap⟩
    · change (G 3).card+(G 4).card+(G 6).card≤5; omega
    · change (G 3).card+(G 5).card+(G 6).card≤5; omega
    · change (G 4).card+(G 5).card+(G 6).card≤5; omega
  have packed' (i : Fin 7) : f (G i)=p.block i.val := by
    rw [packed]
    apply finiteInterval_code
    rw [←blockPrefix_succ]
    exact (blockPrefix_mono _ (by have := i.isLt; omega)).trans cap
  have fa : f A=p.block 0|||p.block 3|||p.block 4|||p.block 6 := by
    rw [asplit,join,join,join,packed',packed',packed',packed']; rfl
  have fb : f B=p.block 1|||p.block 3|||p.block 5|||p.block 6 := by
    rw [bsplit,join,join,join,packed',packed',packed',packed']; rfl
  have fc : f C=p.block 2|||p.block 4|||p.block 5|||p.block 6 := by
    rw [csplit,join,join,join,packed',packed',packed',packed']; rfl
  exact ⟨p,f,vp,lim,rank,join,meet,inj,by rw [fa,fb,fc]; rfl⟩

#print axioms triFive_normalize
end UnionClosedBoundary.FiniteMask
