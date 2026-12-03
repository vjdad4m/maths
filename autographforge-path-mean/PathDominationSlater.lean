import DoubleRomanPathExact
import PathResidueExact
import TraceableBurn

open SimpleGraph Finset ClawFreeTree ChordalRestrained
open private neighbors_cap from ExactPathTotal
open private count_twos unit_count from PathRomanExact
open private card_graph from PathSubtotalAndCover
open scoped BigOperators

namespace PathDominationSlater
set_option maxHeartbeats 3300000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V W : Type*}

def DominatesIndependently (G : SimpleGraph V) (S : Finset V) : Prop :=
  Dominates G S ∧ Independent G S

noncomputable def gamma (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ S : Finset V,S.card=n ∧ Dominates G S}

noncomputable def gammaI (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ S : Finset V,S.card=n ∧ DominatesIndependently G S}

theorem domination_lower [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cap : ∀ v,G.degree v≤2) {S : Finset V} (h : Dominates G S) :
    Fintype.card V≤3*S.card := by
  let B (u : V) := insert u (G.neighborFinset u)
  have cov : (univ : Finset V)⊆S.biUnion B := by
    intro v _
    by_cases m : v∈S
    · exact mem_biUnion.mpr ⟨v,m,mem_insert_self _ _⟩
    · obtain ⟨u,um,vu⟩ := h v m
      exact mem_biUnion.mpr ⟨u,um,mem_insert_of_mem ((G.mem_neighborFinset u v).mpr vu.symm)⟩
  have size (v : V) : (B v).card≤3 := by
    have d := cap v
    unfold B
    rw [card_insert_of_notMem (by simp),card_neighborFinset_eq_degree]
    omega
  have side : (∑ v∈S,(B v).card)≤∑ _v∈S,(3:ℕ) :=
    sum_le_sum fun v _=>size v
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at side
  have lo := card_le_card cov
  rw [card_univ] at lo
  exact lo.trans ((card_biUnion_le (s:=S) (t:=B)).trans side)

def centers (n : ℕ) : Finset (Fin n) := univ.filter (fun v=>0<DoubleRomanPathExact.periodic v)

theorem mem_centers {n : ℕ} (v : Fin n) :
    v∈centers n ↔ v.val%3=1 ∨ (v.val+1=n ∧ v.val%3=0) := by
  unfold centers DoubleRomanPathExact.periodic
  by_cases p : v.val%3=1 <;> by_cases q : v.val+1=n ∧ v.val%3=0 <;> simp [p,q]

theorem centers_valid (n : ℕ) : DominatesIndependently (pathGraph n) (centers n) := by
  refine ⟨?_,?_⟩
  · intro v h
    have zero : DoubleRomanPathExact.periodic v=0 := by
      have q : ¬0<DoubleRomanPathExact.periodic v :=
        fun z=>h (mem_filter.mpr ⟨mem_univ _,z⟩)
      omega
    have dr := DoubleRomanPathExact.periodically_valid n
    rcases dr.2.1 v zero with ⟨u,uv,z⟩|⟨u,w,_,uv,_,z,_⟩
    all_goals exact ⟨u,mem_filter.mpr ⟨mem_univ _,by omega⟩,uv.symm⟩
  · intro a am b bm adj
    have u := (mem_centers a).mp am
    have v := (mem_centers b).mp bm
    rw [pathGraph_adj] at adj
    have ltA := a.isLt
    have ltB := b.isLt
    omega

theorem centers_size (n : ℕ) : (centers n).card≤(n+2)/3 := by
  let A := (univ : Finset (Fin n)).filter (fun v=>v.val%3=1)
  let B := (univ : Finset (Fin n)).filter (fun v=>v.val+1=n ∧ v.val%3=0)
  have e : centers n=A∪B := by ext v; rw [mem_centers,mem_union]; simp [A,B]
  have a : A.card=(n+1)/3 := count_twos n
  have b : B.card ≤ (if n%3=1 then 1 else 0) := unit_count n
  have w := card_union_le A B
  rw [←e,a] at w
  by_cases h : n%3=1
  · rw [if_pos h] at b
    omega
  · rw [if_neg h] at b
    omega

private theorem map_independent_dominates [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (F : G ≃g H) {S : Finset V}
    (h : DominatesIndependently G S) :
    DominatesIndependently H (S.map F.toEquiv.toEmbedding) := by
  constructor
  · intro x hx
    obtain ⟨u,rfl⟩ := F.surjective x
    have um : u∉S := fun b=>hx (mem_map.mpr ⟨u,b,rfl⟩)
    obtain ⟨v,vm,uv⟩ := h.1 u um
    exact ⟨F v,mem_map.mpr ⟨v,vm,rfl⟩,F.map_rel_iff.mpr uv⟩
  · intro a am b bm ab
    obtain ⟨u,um,rfl⟩ := mem_map.mp am
    obtain ⟨v,vm,rfl⟩ := mem_map.mp bm
    exact h.2 u um v vm (F.map_rel_iff.mp ab)

theorem exact_dominations [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (F : pathGraph n ≃g G) :
    gamma G=(n+2)/3 ∧ gammaI G=(n+2)/3 := by
  have nv := card_graph G F
  have cap (v : V) : G.degree v≤2 := by
    obtain ⟨i,rfl⟩ := F.surjective v
    rw [F.degree_eq]
    exact neighbors_cap i
  let T := (centers n).map F.toEquiv.toEmbedding
  have w : DominatesIndependently G T := map_independent_dominates F (centers_valid n)
  have up : T.card≤(n+2)/3 := by
    unfold T
    rw [card_map]
    exact centers_size n
  have g : gamma G≤T.card := Nat.sInf_le ⟨T,rfl,w.1⟩
  have gi : gammaI G≤T.card := Nat.sInf_le ⟨T,rfl,w⟩
  have lo {S : Finset V} (h : Dominates G S) : (n+2)/3≤S.card := by
    have d := domination_lower G cap h
    rw [nv] at d
    omega
  constructor
  · apply le_antisymm (g.trans up)
    have na : {m | ∃ S : Finset V,S.card=m ∧ Dominates G S}.Nonempty := ⟨T.card,T,rfl,w.1⟩
    obtain ⟨S,sc,d⟩ := Nat.sInf_mem na
    change S.card=gamma G at sc
    exact sc ▸ lo d
  · apply le_antisymm (gi.trans up)
    have na : {m | ∃ S : Finset V,S.card=m ∧ DominatesIndependently G S}.Nonempty := ⟨T.card,T,rfl,w⟩
    obtain ⟨S,sc,d⟩ := Nat.sInf_mem na
    change S.card=gammaI G at sc
    exact sc ▸ lo d.1

theorem exact_slater [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (hn : 2≤n) (F : pathGraph n ≃g G) :
    TraceableBurn.slater G=(n+2)/3 := by
  have nv := card_graph G F
  have cap (v : V) : G.degree v≤2 := by
    obtain ⟨i,rfl⟩ := F.surjective v
    rw [F.degree_eq]
    exact neighbors_cap i
  have lo := TraceableBurn.card_le_thrice_slater G cap
  rw [nv] at lo
  apply le_antisymm _ (by omega)
  unfold TraceableBurn.slater
  change sInf {s : ℕ | Fintype.card V≤s+(((PathResidueExact.degreeBag G).sort (·≥·)).take s).sum}≤_
  rw [PathResidueExact.path_degree_bag G hn F,PathResidueArithmetic.sort_bag,nv]
  apply Nat.sInf_le
  change n≤(n+2)/3+((List.replicate (n-2) 2++List.replicate 2 1++List.replicate 0 0).take ((n+2)/3)).sum
  by_cases small : n=2
  · rw [small]
    decide
  · have k : (n+2)/3≤n-2 := by omega
    rw [List.append_assoc,List.take_append_of_le_length (by simpa using k)]
    simp [List.take_replicate,Nat.min_eq_left k]
    omega

theorem rows1540_1541 [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2≤Fintype.card V) (tree : G.IsTree) (cl : ClawFreeTree.ClawFree G) :
    gamma G=TraceableBurn.slater G ∧ gammaI G=TraceableBurn.slater G := by
  obtain ⟨n,len,⟨F⟩⟩ := claw_free_tree_path G tree cl
  rw [exact_slater G (by omega) F]
  exact exact_dominations G F

#print axioms exact_slater
#print axioms rows1540_1541
end PathDominationSlater
