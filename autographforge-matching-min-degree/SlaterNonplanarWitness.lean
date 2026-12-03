import MaximalMatchingSlater
import K33SubdivisionParity
import Mathlib.Tactic.FinCases

namespace MaximumMatchingAugment.SlaterNonplanarWitness
open SimpleGraph Finset MatchingTotal
open MaximumMatchingAugment.MaximalMatchingSlater
set_option maxHeartbeats 0
set_option maxRecDepth 22000
set_option linter.unusedSimpArgs false

abbrev V := Fin 24

def E (a b : V) : Prop :=
  (a.val<3 ∧ 3≤b.val ∧ b.val<6) ∨ (a.val<6 ∧ 6≤b.val ∧ (b.val-6)/3=a.val)
instance (a b : V) : Decidable (E a b) := by unfold E; infer_instance

def graph : SimpleGraph V where
  Adj a b := E a b ∨ E b a
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨fun a h=>by
    rcases h with p|p <;> change E a a at p <;> unfold E at p <;>
      rcases p with ⟨x,y,_⟩|⟨x,y,_⟩ <;> omega⟩

instance : DecidableRel graph.Adj :=
  fun a b=>show Decidable (E a b ∨ E b a) by infer_instance

def parent (v : V) : V :=
  ⟨if v.val<3 then 3 else if v.val<6 then 0 else (v.val-6)/3,
    by have h := v.isLt; split <;> (try split) <;> omega⟩

def rank (v : V) : ℕ :=
  if v.val=0 then 0 else if v.val<3 then 2 else if v.val<6 then 1 else 3

private theorem parent_data : ∀ a : V,a≠0 →
    graph.Adj a (parent a) ∧ rank (parent a)<rank a := by decide

private theorem reach_zero (a : V) : graph.Reachable a 0 := by
  by_cases z : a=0
  · subst a
    exact .rfl
  · have h := parent_data a z
    exact h.1.reachable.trans (reach_zero (parent a))
termination_by rank a
decreasing_by exact (parent_data a z).2

theorem connected : graph.Connected :=
  ⟨fun a b=>(reach_zero a).trans (reach_zero b).symm⟩

def seeds : Family V := {{0,3},{1,4},{2,5}}
private theorem center_hit (x : V) (h : x.val<6) : ∃ p∈seeds,x∈p := by
  fin_cases x
  · exact ⟨{0,3},by decide,by decide⟩
  · exact ⟨{1,4},by decide,by decide⟩
  · exact ⟨{2,5},by decide,by decide⟩
  · exact ⟨{0,3},by decide,by decide⟩
  · exact ⟨{1,4},by decide,by decide⟩
  · exact ⟨{2,5},by decide,by decide⟩
  all_goals norm_num at h

theorem maximal : MaxMatching (edges graph) seeds := by
  refine ⟨by decide,?_ ,?_⟩
  · intro p hp q hq ne
    simp only [seeds,mem_insert,mem_singleton] at hp hq
    rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl
    all_goals first | decide | exact (ne rfl).elim
  · intro p hp
    obtain ⟨a,b,e,rfl⟩ := (edge_iff' graph _).mp hp
    change E a b ∨ E b a at e
    have low {x y : V} (h : E x y) : x.val<6 := by rcases h with ⟨a,_,_⟩|⟨a,_,_⟩ <;> omega
    rcases e with e|e
    · obtain ⟨p,hp,ap⟩ := center_hit a (low e)
      exact ⟨p,hp,not_disjoint_iff.mpr ⟨a,by simp,ap⟩⟩
    · obtain ⟨p,hp,bp⟩ := center_hit b (low e)
      exact ⟨p,hp,not_disjoint_iff.mpr ⟨b,by simp,bp⟩⟩

theorem seed_count : seeds.card=3 := by decide
theorem max_degree : graph.maxDegree=6 := by decide

theorem slater_exact : slater graph=4 := by
  let S : Finset V := {0,1,2,3}
  let P : Set ℕ := {k | ∃ T : Finset V,T.card=k ∧ Fintype.card V≤k+∑ v∈T,graph.degree v}
  have ptr : 4∈P := ⟨S,by decide,by decide⟩
  have up : slater graph≤4 := Nat.sInf_le (s:=P) ptr
  obtain ⟨T,eq,feas⟩ := Nat.sInf_mem (s:=P) ⟨4,ptr⟩
  change T.card=slater graph at eq
  change Fintype.card V≤slater graph+_ at feas
  have bound : (∑ v∈T,graph.degree v)≤6*T.card := by
    have b := sum_le_sum (s:=T) (f:=fun a=>graph.degree a) (g:=fun _=>6)
      (fun a _=>by have h := graph.degree_le_maxDegree a; rw [max_degree] at h; exact h)
    simpa [Nat.mul_comm] using b
  rw [Fintype.card_fin] at feas
  omega

private def L (a : Fin 3) : V := ⟨a.val,by have := a.isLt; omega⟩
private def R (a : Fin 3) : V := ⟨a.val+3,by have := a.isLt; omega⟩

private theorem injL : Function.Injective L := by
  intro a b e
  have q := congrArg Fin.val e
  exact Fin.ext q

private theorem injR : Function.Injective R := by
  intro a b e
  have q := congrArg Fin.val e
  change a.val+3=b.val+3 at q
  exact Fin.ext (by omega)

private theorem separate (a b : Fin 3) : L a≠R b := by
  intro e
  have q := congrArg Fin.val e
  change a.val=b.val+3 at q
  have h := a.isLt
  omega

def obstruction : ParitySegments.K33Subdivision graph where
  left := L
  right := R
  right_inj := injR
  link i j := [L i,R j]
  head_link := by intro i j; rfl
  tail_link := by intro i j; rfl
  adj_link := by
    intro i j e he
    change e∈[(L i,R j)] at he
    obtain rfl := List.mem_singleton.mp he
    apply Or.inl
    apply Or.inl
    change i.val<3 ∧ 3≤j.val+3 ∧ j.val+3<6
    have hi := i.isLt
    have hj := j.isLt
    omega
  independent_links := by
    intro i j k l ik jl e he f hf
    change e∈[(L i,R j)] at he
    change f∈[(L k,R l)] at hf
    obtain rfl := List.mem_singleton.mp he
    obtain rfl := List.mem_singleton.mp hf
    exact ⟨fun e=>ik (injL e),separate i l,(separate k j).symm,fun e=>jl (injR e)⟩

theorem no_independent_edge_drawing :
    ¬CubicAttachment.PlanarTheorem.HasIndependentEdgeDrawing graph :=
  fun x=>obstruction.no_drawing x

theorem row5198_witness :
    graph.Connected ∧ seeds.card<slater graph ∧ MaxMatching (edges graph) seeds ∧
      ¬CubicAttachment.PlanarTheorem.HasIndependentEdgeDrawing graph := by
  exact ⟨connected,by rw [seed_count,slater_exact]; decide,maximal,no_independent_edge_drawing⟩

#print axioms slater_exact
#print axioms row5198_witness
end MaximumMatchingAugment.SlaterNonplanarWitness
