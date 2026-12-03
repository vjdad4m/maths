import MaximalEdgeBudget
import RegularIndependentMatching

namespace MaximumMatchingAugment.RegularMaximalSharpFamily
open Finset SimpleGraph MatchingTotal
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

abbrev Wing (d : ℕ) := Fin d ⊕ Fin (d-1)
abbrev V (d : ℕ) := Bool × Wing d

def link {d : ℕ} (a b : Wing d) : Prop :=
  match a,b with
  | .inl x,.inl y => x=y
  | .inl _,.inr _ => True
  | .inr _,.inl _ => True
  | .inr _,.inr _ => False

instance {d : ℕ} (a b : Wing d) : Decidable (link a b) := by
  cases a <;> cases b <;> unfold link <;> infer_instance

private theorem link_symm {d : ℕ} {a b : Wing d} : link a b → link b a := by
  cases a <;> cases b <;> simp [link,eq_comm]

def graph (d : ℕ) : SimpleGraph (V d) where
  Adj a b := a.1≠b.1 ∧ link a.2 b.2
  symm := ⟨fun _ _ h=>⟨h.1.symm,link_symm h.2⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

instance (d : ℕ) : DecidableRel (graph d).Adj :=
  fun a b=>show Decidable (a.1≠b.1 ∧ link a.2 b.2) by infer_instance

private theorem opposite (a b : Bool) : a≠b ↔ b=(!a) := by
  cases a <;> cases b <;> decide

private def central {d : ℕ} (s : Bool) (x : Fin d) : V d := (s,Sum.inl x)
private def outside {d : ℕ} (s : Bool) (x : Fin (d-1)) : V d := (s,Sum.inr x)

private theorem central_inj {d : ℕ} (s : Bool) : Function.Injective (central (d:=d) s) := by
  intro a b e
  simpa [central] using congrArg Prod.snd e

private theorem outside_inj {d : ℕ} (s : Bool) : Function.Injective (outside (d:=d) s) := by
  intro a b e
  simpa [outside] using congrArg Prod.snd e

theorem regular (d : ℕ) (pos : 0<d) : (graph d).IsRegularOfDegree d := by
  rintro ⟨s,a|a⟩
  · have E : (graph d).neighborFinset (s,Sum.inl a)=
        insert (central (!s) a) (univ.image (outside (!s))) := by
      ext ⟨t,b|b⟩ <;> rw [mem_neighborFinset] <;> simp [graph,link,opposite,central,outside,eq_comm]
    have no : central (!s) a∉univ.image (outside (d:=d) (!s)) := by simp [central,outside]
    rw [←card_neighborFinset_eq_degree,E,card_insert_of_notMem no,
      card_image_of_injective _ (outside_inj _),card_univ,Fintype.card_fin]
    omega
  · have E : (graph d).neighborFinset (s,Sum.inr a)=univ.image (central (!s)) := by
      ext ⟨t,b|b⟩ <;> rw [mem_neighborFinset] <;> simp [graph,link,opposite,central,eq_comm]
    rw [←card_neighborFinset_eq_degree,E,
      card_image_of_injective _ (central_inj _),card_univ,Fintype.card_fin]

theorem bipartite (d : ℕ) : (graph d).IsBipartite := by
  refine ⟨Coloring.mk (fun v=>if v.1 then (1:Fin 2) else 0) ?_⟩
  rintro ⟨a,u⟩ ⟨b,v⟩ e
  have ne : a≠b := e.1
  cases a <;> cases b <;> simp_all

theorem connected (d : ℕ) (pos : 0<d) : (graph d).Connected := by
  let root : Fin d := ⟨0,pos⟩
  let z : V d := central false root
  let : Nonempty (V d) := ⟨z⟩
  have from_left (a : Fin d) : (graph d).Reachable (central false a) z := by
    by_cases small : d=1
    · have eq : a=root := Fin.ext (by have sa := a.isLt; dsimp [root]; omega)
      rw [eq]
    · let j : Fin (d-1) := ⟨0,by omega⟩
      have u : (graph d).Adj (central false a) (outside true j) := by
        simp [graph,central,outside,link]
      have v : (graph d).Adj (outside true j) z := by
        simp [z,graph,central,outside,link]
      exact u.reachable.trans v.reachable
  have cross (a : Fin d) : (graph d).Adj (central true a) (central false a) := by
    simp [graph,central,link]
  have reaches (x : V d) : (graph d).Reachable x z := by
    rcases x with ⟨t,a|a⟩
    · cases t
      · exact from_left a
      · exact (cross a).reachable.trans (from_left a)
    · have e : (graph d).Adj (outside t a) (central (!t) root) := by
        cases t <;> simp [graph,central,outside,link]
      cases t
      · exact e.reachable.trans (cross root).reachable
      · exact e.reachable
  exact ⟨fun a b=>(reaches a).trans (reaches b).symm⟩

private def linkEdge {d : ℕ} (i : Fin d) : Finset (V d) :=
  {central false i,central true i}
private def sparse (d : ℕ) : Family (V d) := univ.image linkEdge

private theorem linkEdge_inj {d : ℕ} : Function.Injective (linkEdge (d:=d)) := by
  intro a b e
  have x : central false a∈linkEdge b := e ▸ mem_insert_self _ _
  simpa [linkEdge,central] using x

private theorem lm {d : ℕ} (i : Fin d) : linkEdge i∈sparse d := mem_image_of_mem _ (mem_univ i)
private theorem central_mem_edge {d : ℕ} (s : Bool) (i : Fin d) : central s i∈linkEdge i := by
  cases s <;> simp [linkEdge]

private theorem sparse_card (d : ℕ) : (sparse d).card=d := by
  rw [sparse,card_image_of_injective _ linkEdge_inj,card_univ,Fintype.card_fin]

private theorem sparse_maximal (d : ℕ) : MaxMatching (edges (graph d)) (sparse d) := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact (edge_iff' (graph d) _).mpr ⟨_,_,by simp [graph,central,link],rfl⟩
  · intro a ha b hb ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    have ne' : i≠j := fun e=>ne (congrArg linkEdge e)
    refine disjoint_left.mpr ?_
    intro z h1 h2
    simp only [linkEdge,mem_insert,mem_singleton] at h1 h2
    rcases h1 with rfl|rfl <;> simpa [central,ne'] using h2
  · intro e he
    obtain ⟨⟨s,a⟩,⟨t,b⟩,ab,rfl⟩ := (edge_iff' (graph d) _).mp he
    cases a with
    | inl a =>
      exact ⟨linkEdge a,lm a,not_disjoint_iff.mpr ⟨central s a,by simp [central],central_mem_edge _ _⟩⟩
    | inr a =>
      cases b with
      | inl b =>
        exact ⟨linkEdge b,lm b,not_disjoint_iff.mpr ⟨central t b,by simp [central],central_mem_edge _ _⟩⟩
      | inr b => exact (show False from ab.2).elim

private theorem maximum_exact {d : ℕ} (pos : 0<d) {N : Family (V d)}
    (max : IsMaximum (graph d) N) : N.card=2*d-1 := by
  let L : Finset (V d) := univ.image (fun a : Wing d=>(false,a))
  have Lcard : L.card=2*d-1 := by
    rw [show L=univ.image (fun a : Wing d=>(false,a)) from rfl,
      card_image_of_injective _ (fun _ _ h=>congrArg Prod.snd h),card_univ]
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  have ind : (graph d).IsIndepSet (L:Set (V d)) := by
    intro x hx y hy _ xy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact xy.1 rfl
  have low := independent_card_le_regular_matching (graph d) max (regular d pos) pos ind
  rw [Lcard] at low
  have ncard : Fintype.card (V d)=2*(2*d-1) := by
    simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_sum,Fintype.card_fin]
    omega
  have high := card_le_univ (used N)
  rw [MaximalMatchingPSD.maximum_used_card (graph d) max.1 max.2.1,ncard] at high
  omega

theorem sharp (d : ℕ) (pos : 0<d) :
    ∃ M N : Family (V d), MaxMatching (edges (graph d)) M ∧ IsMaximum (graph d) N ∧
      M.card=d ∧ N.card=2*d-1 ∧ ∀ T,MaxMatching (edges (graph d)) T → d≤T.card := by
  obtain ⟨N,max⟩ := exists_maximum (graph d)
  have ex := maximum_exact pos max
  refine ⟨sparse d,N,sparse_maximal d,max,sparse_card d,ex,?_⟩
  intro T t
  have h := MaximalEdgeBudget.regular_ratio (graph d) t max.1 max.2.1 (regular d pos)
  rw [ex,Nat.mul_comm d] at h
  by_contra! lower
  exact not_lt_of_ge h (Nat.mul_lt_mul_of_pos_left lower (by omega))

theorem unbounded_gap (d : ℕ) (atLeast : 4≤d) :
    ∃ M N : Family (V d),MaxMatching (edges (graph d)) M ∧ IsMaximum (graph d) N ∧
      5*M.card<3*N.card := by
  obtain ⟨M,N,a,b,ma,na,_⟩ := sharp d (by omega)
  exact ⟨M,N,a,b,by omega⟩

#print axioms bipartite
#print axioms connected
#print axioms sharp
#print axioms unbounded_gap
end MaximumMatchingAugment.RegularMaximalSharpFamily
