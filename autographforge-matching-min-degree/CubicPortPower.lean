import TreeCherryPower

namespace MaximumMatchingAugment.CubicPortPower
open SimpleGraph Finset
open MaximumMatchingAugment.TreeCherryZeroForcing (Observed power)

abbrev V := Fin 30
abbrev I := Fin 5
def port (i : I) : V := ⟨5+5*i.val,by have := i.isLt; omega⟩
def u (i : I) : V := ⟨6+5*i.val,by have := i.isLt; omega⟩
def v (i : I) : V := ⟨7+5*i.val,by have := i.isLt; omega⟩
def x (i : I) : V := ⟨8+5*i.val,by have := i.isLt; omega⟩
def y (i : I) : V := ⟨9+5*i.val,by have := i.isLt; omega⟩
def twins (i : I) : Finset V := {u i,v i}
def other (i : I) : Finset V := {port i,x i,y i}
def patch (i : I) : Finset V := twins i ∪ other i

def oriented (a b : V) : Prop :=
  (a.val < 5 ∧ b.val < 5 ∧ (a.val+1=b.val ∨ (a.val=4 ∧ b.val=0))) ∨
  ∃ i : I, (a.val=i.val ∧ b=port i) ∨ (a∈twins i ∧ b∈other i) ∨ (a=x i ∧ b=y i)

instance (a b : V) : Decidable (oriented a b) := by unfold oriented; infer_instance

def graph : SimpleGraph V where
  Adj a b := a≠b ∧ (oriented a b ∨ oriented b a)
  symm := ⟨fun _ _ h=>⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

instance : DecidableRel graph.Adj := fun a b => show Decidable (a≠b ∧ _) by infer_instance

private theorem to_earlier (a : V) : a=0 ∨ ∃ b : V, b.val<a.val ∧ graph.Adj a b := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr ⟨0,by decide,by decide⟩
  · exact Or.inr ⟨1,by decide,by decide⟩
  · exact Or.inr ⟨2,by decide,by decide⟩
  · exact Or.inr ⟨3,by decide,by decide⟩
  · exact Or.inr ⟨0,by decide,by decide⟩
  · exact Or.inr ⟨5,by decide,by decide⟩
  · exact Or.inr ⟨5,by decide,by decide⟩
  · exact Or.inr ⟨6,by decide,by decide⟩
  · exact Or.inr ⟨6,by decide,by decide⟩
  · exact Or.inr ⟨1,by decide,by decide⟩
  · exact Or.inr ⟨10,by decide,by decide⟩
  · exact Or.inr ⟨10,by decide,by decide⟩
  · exact Or.inr ⟨11,by decide,by decide⟩
  · exact Or.inr ⟨11,by decide,by decide⟩
  · exact Or.inr ⟨2,by decide,by decide⟩
  · exact Or.inr ⟨15,by decide,by decide⟩
  · exact Or.inr ⟨15,by decide,by decide⟩
  · exact Or.inr ⟨16,by decide,by decide⟩
  · exact Or.inr ⟨16,by decide,by decide⟩
  · exact Or.inr ⟨3,by decide,by decide⟩
  · exact Or.inr ⟨20,by decide,by decide⟩
  · exact Or.inr ⟨20,by decide,by decide⟩
  · exact Or.inr ⟨21,by decide,by decide⟩
  · exact Or.inr ⟨21,by decide,by decide⟩
  · exact Or.inr ⟨4,by decide,by decide⟩
  · exact Or.inr ⟨25,by decide,by decide⟩
  · exact Or.inr ⟨25,by decide,by decide⟩
  · exact Or.inr ⟨26,by decide,by decide⟩
  · exact Or.inr ⟨26,by decide,by decide⟩

private theorem reach_zero (a : V) : graph.Reachable a 0 := by
  rcases to_earlier a with rfl|⟨b,h,e⟩
  · exact .rfl
  · exact e.reachable.trans (reach_zero b)
termination_by a.val

theorem connected : graph.Connected :=
  ⟨fun a b=>(reach_zero a).trans (reach_zero b).symm⟩

theorem cubic : ∀ a, graph.degree a=3 := by decide
theorem max_degree : graph.maxDegree=3 := by decide

private theorem twins_adj : ∀ i a b, a∈twins i → (graph.Adj a b ↔ b∈other i) := by decide
private theorem patch_disjoint : ∀ i j,i≠j → Disjoint (patch i) (patch j) := by decide
private theorem swap_twin : ∀ i a, a∈twins i → ∃ t∈twins i,t≠a := by decide

private theorem no_observation {S : Finset V} (i : I) (out : Disjoint S (patch i))
    {a : V} (h : Observed graph S a) : a∉twins i := by
  induction h with
  | @root a ha => exact fun m=>disjoint_left.mp out ha (mem_union_left _ m)
  | @neighbor a b hb e =>
    exact fun m=>disjoint_left.mp out hb (mem_union_right _ ((twins_adj i a b m).mp e))
  | @force a b e ob all ihb ih =>
    intro m
    obtain ⟨t,mt,nt⟩ := swap_twin i a m
    exact ih t ((twins_adj i t b mt).mpr ((twins_adj i a b m).mp e)).symm nt mt

theorem power_lower : 5≤power graph := by
  classical
  have ex : {n | ∃ S : Finset V, n=S.card ∧ ∀ a,Observed graph S a}.Nonempty :=
    ⟨_,univ,rfl,fun _=>Observed.root (mem_univ _)⟩
  obtain ⟨S,hs,h⟩ := Nat.sInf_mem ex
  have hit (i : I) : ∃ a∈S,a∈patch i := by
    by_contra! h'
    exact no_observation i (disjoint_left.mpr h') (h (u i)) (by simp [twins])
  choose a seedMem ac using hit
  let f (i : I) : S := ⟨a i,seedMem i⟩
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    have q : a i=a j := congrArg Subtype.val e
    exact disjoint_left.mp (patch_disjoint i j ne) (ac i) (by rw [q]; exact ac j)
  have size := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin,Fintype.card_coe] at size
  unfold power
  rw [hs]
  exact size

def seeds : Finset V := {6,11,16,21,26}

private def core (i : I) : V := ⟨i.val,by have := i.isLt; omega⟩
private theorem seed_u : ∀ i, u i∈seeds := by decide
private theorem port_u : ∀ i, graph.Adj (port i) (u i) := by decide
private theorem x_u : ∀ i, graph.Adj (x i) (u i) := by decide
private theorem y_u : ∀ i, graph.Adj (y i) (u i) := by decide
private theorem v_x : ∀ i, graph.Adj (v i) (x i) := by decide
private theorem core_port : ∀ i, graph.Adj (core i) (port i) := by decide
private theorem x_other : ∀ i t, graph.Adj (x i) t → t≠v i → t=u i ∨ t=y i := by decide
private theorem port_other : ∀ i t, graph.Adj (port i) t → t≠core i → t=u i ∨ t=v i := by decide
private theorem u_obs (i : I) : Observed graph seeds (u i) := .root (seed_u i)
private theorem port_obs (i : I) : Observed graph seeds (port i) := .neighbor (seed_u i) (port_u i)
private theorem x_obs (i : I) : Observed graph seeds (x i) := .neighbor (seed_u i) (x_u i)
private theorem y_obs (i : I) : Observed graph seeds (y i) := .neighbor (seed_u i) (y_u i)
private theorem v_obs (i : I) : Observed graph seeds (v i) := by
  refine .force (v_x i) (x_obs i) ?_
  intro t e n
  rcases x_other i t e n with rfl|rfl
  · exact u_obs i
  · exact y_obs i
private theorem core_obs (i : I) : Observed graph seeds (core i) := by
  refine .force (core_port i) (port_obs i) ?_
  intro t e n
  rcases port_other i t e n with rfl|rfl
  · exact u_obs i
  · exact v_obs i

private theorem vertex_obs (a : V) : Observed graph seeds a := by
  fin_cases a
  · exact core_obs 0
  · exact core_obs 1
  · exact core_obs 2
  · exact core_obs 3
  · exact core_obs 4
  · exact port_obs 0
  · exact u_obs 0
  · exact v_obs 0
  · exact x_obs 0
  · exact y_obs 0
  · exact port_obs 1
  · exact u_obs 1
  · exact v_obs 1
  · exact x_obs 1
  · exact y_obs 1
  · exact port_obs 2
  · exact u_obs 2
  · exact v_obs 2
  · exact x_obs 2
  · exact y_obs 2
  · exact port_obs 3
  · exact u_obs 3
  · exact v_obs 3
  · exact x_obs 3
  · exact y_obs 3
  · exact port_obs 4
  · exact u_obs 4
  · exact v_obs 4
  · exact x_obs 4
  · exact y_obs 4

theorem power_exact : power graph=5 := by
  apply le_antisymm _ power_lower
  exact Nat.sInf_le ⟨seeds,by decide,vertex_obs⟩

theorem induced_claw :
    graph.Adj 0 1 ∧ graph.Adj 0 4 ∧ graph.Adj 0 5 ∧
    ¬graph.Adj 1 4 ∧ ¬graph.Adj 1 5 ∧ ¬graph.Adj 4 5 := by decide

theorem strict_hypothesis : 4*graph.maxDegree<3*power graph := by
  rw [max_degree,power_exact]
  decide

#print axioms connected
#print axioms cubic
#print axioms power_exact
#print axioms induced_claw
#print axioms strict_hypothesis
end MaximumMatchingAugment.CubicPortPower
