import CubicMatchingIndependence
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace BipartiteRegularTriameter
open Finset SimpleGraph CubicMatchingIndependence
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

lemma opposite {a b : Fin 2} (ha : a≠b) : a.val+b.val=1 := by
  have h : a.val≠b.val := fun e=>ha (Fin.ext e)
  have al := a.isLt
  have bl := b.isLt
  omega

private theorem cross_regular {d : ℕ} (reg : ∀ x,G.degree x=d) (S T : Finset V)
    (all : ∀ x∈S,∀ y,G.Adj x y→y∈T) : cross G S T=d*S.card := by
  have eq (x) (hx : x∈S) : (T.filter fun y=>G.Adj x y)=G.neighborFinset x := by
    ext y
    simp only [mem_filter,mem_neighborFinset]
    exact ⟨fun h=>h.2,fun h=>⟨all x hx y h,h⟩⟩
  unfold cross
  calc
    _ = ∑ x∈S,d := sum_congr rfl (fun x hx=>by rw [eq x hx,card_neighborFinset_eq_degree,reg])
    _ = _ := by simp [Nat.mul_comm]

private theorem cross_insert_right (R S : Finset V) {z : V} (hz : z∉S) :
    cross G R (insert z S)=cross G R S+cross G R {z} := by
  rw [cross_symm G R (insert z S),cross_symm G R S,cross_symm G R {z}]
  unfold cross
  rw [sum_insert hz,sum_singleton]
  omega

theorem no_singleton_gate {d : ℕ} (reg : ∀ x,G.degree x=d) (c : V→Fin 2)
    (color : ∀ {x y},G.Adj x y→c x≠c y)
    (U : Finset V) (z : V) (zu : z∉U)
    (gate : ∀ x∈U,∀y∉U,G.Adj x y→y=z)
    (inN : ∃ x∈U,G.Adj z x) (outN : ∃ y∉U,G.Adj z y) : False := by
  let S := U.filter (fun x=>c x=c z)
  let T := U.filter (fun x=>c x≠c z)
  obtain ⟨a,aU,za⟩ := inN
  obtain ⟨b,bU,zb⟩ := outN
  have AS : cross G S T=d*S.card := by
    apply cross_regular G reg
    intro x hs y xy
    obtain ⟨xu,xc⟩ := mem_filter.mp hs
    have other : c y≠c z := fun e=>color xy (xc.trans e.symm)
    have yu : y∈U := by
      by_contra h
      exact other (congrArg c (gate x xu y h xy))
    exact mem_filter.mpr ⟨yu,other⟩
  have AT : cross G T (insert z S)=d*T.card := by
    apply cross_regular G reg
    intro x ht y xy
    obtain ⟨xu,xc⟩ := mem_filter.mp ht
    by_cases yu : y∈U
    · have ycol : c y=c z := by
        have h := opposite (color xy)
        have h' := opposite xc
        exact Fin.ext (by omega)
      exact mem_insert_of_mem (mem_filter.mpr ⟨yu,ycol⟩)
    · exact mem_insert.mpr (Or.inl (gate x xu y yu xy))
  let Q := T.filter (fun x=>G.Adj z x)
  have term : cross G T {z}=Q.card := by rw [cross_symm]; simp [cross,Q]
  have zz : z∉S := fun e=>zu (mem_filter.mp e).1
  rw [cross_insert_right G T S zz,cross_symm G T S,AS,term] at AT
  have aq : a∈Q := mem_filter.mpr ⟨mem_filter.mpr ⟨aU,(color za).symm⟩,za⟩
  have pos : 0<Q.card := card_pos.mpr ⟨a,aq⟩
  have sub : Q⊆(G.neighborFinset z).erase b := by
    intro x hx
    have ⟨inner,zx⟩ := mem_filter.mp hx
    have ne : x≠b := fun e=>bU (e ▸ (mem_filter.mp inner).1)
    exact mem_erase.mpr ⟨ne,(G.mem_neighborFinset z x).mpr zx⟩
  have lim := card_le_card sub
  have bmem : b∈G.neighborFinset z := (G.mem_neighborFinset z b).mpr zb
  rw [card_erase_of_mem bmem,card_neighborFinset_eq_degree,reg] at lim
  have dpos : 0<d := by omega
  have grows : S.card<T.card := by
    by_contra! h
    have p := Nat.mul_le_mul_left d h
    omega
  have mul := Nat.mul_le_mul_left d (show S.card+1≤T.card by omega)
  rw [Nat.mul_add,Nat.mul_one] at mul
  omega

theorem even_order {d : ℕ} (hd : 0<d) (reg : ∀ x,G.degree x=d) (c : V→Fin 2)
    (color : ∀ {x y},G.Adj x y→c x≠c y) : Even (Fintype.card V) := by
  let A := (univ : Finset V).filter (fun x=>c x=0)
  let B := (univ : Finset V).filter (fun x=>c x≠0)
  have meet : Disjoint A B := Finset.disjoint_left.mpr (fun _ ha hb=>(mem_filter.mp hb).2 (mem_filter.mp ha).2)
  have join : A∪B=univ := by ext x; simp [A,B,em]
  have sizes : A.card+B.card=Fintype.card V := by rw [←card_union_of_disjoint meet,join,card_univ]
  have p : cross G A B=d*A.card := by
    apply cross_regular G reg
    intro x hx y xy
    exact mem_filter.mpr ⟨mem_univ _,fun h=>color xy ((mem_filter.mp hx).2.trans h.symm)⟩
  have q : cross G B A=d*B.card := by
    apply cross_regular G reg
    intro x hx y xy
    have colx : c x≠(0:Fin 2) := (mem_filter.mp hx).2
    have coly : c y=0 := by
      have s := opposite (color xy)
      have r := opposite colx
      exact Fin.ext (by omega)
    exact mem_filter.mpr ⟨mem_univ _,coly⟩
  rw [cross_symm G B A,p] at q
  have eq := Nat.eq_of_mul_eq_mul_left hd q
  exact ⟨A.card,by omega⟩

#print axioms no_singleton_gate
#print axioms even_order
end BipartiteRegularTriameter
