import BipartiteRegularCuts

namespace BipartiteRegularTriameter
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

private theorem crossing (h : G.Connected) (P : V→Prop) {a b : V} (ha : P a) (hb : ¬P b) :
    ∃ u v,P u ∧ ¬P v ∧ G.Adj u v := by
  by_contra no
  apply hb
  clear hb
  have r := (G.reachable_iff_reflTransGen a b).mp (h a b)
  induction r with
  | refl => exact ha
  | tail _ e ih =>
    by_contra neg
    exact no ⟨_,_,ih,neg,e⟩

private theorem adj_step (conn : G.Connected) (root : V) {a b : V} (e : G.Adj a b) :
    G.dist root b≤G.dist root a+1 := by
  have q := conn.dist_triangle (u:=root) (v:=a) (w:=b)
  rwa [dist_eq_one_iff_adj.mpr e] at q

noncomputable def layer (x : V) (k : ℕ) : Finset V := univ.filter (fun y=>G.dist x y=k)
noncomputable def ball (x : V) (k : ℕ) : Finset V := univ.filter (fun y=>G.dist x y≤k)

theorem layer_two {d : ℕ} (reg : ∀ x,G.degree x=d) (c : V→Fin 2)
    (color : ∀ {x y},G.Adj x y→c x≠c y) (conn : G.Connected)
    (root far : V) (k : ℕ) (pos : 0<k) (less : k<G.dist root far) :
    2≤(layer G root k).card := by
  let P : V→Prop := fun x=>G.dist root x<k
  have p0 : P root := by dsimp [P]; simpa using pos
  have pf : ¬P far := by dsimp [P]; omega
  obtain ⟨a,z,aP,zP,az⟩ := crossing G conn P p0 pf
  have edge := adj_step G conn root az
  have zd : G.dist root z=k := by dsimp [P] at aP zP; omega
  let S := layer G root k
  have zm : z∈S := by simp [S,layer,zd]
  by_contra! few
  have uniq (x : V) (dx : G.dist root x=k) : x=z := by
    have xm : x∈S := by simp [S,layer,dx]
    by_contra ne
    have le : 1<S.card := one_lt_card.mpr ⟨x,xm,z,zm,ne⟩
    change S.card<2 at few
    omega
  let U := (univ : Finset V).filter P
  have av : a∈U := mem_filter.mpr ⟨mem_univ _,aP⟩
  have zv : z∉U := fun h=>zP (mem_filter.mp h).2
  have gate (u : V) (hu : u∈U) (v : V) (hv : v∉U) (uv : G.Adj u v) : v=z := by
    have up := (mem_filter.mp hu).2
    have notp : ¬P v := fun h=>hv (mem_filter.mpr ⟨mem_univ _,h⟩)
    have cut := adj_step G conn root uv
    dsimp [P] at up notp
    exact uniq v (by omega)
  have rootLe : G.dist root root≤k := by simp
  have farN : ¬G.dist root far≤k := by omega
  obtain ⟨b,y,bLe,yN,by'⟩ := crossing G conn (fun w=>G.dist root w≤k) rootLe farN
  have cut := adj_step G conn root by'
  have beq : b=z := uniq b (by omega)
  have yz : G.Adj z y := beq ▸ by'
  have youtside : y∉U := fun h=>yN (Nat.le_of_lt (mem_filter.mp h).2)
  exact no_singleton_gate G reg c color U z zv gate ⟨a,av,az.symm⟩ ⟨y,youtside,yz⟩

theorem ball_lower {d : ℕ} (reg : ∀ x,G.degree x=d) (c : V→Fin 2)
    (color : ∀ {x y},G.Adj x y→c x≠c y) (conn : G.Connected)
    (root far : V) (r : ℕ) (less : r<G.dist root far) :
    2*r+1≤(ball G root r).card := by
  induction r with
  | zero =>
    have m : root∈ball G root 0 := by simp [ball]
    exact card_pos.mpr ⟨root,m⟩
  | succ r ih =>
    have ih := ih (by omega)
    have layerCount := layer_two G reg c color conn root far (r+1) (by omega) less
    have dis : Disjoint (ball G root r) (layer G root (r+1)) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have a : G.dist root x≤r := (mem_filter.mp hx).2
      have b : G.dist root x=r+1 := (mem_filter.mp hy).2
      omega
    have eq : ball G root (r+1)=ball G root r∪layer G root (r+1) := by
      ext x
      simp [ball,layer]
      omega
    rw [eq,card_union_of_disjoint dis]
    omega

#print axioms ball_lower
end BipartiteRegularTriameter
