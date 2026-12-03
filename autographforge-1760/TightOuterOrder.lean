import TightOuterDiameter

/-! The minimum order of equality graphs, with its parity correction. -/
namespace OuterDiameter
open Finset SimpleGraph
set_option maxHeartbeats 8500000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)

private theorem no_far_at_equality {S : Finset V} (P : LayerProfile G S)
    (tight : G.diam+1=2*S.card) :
    (S.filter (Far (G.dist P.source) P.left P.right)).card=0 := by
  have h := window_slack (G.dist P.source) S P.ordered P.right_le P.outliers P.first P.last P.middle
  omega

private theorem short_boundary {S : Finset V} (P : LayerProfile G S)
    (tight : G.diam+1=2*S.card) : P.left≤1 ∧ G.diam≤P.right+1 := by
  have h := no_far_at_equality G P tight
  constructor
  · by_contra! bad
    have hz : G.dist P.source P.source=0 := dist_self
    have y : Far (G.dist P.source) P.left P.right P.source := Or.inl (by omega)
    have m := P.extreme_mem P.source (far_extreme y)
    have a := card_pos.mpr ⟨P.source,mem_filter.mpr ⟨m,y⟩⟩
    omega
  · by_contra! bad
    have ht := P.diameter_at
    have y : Far (G.dist P.source) P.left P.right P.target := Or.inr (by omega)
    have m := P.extreme_mem P.target (far_extreme y)
    have a := card_pos.mpr ⟨P.target,mem_filter.mpr ⟨m,y⟩⟩
    omega

private theorem odd_boundary {S : Finset V} (P : LayerProfile G S)
    (tight : G.diam+1=2*S.card) (odd : S.card%2=1) :
    ¬ (P.left=1 ∧ P.right+1=G.diam) := by
  rintro ⟨leftEq,rightEq⟩
  let m := S.card/2
  have kEq : S.card=2*m+1 := by dsimp [m]; omega
  have L : G.diam=4*m+1 := by omega
  have ord := P.ordered
  have m0 : 0<m := by omega
  have source_zero : G.dist P.source P.source=0 := dist_self
  have target_end := P.diameter_at
  have source_in : P.source∈S := P.extreme_mem _ (Or.inl (by omega))
  have target_in : P.target∈S := P.extreme_mem _ (Or.inr (by omega))
  have differ : P.source≠P.target := by
    intro e
    rw [←e,dist_self] at target_end
    omega
  let Q := S\{P.source,P.target}
  let cells (i : Fin m) := S.filter (Near (G.dist P.source) (4*i.val+3))
  have enough (i : Fin m) : 2≤(cells i).card := by
    have l := i.isLt
    exact P.middle (4*i.val+3) (by omega) (by omega)
  have split (i j : Fin m) (ne : i≠j) : Disjoint (cells i) (cells j) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have p := (mem_filter.mp hx).2
    have q := (mem_filter.mp hy).2
    rcases p with ⟨l1,l2⟩
    rcases q with ⟨r1,r2⟩
    apply ne
    apply Fin.ext
    omega
  have sub (i : Fin m) : cells i⊆Q := by
    intro x hx
    obtain ⟨xs,l,r⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨xs,?_⟩
    intro forb
    rcases mem_insert.mp forb with e|e
    · rw [e,source_zero] at l r
      omega
    · have e' := mem_singleton.mp e
      rw [e',target_end] at l r
      have hi := i.isLt
      omega
  let UU := (univ : Finset (Fin m)).biUnion cells
  have UQ : UU⊆Q := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact sub i hi
  have low : 2*m≤UU.card := by
    change 2*m≤((univ : Finset (Fin m)).biUnion cells).card
    rw [card_biUnion]
    · have w := sum_le_sum (s:=(univ : Finset (Fin m))) (fun i _=>enough i)
      simp only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at w
      simpa only [Nat.mul_comm] using w
    · intro i _ j _ ne
      exact split i j ne
  have pairIn : ({P.source,P.target} : Finset V)⊆S := by
    intro x hx
    rcases mem_insert.mp hx with hx|hx
    · exact hx.symm ▸ source_in
    · exact (mem_singleton.mp hx).symm ▸ target_in
  have qsize : Q.card=S.card-2 := by
    change (S\{P.source,P.target}).card=S.card-2
    rw [card_sdiff_of_subset pairIn,card_pair differ]
  have z := low.trans (card_le_card UQ)
  rw [qsize,kEq] at z
  omega

theorem extremal_order_lower (conn : G.Connected)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    {S : Finset V} (ok : OuterDominates G S) (tight : G.diam+1=2*S.card) :
    3*S.card-(if S.card%2=0 then 2 else 1)≤Fintype.card V := by
  obtain ⟨P⟩ := outer_layers G conn tri ok
  obtain ⟨l,r⟩ := short_boundary G P tight
  have C := P.vertexOutsideCard
  have bL := P.right_le
  have n := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at n
  by_cases even : S.card%2=0
  · rw [if_pos even]
    omega
  · rw [if_neg even]
    have odd : S.card%2=1 := by omega
    have other := odd_boundary G P tight odd
    omega

theorem extremal_gamma_order_lower (conn : G.Connected)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (feasible : ∃ S : Finset V,OuterDominates G S)
    (tight : G.diam+1=2*gamma G) :
    3*gamma G-(if gamma G%2=0 then 2 else 1)≤Fintype.card V := by
  obtain ⟨S,Sgood⟩ := feasible
  have existsGood : {n : ℕ | ∃ D : Finset V,OuterDominates G D ∧ D.card=n}.Nonempty :=
    ⟨S.card,S,Sgood,rfl⟩
  have mem := Nat.sInf_mem existsGood
  change ∃ D : Finset V,OuterDominates G D ∧ D.card=gamma G at mem
  obtain ⟨D,good,eq⟩ := mem
  rw [←eq] at tight ⊢
  exact extremal_order_lower G conn tri good tight

theorem tight_witness_order (k : ℕ) (pos : 0<k) :
    Fintype.card (Tight.T k)=3*k-(if k%2=0 then 2 else 1) := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  unfold Tight.count Tight.top Tight.off
  split <;> omega

#print axioms extremal_gamma_order_lower
#print axioms tight_witness_order
end OuterDiameter
