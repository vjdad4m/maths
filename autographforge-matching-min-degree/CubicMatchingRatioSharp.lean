import CubicMatchingRatio

namespace MaximumMatchingAugment.CubicMatchingRatioSharp
open SimpleGraph Finset MatchingTotal
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

abbrev V := Fin 16

def lobe (x : V) : ℕ := (x.val-1)/5
def coord (x : V) : ℕ := (x.val-1)%5

def oneWay (a b : V) : Prop :=
  (a=0 ∧ b≠0 ∧ coord b=4) ∨
  (a≠0 ∧ b≠0 ∧ lobe a=lobe b ∧ coord a < coord b ∧
    ((coord b < 4 ∧ ¬(coord a=0 ∧ coord b=1)) ∨
      (coord b=4 ∧ coord a < 2)))
def E (a b : V) : Prop := oneWay a b ∨ oneWay b a
instance (a b : V) : Decidable (E a b) := by unfold E oneWay; infer_instance

def graph : SimpleGraph V where
  Adj := E
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨by
    intro x h
    change oneWay x x ∨ oneWay x x at h
    have e := h.elim id id
    unfold oneWay at e
    rcases e with e|e
    · exact e.2.1 e.1
    · exact lt_irrefl _ e.2.2.2.1⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel E)

theorem cubic : graph.IsRegularOfDegree 3 := by
  change ∀ v,graph.degree v=3
  decide +kernel

def level (x : V) : ℕ := if x=0 then 0 else if coord x=4 then 1
  else if coord x < 2 then 2 else 3

private theorem parent_exists : ∀ x : V,x≠0 → ∃ p,graph.Adj x p ∧ level p < level x :=
  by decide +kernel

theorem connected : graph.Connected := by
  have reached (x : V) : graph.Reachable x 0 := by
    induction e : level x using Nat.strong_induction_on generalizing x with
    | h k ih =>
      by_cases z : x=0
      · subst x; exact .rfl
      obtain ⟨p,a,b⟩ := parent_exists x z
      exact a.reachable.trans (ih (level p) (e ▸ b) p rfl)
  exact ⟨fun a b=>(reached a).trans (reached b).symm⟩

def blockA : Finset V := {1,2,3,4,5}
def blockB : Finset V := {6,7,8,9,10}
def blockC : Finset V := {11,12,13,14,15}

private theorem edge_location : ∀ a b,graph.Adj a b → 0∈({a,b}:Finset V) ∨
    ({a,b}:Finset V) ⊆ blockA ∨ ({a,b}:Finset V) ⊆ blockB ∨ ({a,b}:Finset V) ⊆ blockC := by
  decide +kernel

theorem matching_exact {M : Family V} (m : IsMaximum graph M) : M.card=7 := by
  classical
  let R := M.filter fun p=>0∈p
  let A := M.filter fun p=>p⊆blockA
  let B := M.filter fun p=>p⊆blockB
  let C := M.filter fun p=>p⊆blockC
  have rcap : R.card≤1 := by
    by_contra! h
    obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp h
    have pp := mem_filter.mp hp
    have qq := mem_filter.mp hq
    exact disjoint_left.mp (m.2.1 _ pp.1 _ qq.1 ne) pp.2 qq.2
  have lobe_cap (K : Finset V) (ks : K.card=5) :
      (M.filter fun p=>p⊆K).card≤2 := by
    let N := M.filter fun p=>p⊆K
    have usedsub : used N⊆K := by
      intro x hx
      obtain ⟨p,hp,xp⟩ := mem_used.mp hx
      exact (mem_filter.mp hp).2 xp
    have mat : Matching N := fun p hp q hq pq =>
      m.2.1 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 pq
    have eu : (used N).card=2*N.card := by
      unfold used
      change (N.biUnion (fun e=>e)).card=2*N.card
      rw [card_biUnion (fun p hp q hq pq=>mat p hp q hq pq)]
      calc
        _ = ∑ _e∈N,2 := sum_congr rfl fun e he=>by
          obtain ⟨a,b,ab,rfl⟩ := (edge_iff' graph _).mp (m.1 (mem_filter.mp he).1)
          exact card_pair ab.ne
        _ = _ := by simp [Nat.mul_comm]
    have cap := card_le_card usedsub
    rw [eu,ks] at cap
    change N.card≤2
    omega
  have a2 : A.card≤2 := lobe_cap _ (by decide)
  have b2 : B.card≤2 := lobe_cap _ (by decide)
  have c2 : C.card≤2 := lobe_cap _ (by decide)
  have sub : M⊆R∪A∪B∪C := by
    intro p hp
    obtain ⟨a,b,e,rfl⟩ := (edge_iff' graph _).mp (m.1 hp)
    rcases edge_location a b e with h|h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,h⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,h⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,h⟩)
  have cap := card_le_card sub
  have u1 := card_union_le R A
  have u2 := card_union_le (R∪A) B
  have u3 := card_union_le (R∪A∪B) C
  have low := cubic_matching_ratio graph m cubic
  rw [Fintype.card_fin] at low
  omega

theorem sharp : ∃ M : Family V, IsMaximum graph M ∧ graph.Connected ∧
    graph.IsRegularOfDegree 3 ∧ 7*graph.edgeFinset.card=24*M.card := by
  obtain ⟨M,m⟩ := exists_maximum graph
  have e : graph.edgeFinset.card=24 := by decide
  exact ⟨M,m,connected,cubic,by rw [e,matching_exact m]⟩

#print axioms sharp
end MaximumMatchingAugment.CubicMatchingRatioSharp
