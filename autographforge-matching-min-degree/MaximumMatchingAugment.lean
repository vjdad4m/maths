import MatchingTotal

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def IsMaximum (M : Family V) : Prop :=
  M⊆edges G ∧ Matching M ∧ ∀ N : Family V, N⊆edges G → Matching N → N.card≤M.card

theorem exists_maximum : ∃ M : Family V, IsMaximum G M := by
  classical
  let L := (edges G).powerset.filter Matching
  obtain ⟨M,hM,hm⟩ := exists_max_image L Finset.card (show L.Nonempty from
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Matching]⟩⟩)
  obtain ⟨a,b⟩ := mem_filter.mp hM
  exact ⟨M,mem_powerset.mp a,b,fun N sub m => hm N (mem_filter.mpr ⟨mem_powerset.mpr sub,m⟩)⟩

theorem edge_iff' (e : Finset V) :
    e∈edges G ↔ ∃ x y, G.Adj x y ∧ e={x,y} := by
  constructor
  · intro he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    induction p using Sym2.inductionOn with
    | _ x y => exact ⟨x,y,G.mem_edgeFinset.mp hp,Sym2.toFinset_mk_eq⟩
  · rintro ⟨x,y,ha,rfl⟩
    exact mem_image.mpr ⟨s(x,y),G.mem_edgeFinset.mpr ha,Sym2.toFinset_mk_eq⟩

def used (M : Family V) : Finset V := M.biUnion id

theorem mem_used {M : Family V} {v : V} :
    v ∈ used M ↔ ∃ p∈M, v∈p := Finset.mem_biUnion

theorem not_mem_used_of_mem {M : Family V} {p : Finset V} {x : V}
    (hx : x∉used M) (hp : p∈M) : x∉p := fun h => hx (mem_used.mpr ⟨p,hp,h⟩)

private theorem add_matching {M : Family V} {p : Finset V} (m : Matching M)
    (d : ∀ q∈M, Disjoint p q) : Matching (insert p M) := by
  intro a ha b hb ab
  rcases mem_insert.mp ha with eq|ha
  · subst a
    rcases mem_insert.mp hb with eq|hb
    · exact (ab eq.symm).elim
    · exact d b hb
  · rcases mem_insert.mp hb with eq|hb
    · subst b
      exact (d a ha).symm
    · exact m a ha b hb ab

/-- Two distinct unmatched vertices cannot be adjacent. -/
theorem adj_unmatched_impossible {M : Family V} (m : IsMaximum G M) {x y : V}
    (hx : x∉used M) (hy : y∉used M) (adj : G.Adj x y) : False := by
  let p : Finset V := {x,y}
  have d (q) (hq : q∈M) : Disjoint p q := by
    rw [Finset.disjoint_left]
    intro i hi hq'
    rcases (show i=x ∨ i=y by simpa [p] using hi) with rfl|rfl
    · exact not_mem_used_of_mem hx hq hq'
    · exact not_mem_used_of_mem hy hq hq'
  have np : p∉M := fun h => not_mem_used_of_mem hx h (by simp [p])
  have e : p∈edges G := (edge_iff' G _).mpr ⟨x,y,adj,rfl⟩
  have cap := m.2.2 (insert p M) (insert_subset e m.1) (add_matching m.2.1 d)
  rw [card_insert_of_notMem np] at cap
  omega

/-- Replacing one edge by two edges to distinct unmatched vertices augments. -/
theorem two_edge_augment_impossible {M : Family V} (m : IsMaximum G M)
    {x y a b : V} (hx : x∉used M) (hy : y∉used M) (xy : x≠y)
    (e : ({a,b}:Finset V)∈M) (ab : a≠b) (xa : G.Adj x a) (yb : G.Adj y b) : False := by
  let p : Finset V := {a,b}
  let l : Finset V := {x,a}
  let r : Finset V := {y,b}
  let N := M.erase p
  have ae : a∈p := mem_insert_self _ _
  have be : b∈p := mem_insert_of_mem (mem_singleton_self _)
  have xb : x≠b := fun eq => not_mem_used_of_mem hx e (eq.symm ▸ be)
  have ya : y≠a := fun eq => not_mem_used_of_mem hy e (eq.symm ▸ ae)
  have hn : N⊆M := erase_subset _ _
  have mm : Matching N := fun _ h _ j ne => m.2.1 _ (hn h) _ (hn j) ne
  have dp (q) (hq : q∈N) : Disjoint p q :=
    m.2.1 _ e _ (hn hq) (Ne.symm (ne_of_mem_erase hq))
  have dl (q) (hq : q∈N) : Disjoint l q := by
    rw [Finset.disjoint_left]
    intro i hi hq'
    rcases (show i=x ∨ i=a by simpa [l] using hi) with rfl|rfl
    · exact not_mem_used_of_mem hx (hn hq) hq'
    · exact Finset.disjoint_left.mp (dp q hq) ae hq'
  have dr (q) (hq : q∈N) : Disjoint r q := by
    rw [Finset.disjoint_left]
    intro i hi hq'
    rcases (show i=y ∨ i=b by simpa [r] using hi) with rfl|rfl
    · exact not_mem_used_of_mem hy (hn hq) hq'
    · exact Finset.disjoint_left.mp (dp q hq) be hq'
  have lr : Disjoint l r := by
    rw [Finset.disjoint_left]
    intro i hi hj
    rcases (show i=x ∨ i=a by simpa [l] using hi) with rfl|rfl
    · simp [r,xy,xb] at hj
    · simp [r,Ne.symm ya,ab] at hj
  have el : l∈edges G := (edge_iff' G _).mpr ⟨x,a,xa,rfl⟩
  have er : r∈edges G := (edge_iff' G _).mpr ⟨y,b,yb,rfl⟩
  have max := m.2.2 (insert l (insert r N)) (insert_subset el (insert_subset er (hn.trans m.1)))
    (add_matching (add_matching mm dr) (fun q h => (mem_insert.mp h).elim (fun eq=>eq ▸ lr) (dl q)))
  have rn : r∉N := fun h => not_mem_used_of_mem hy (hn h) (by simp [r])
  have ln : l∉insert r N := by
    intro h
    rcases mem_insert.mp h with eq|h
    · exact Finset.disjoint_left.mp lr (by simp [l] : x∈l) (eq ▸ (by simp [l] : x∈l))
    · exact not_mem_used_of_mem hx (hn h) (by simp [l])
  rw [card_insert_of_notMem ln,card_insert_of_notMem rn] at max
  have nc : N.card=M.card-1 := card_erase_of_mem e
  have mc : 0<M.card := card_pos.mpr ⟨p,e⟩
  omega

#print axioms two_edge_augment_impossible
end MaximumMatchingAugment
