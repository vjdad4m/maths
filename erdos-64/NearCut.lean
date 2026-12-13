import Parity

/-!
# Three colors at an almost bipartite cut

For a cut with two more rows than intact columns, the parity obstruction
forces a coloring by the three nonempty subsets of a fixed pair of rows.
-/
namespace Erdos64.Core
open SimpleGraph Finset
open scoped symmDiff
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {U B s t : Finset V} {a x y : V}

def syndrome (G : SimpleGraph V) [DecidableRel G.Adj] (B s : Finset V) :=
  B.filter (fun v => hits G v s % 2 = 1)

theorem syn_xor (G : SimpleGraph V) [DecidableRel G.Adj] (B s t : Finset V) :
    syndrome G B (s ∆ t) = syndrome G B s ∆ syndrome G B t := by
  ext v
  by_cases hv : v ∈ B
  · let x := G.neighborFinset v ∩ s
    let y := G.neighborFinset v ∩ t
    have eq : G.neighborFinset v ∩ (s ∆ t) = (x \ y) ∪ (y \ x) := by
      ext w
      simp only [mem_inter,mem_symmDiff,x,y,mem_union,mem_sdiff]
      tauto
    have dj : Disjoint (x \ y) (y \ x) :=
      disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1)
    simp only [syndrome,mem_filter,mem_symmDiff,hv,true_and,hits,eq,card_union_of_disjoint dj]
    have hx := card_sdiff_add_card_inter x y
    have hy := card_sdiff_add_card_inter y x
    rw [inter_comm y x] at hy
    unfold x y at *
    omega
  simp [syndrome,hv,mem_symmDiff]

theorem syn_one (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (x : V) :
    syndrome G B {x} = G.neighborFinset x ∩ B := by
  ext v
  rw [syndrome,mem_filter,hit_formula,sum_singleton,mem_inter,G.mem_neighborFinset,G.adj_comm x v]
  split <;> simp_all

omit [Fintype V] in
theorem xor_sub (hs : s ⊆ U) (ht : t ⊆ U) : s ∆ t ⊆ U := by
  intro x hx
  exact (mem_symmDiff.mp hx).elim (fun h => hs h.1) (fun h => ht h.1)

/-- Intact columns have three neighbors across the cut. -/
structure Cut (G : SimpleGraph V) [DecidableRel G.Adj] (U B : Finset V) : Prop where
  dis : Disjoint U B
  rows : ∀ v ∈ B, hits G v U ≤ 3
  cols : ∀ x ∈ U, hits G x B = 3

theorem Cut.no_short (h : Cut G U B) (sm : Smaller V) (no : ¬ Power G)
    (hs : s ⊆ U) (few : #(syndrome G B s) ≤ 1) : s = ∅ := by
  by_contra empty
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr empty
  have big : 1 < #s := by
    by_contra! bad
    have eq : s = {x} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hx)
      (by rwa [card_singleton]) |>.symm
    rw [eq,syn_one] at few
    have hi := h.cols _ (hs hx)
    unfold hits at hi
    omega
  have row : ∃ b ∈ B, syndrome G B s ⊆ {b} := by
    rcases (syndrome G B s).eq_empty_or_nonempty with he | ⟨b,hb⟩
    · have pos : 0 < hits G x B := by rw [h.cols x (hs hx)]; decide
      obtain ⟨b,hb⟩ := card_pos.mp pos
      exact ⟨b,(mem_inter.mp hb).2,by simp [he]⟩
    exact ⟨b,(mem_filter.mp hb).1,fun v hv => mem_singleton.mpr (card_le_one.mp few _ hv _ hb)⟩
  obtain ⟨b,hb,sub⟩ := row
  apply one_row sm no hb big (Disjoint.mono_left hs h.dis)
    (fun v hv => (hit_mono G v hs).trans (h.rows v hv)) _ (fun v hv => (h.cols v (hs hv)).ge)
  intro v hv
  obtain ⟨ne,hv'⟩ := mem_erase.mp hv
  have hh : hits G v s % 2 ≠ 1 := fun he =>
    ne (mem_singleton.mp (sub (mem_filter.mpr ⟨hv',he⟩)))
  omega

theorem Cut.no_pair (h : Cut G U B) (sm : Smaller V) (no : ¬ Power G)
    (hs : s ⊆ U) (ha : a ∈ U) (pair : #(syndrome G B s) = 2)
    (inside : syndrome G B s ⊆ G.neighborFinset a ∩ B) : False := by
  have few : #(syndrome G B (s ∆ {a})) ≤ 1 := by
    rw [syn_xor,syn_one,symmDiff_of_le (show syndrome G B s ≤ G.neighborFinset a ∩ B from inside),
      card_sdiff inside,pair]
    have hi := h.cols a ha
    unfold hits at hi
    omega
  have eq := symmDiff_eq_empty.mp (h.no_short sm no
    (xor_sub hs (singleton_subset_iff.mpr ha)) few)
  rw [eq,syn_one] at pair
  have hi := h.cols a ha
  unfold hits at hi
  omega

/-- Omitting any two coordinates in a single column preserves injectivity. -/
theorem Cut.drop_pair (h : Cut G U B) (sm : Smaller V) (no : ¬ Power G)
    (ha : a ∈ U) {D : Finset V} (hd : D ⊆ G.neighborFinset a ∩ B) (two : #D = 2) :
    Set.InjOn (syndrome G (B \ D)) ↑U.powerset := by
  intro s hs t ht eq
  have sub := xor_sub (mem_powerset.mp hs) (mem_powerset.mp ht)
  have zero : syndrome G (B \ D) (s ∆ t) = ∅ := by
    rw [syn_xor,eq,symmDiff_eq_empty]
  have small : syndrome G B (s ∆ t) ⊆ D := by
    intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    by_contra out
    have hm : v ∈ syndrome G (B \ D) (s ∆ t) := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv,out⟩,he⟩
    simp [zero] at hm
  have bound := card_le_card small
  by_cases few : #(syndrome G B (s ∆ t)) ≤ 1
  · exact symmDiff_eq_empty.mp (h.no_short sm no sub few)
  exact (h.no_pair sm no sub ha (by omega) (Subset.trans small hd)).elim

/-- A pair at a column with only two contacts is also forbidden, even
though that column was omitted from U. Adding it incurs exactly one defect. -/
theorem Cut.no_extra_pair (h : Cut G U B) (sm : Smaller V) (no : ¬ Power G)
    (rows : ∀ v ∈ B, G.degree v ≤ 3)
    (hs : s ⊆ U) (out : a ∉ B) (two : hits G a B = 2)
    (pair : #(syndrome G B s) = 2) (inside : syndrome G B s ⊆ G.neighborFinset a ∩ B) : False := by
  have eq := eq_of_subset_of_card_le inside (show #(G.neighborFinset a ∩ B) ≤ _ by unfold hits at two; omega)
  have ne : a ∉ s := fun ha => (by have := h.cols a (hs ha); omega)
  have hn : s.Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty] at pair
    simp [syndrome,hits] at pair
  have big : 1 < #(s ∆ {a}) := by
    have e : s ∆ {a} = insert a s := by
      ext v
      by_cases he : v = a <;> simp [he,ne,mem_symmDiff]
    rw [e,card_insert_of_not_mem ne]
    exact Nat.succ_lt_succ (card_pos.mpr hn)
  have zero : syndrome G B (s ∆ {a}) = ∅ := by
    rw [syn_xor,syn_one,eq,symmDiff_eq_empty]
  have rest (z : V) (hz : z ∈ s ∆ {a}) : z ∈ U ∨ z = a :=
    (mem_symmDiff.mp hz).imp (fun f => hs f.1) (fun f => mem_singleton.mp f.1)
  have dis : Disjoint (s ∆ {a}) B := by
    refine disjoint_left.mpr ?_
    intro z hz
    rcases rest z hz with hu | rfl
    · exact disjoint_left.mp h.dis hu
    · exact out
  apply parity_obstruction (a := a) sm no big dis
  · intro v hv
    have he : hits G v (s ∆ {a}) % 2 ≠ 1 := by
      intro bad
      have hh : v ∈ syndrome G B (s ∆ {a}) := mem_filter.mpr ⟨hv,bad⟩
      simp [zero] at hh
    refine ⟨by omega,?_⟩
    have le : hits G v (s ∆ {a}) ≤ #(G.neighborFinset v) := card_le_card inter_subset_left
    rw [G.card_neighborFinset_eq_degree] at le
    exact le.trans (rows v hv)
  exact fun z hz za => (h.cols z ((rest z hz).resolve_right za)).ge

theorem Cut.solve (h : Cut G U B) (sm : Smaller V) (no : ¬ Power G)
    (size : #B = #U + 2) (ha : a ∈ U) {D : Finset V}
    (hd : D ⊆ G.neighborFinset a ∩ B) (two : #D = 2) (x : V) :
    ∃ s ⊆ U, syndrome G (B \ D) s = {x} ∩ (B \ D) := by
  let T := B \ D
  have sz : #T = #U := by
    have sub : D ⊆ B := Subset.trans hd inter_subset_right
    unfold T
    rw [card_sdiff sub,size,two]
    omega
  have eq : U.powerset.image (syndrome G T) = T.powerset := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨s,_,rfl⟩ := mem_image.mp ht
      exact mem_powerset.mpr (filter_subset _ _)
    rw [card_image_of_injOn (h.drop_pair sm no ha hd two),card_powerset,card_powerset,sz]
  have mem : {x} ∩ T ∈ T.powerset := mem_powerset.mpr inter_subset_right
  rw [← eq] at mem
  obtain ⟨s,hs,hh⟩ := mem_image.mp mem
  exact ⟨s,mem_powerset.mp hs,hh⟩

omit [Fintype V] in
theorem same_remainder (eq : s ∆ {x} = t ∆ {y}) (ne : x ≠ y) :
    s ∆ t = {x,y} := by
  ext w
  have he : w ∈ s ∆ {x} ↔ w ∈ t ∆ {y} := by rw [eq]
  by_cases a : w = x
  · subst w
    simp [mem_symmDiff,ne] at he ⊢
    tauto
  by_cases b : w = y
  · subst w
    simp [mem_symmDiff,a] at he ⊢
    tauto
  simp [mem_symmDiff,a,b] at he ⊢
  tauto

/-- At most three colors suffice. At every intact column, and at every
outside vertex having exactly two contacts, the contacts have distinct colors. -/
theorem Cut.rainbow (h : Cut G U B) (sm : Smaller V) (no : ¬ Power G)
    (rows : ∀ v ∈ B, G.degree v ≤ 3)
    (size : #B = #U + 2) (hn : U.Nonempty) :
    ∃ f : V → Finset V, #(B.image f) ≤ 3 ∧
      ∀ a ∉ B, a ∈ U ∨ hits G a B = 2 →
        Set.InjOn f ↑(G.neighborFinset a ∩ B) := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (show 1 < hits G a B by rw [h.cols a ha]; decide)
  let D : Finset V := {u,v}
  have two : #D = 2 := card_pair ne
  have hd : D ⊆ G.neighborFinset a ∩ B := insert_subset hu (singleton_subset_iff.mpr hv)
  choose r sub residual using h.solve sm no size ha hd two
  let f (x : V) := syndrome G B (r x) ∆ {x}
  have rep (x : V) (hx : x ∈ B) : f x ∈ D.powerset.erase ∅ := by
    apply mem_erase.mpr
    constructor
    · intro empty
      have eq : syndrome G B (r x) = {x} := symmDiff_eq_empty.mp empty
      have ex := h.no_short sm no (sub x) (by rw [eq,card_singleton])
      rw [ex] at eq
      have hm : x ∈ syndrome G B ∅ := eq.symm ▸ mem_singleton_self x
      simp [syndrome,hits] at hm
    apply mem_powerset.mpr
    intro y hy
    apply Classical.byContradiction
    intro off
    have hh : y ∈ syndrome G (B \ D) (r x) ↔ y ∈ ({x} : Finset V) ∩ (B \ D) := by
      rw [residual]
    have same : y ∈ syndrome G B (r x) ↔ y = x := by
      by_cases eq : y = x
      · subst y
        simpa [syndrome,hx,off] using hh
      · simpa [syndrome,eq,off] using hh
    simp [f,mem_symmDiff,same] at hy
  refine ⟨f,?_,?_⟩
  · have bound : B.image f ⊆ D.powerset.erase ∅ := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact rep x hx
    have le := card_le_card bound
    rw [card_erase_of_mem (mem_powerset.mpr (empty_subset D)),card_powerset,two] at le
    exact le
  intro z hz typ x hx y hy same
  apply Classical.byContradiction
  intro ne'
  have eq : syndrome G B (r x ∆ r y) = {x,y} := by
    rw [syn_xor]
    exact same_remainder same ne'
  have pair : #(syndrome G B (r x ∆ r y)) = 2 := by rw [eq]; exact card_pair ne'
  have inside : syndrome G B (r x ∆ r y) ⊆ G.neighborFinset z ∩ B := by
    rw [eq]
    exact insert_subset hx (singleton_subset_iff.mpr hy)
  have hs := xor_sub (sub x) (sub y)
  rcases typ with old | extra
  · exact h.no_pair sm no hs old pair inside
  exact h.no_extra_pair sm no rows hs hz extra pair inside

/-- Every nonempty collection of intact columns needs at least two
more rows than columns. This holds without assuming G is cubic. -/
theorem Cut.gap (h : Cut G U B) (sm : Smaller V) (no : ¬ Power G) (hn : U.Nonempty) :
    #U + 2 ≤ #B := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (show 1 < hits G a B by rw [h.cols a ha]; decide)
  let D : Finset V := {u,v}
  have two : #D = 2 := card_pair ne
  have hd : D ⊆ G.neighborFinset a ∩ B := insert_subset hu (singleton_subset_iff.mpr hv)
  have sub : U.powerset.image (syndrome G (B \ D)) ⊆ (B \ D).powerset := by
    intro t ht
    obtain ⟨s,_,rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr (filter_subset _ _)
  have bound := card_le_card sub
  rw [card_image_of_injOn (h.drop_pair sm no ha hd two),card_powerset,card_powerset] at bound
  have le : #U ≤ #(B \ D) := by
    by_contra! bad
    exact (Nat.not_lt_of_le bound) (Nat.pow_lt_pow_right (by decide) bad)
  have eq := card_sdiff_add_card_eq_card (show D ⊆ B from Subset.trans hd inter_subset_right)
  omega

theorem independent_gap (sm : Smaller V) (no : ¬ Power G) (reg : G.IsRegularOfDegree 3)
    (hn : U.Nonempty) (indep : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y) :
    #U + 2 ≤ #(U.biUnion (fun z => G.neighborFinset z)) := by
  apply Cut.gap _ sm no hn
  constructor
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,hy,e⟩ := mem_biUnion.mp hy
    exact indep y hy x hx ((G.mem_neighborFinset _ _).mp e)
  · intro v _
    have le : hits G v U ≤ #(G.neighborFinset v) := card_le_card inter_subset_left
    rw [G.card_neighborFinset_eq_degree,reg v] at le
    exact le
  intro x hx
  have sub : G.neighborFinset x ⊆ U.biUnion (fun z => G.neighborFinset z) :=
    fun y hy => mem_biUnion.mpr ⟨x,hx,hy⟩
  rw [hits,inter_eq_left.mpr sub,G.card_neighborFinset_eq_degree,reg x]

/-- A near-bipartite cut with just two vertices on the A side missing
one contact each. A coloring of B must distinguish all contacts of every A vertex. -/
theorem near_colors {A : Finset V} (sm : Smaller V) (no : ¬ Power G)
    (reg : G.IsRegularOfDegree 3) (dis : Disjoint A B) (size : #A = #B)
    (big : 2 < #A) (exc : #(A.filter (fun x => hits G x B = 2)) = 2)
    (pattern : ∀ x ∈ A, hits G x B = 3 ∨ hits G x B = 2) :
    ∃ f : V → Finset V, #(B.image f) ≤ 3 ∧
      ∀ x ∈ A, Set.InjOn f ↑(G.neighborFinset x ∩ B) := by
  let D := A.filter (fun x => hits G x B = 2)
  let U := A \ D
  have sub : D ⊆ A := filter_subset _ _
  have count : #U + 2 = #A := by
    have e := card_sdiff_add_card_eq_card sub
    change #D = 2 at exc
    rw [exc] at e
    exact e
  have h : Cut G U B := by
    refine ⟨Disjoint.mono_left (show U ⊆ A from sdiff_subset) dis,?_,?_⟩
    · intro v _
      have le : hits G v U ≤ #(G.neighborFinset v) := card_le_card inter_subset_left
      rw [G.card_neighborFinset_eq_degree,reg v] at le
      exact le
    intro v hv
    obtain ⟨ha,out⟩ := mem_sdiff.mp hv
    exact (pattern v ha).resolve_right (fun e => out (mem_filter.mpr ⟨ha,e⟩))
  obtain ⟨f,colors,good⟩ := h.rainbow sm no (fun v _ => (reg v).le)
    (by omega) (card_pos.mp (by omega))
  refine ⟨f,colors,?_⟩
  intro v hv
  apply good v (disjoint_left.mp dis hv)
  by_cases eq : hits G v B = 2
  · exact Or.inr eq
  exact Or.inl (mem_sdiff.mpr ⟨hv,fun he => eq (mem_filter.mp he).2⟩)

omit [DecidableRel G.Adj] in
/-- A second two-step projection may be made after any preliminary
edge deletions. Two low-degree branches are still required. -/
theorem two_layers (sm : Smaller V) (no : ¬ Power G)
    {F : SimpleGraph V} (sub : F ≤ G) (W : Finset V)
    [DecidableRel (projection F W).Adj] {T : Finset ↥W} (big : 1 < #T) :
    ∃ a ∈ T, ∃ b ∈ T, b ≠ a ∧ #(mediators (projection F W) T a) ≤ 2 ∧
      #(mediators (projection F W) T b) ≤ 2 := by
  have small : Smaller ↥W := by
    intro Z _ _ H _ lt deg
    have le : Fintype.card ↥W ≤ Fintype.card V := by
      rw [Fintype.card_coe,← card_univ]
      exact card_le_card (subset_univ W)
    exact sm Z H (lt_of_lt_of_le lt le) deg
  have free : ¬ Power (projection F W) := fun h => no (power_inclusion sub (lift_power h))
  exact two_branches small free big

/-- Exactly one internal edge in a part. -/
def OneInside (G : SimpleGraph V) (A : Finset V) :=
  ∃ x ∈ A, ∃ y ∈ A, G.Adj x y ∧
    ∀ v ∈ A, ∀ w ∈ A, G.Adj v w → s(v,w) = s(x,y)

theorem one_inside_colors {A : Finset V} (sm : Smaller V) (no : ¬ Power G)
    (reg : G.IsRegularOfDegree 3) (part : B = univ \ A) (size : #A = #B)
    (big : 2 < #A) (one : OneInside G A) :
    ∃ f : V → Finset V, #(B.image f) ≤ 3 ∧
      ∀ x ∈ A, Set.InjOn f ↑(G.neighborFinset x ∩ B) := by
  obtain ⟨x,hx,y,hy,e,unique⟩ := one
  have split (v : V) : hits G v B + hits G v A = 3 := by
    have eq : G.neighborFinset v ∩ B = G.neighborFinset v \ A := by
      ext z
      simp [part]
    rw [hits,hits,eq,card_sdiff_add_card_inter,G.card_neighborFinset_eq_degree,reg v]
  have oneX : hits G x A = 1 := by
    apply card_eq_one.mpr
    refine ⟨y,?_⟩
    ext w
    rw [mem_inter,G.mem_neighborFinset,mem_singleton]
    constructor
    · rintro ⟨ew,hw⟩
      exact ((Sym2.eq_iff.mp (unique x hx w hw ew)).resolve_right (fun hh => e.ne hh.1)).2
    rintro rfl
    exact ⟨e,hy⟩
  have oneY : hits G y A = 1 := by
    apply card_eq_one.mpr
    refine ⟨x,?_⟩
    ext w
    rw [mem_inter,G.mem_neighborFinset,mem_singleton]
    constructor
    · rintro ⟨ew,hw⟩
      exact ((Sym2.eq_iff.mp (unique y hy w hw ew)).resolve_left (fun hh => e.ne.symm hh.1)).2
    rintro rfl
    exact ⟨e.symm,hx⟩
  have outside (v : V) (hv : v ∈ A) (vx : v ≠ x) (vy : v ≠ y) :
      hits G v B = 3 := by
    have zero : hits G v A = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_not_mem
      intro w hw
      rw [mem_inter,G.mem_neighborFinset] at hw
      rcases Sym2.eq_iff.mp (unique v hv w hw.2 hw.1) with h | h
      · exact vx h.1
      · exact vy h.1
    have := split v
    omega
  have dx := split x
  have dy := split y
  have dis : Disjoint A B := by
    rw [part]
    exact disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp hb).2 ha)
  apply near_colors sm no reg dis size big
  · have eq : A.filter (fun x => hits G x B = 2) = {x,y} := by
      ext v
      rw [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hv,hv'⟩
        apply Classical.byContradiction
        intro bad
        have := outside v hv (fun e => bad (Or.inl e)) (fun e => bad (Or.inr e))
        omega
      rintro (rfl | rfl)
      · exact ⟨hx,by omega⟩
      · exact ⟨hy,by omega⟩
    rw [eq,card_pair e.ne]
  intro v hv
  by_cases vx : v = x
  · subst v
    exact Or.inr (by omega)
  by_cases vy : v = y
  · subst v
    exact Or.inr (by omega)
  exact Or.inl (outside v hv vx vy)

omit [Fintype V] [DecidableEq V] in
/-- The two components have equally many terminals of each of the three
colors within each component. If every split triple has a lone terminal
of the designated color on its side, no triple can actually split. -/
theorem no_split (p q r : Finset V) (hp : #p = #r) (hq : #q = #r)
    (first : ∀ x ∈ r, x ∈ p) (second : ∀ x ∈ q, x ∈ r) :
    p = r ∧ q = r := by
  exact ⟨(eq_of_subset_of_card_le first hp.le).symm,eq_of_subset_of_card_le second hq.ge⟩

omit [Fintype V] [DecidableEq V] in
/-- Count colors on one side of a cubic cut. The entries e and d
count exceptional vertices of a color and omissions of that color. -/
theorem color_counts (m n e d : ℕ) (he : e ≤ 2) (hd : d ≤ 2)
    (count : 3*n + d = m + e) :
    (m % 3 = 0 → e = d ∧ n = m/3) ∧
    (m % 3 = 1 → (e = 2 ∧ d = 0 ∧ n = m/3+1) ∨ (d = e+1 ∧ n = m/3)) ∧
    (m % 3 = 2 → (d = 2 ∧ e = 0 ∧ n = m/3) ∨ (e = d+1 ∧ n = m/3+1)) := by
  omega

end
end Erdos64.Core

#print axioms Erdos64.Core.Cut.drop_pair
#print axioms Erdos64.Core.Cut.rainbow
#print axioms Erdos64.Core.Cut.gap
#print axioms Erdos64.Core.independent_gap
#print axioms Erdos64.Core.near_colors
#print axioms Erdos64.Core.two_layers
#print axioms Erdos64.Core.one_inside_colors
#print axioms Erdos64.Core.no_split
#print axioms Erdos64.Core.color_counts
