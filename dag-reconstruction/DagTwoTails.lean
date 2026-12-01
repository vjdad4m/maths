import DagFourExact
import Mathlib.Data.Fintype.EquivFin

open Finset
open scoped BigOperators
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagSourceTwinsTwo

namespace DagTwoTails

set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false

def NoTwoStep (G : Graph n) := ∀ i j k, G i j = true → G j k = true → False

theorem noTwoStep_deck {G H : Graph (n+1)} (hn : 3 ≤ n)
    (d : SameDeck G H) (h : NoTwoStep G) : NoTwoStep H := by
  intro a b c eab ebc
  let s : Finset (Fin (n+1)) := {a,b,c}
  have hs : s.card ≤ 3 := by
    calc
      _ ≤ ({b,c} : Finset (Fin (n+1))).card + 1 := card_insert_le _ _
      _ ≤ (({c} : Finset (Fin (n+1))).card + 1) + 1 :=
        Nat.add_le_add_right (card_insert_le _ _) _
      _ = 3 := by simp
  have hs' : s.card < (univ : Finset (Fin (n+1))).card := by
    simp only [card_univ, Fintype.card_fin]; omega
  obtain ⟨q, _, hq⟩ := exists_mem_notMem_of_card_lt_card hs'
  have keep (v : Fin (n+1)) (hv : v ∈ s) : v ∈ (univ.erase q : Finset _) :=
    mem_erase.mpr ⟨fun e => hq (e ▸ hv),mem_univ _⟩
  let a' : (univ.erase q : Finset (Fin (n+1))) := ⟨a,keep a (by simp [s])⟩
  let b' : (univ.erase q : Finset (Fin (n+1))) := ⟨b,keep b (by simp [s])⟩
  let c' : (univ.erase q : Finset (Fin (n+1))) := ⟨c,keep c (by simp [s])⟩
  obtain ⟨π,hπ⟩ := deck_symm_dag d
  obtain ⟨σ,hσ⟩ := hπ q
  let e := cardIso σ hσ
  exact h _ _ _ ((e.property a' b').symm.trans eab) ((e.property b' c').symm.trans ebc)

theorem noTwoStep_wf {G : Graph n} (gl : Loopless G) (gt : NoTwoStep G) :
    WellFounded (fun i j => G i j = true) := by
  let rank (v : Fin n) := if indeg G univ v = 0 then 0 else 1
  apply (InvImage.wf rank wellFounded_lt).mono
  intro i j h
  have hz : indeg G univ i = 0 := indeg_zero_iff.mpr (fun k _ _ =>
    Bool.eq_false_iff.mpr (fun e => gt k i j e h))
  have hj : indeg G univ j ≠ 0 := by
    intro e
    have ne : i ≠ j := by
      intro eq
      subst i
      rw [gl] at h
      contradiction
    rw [(indeg_zero_iff.mp e) i (mem_univ _) ne] at h
    contradiction
  change rank i < rank j
  simp [rank,hz,hj]

def outdeg (G : Graph n) (v : Fin n) : Nat := indeg (transpose G) univ v

def tails (G : Graph n) : Finset (Fin n) :=
  univ.filter (fun v => 0 < outdeg G v)

@[simp] theorem tail_mem {G : Graph n} {v : Fin n} :
    v ∈ tails G ↔ 0 < outdeg G v := by simp [tails]

theorem edge_tail {G : Graph n} (gl : Loopless G) {v w : Fin n}
    (e : G v w = true) : v ∈ tails G := by
  rw [tail_mem,Nat.pos_iff_ne_zero]
  intro hz
  have ne : w ≠ v := by
    intro h; subst w; rw [gl] at e; contradiction
  have hh := (indeg_zero_iff.mp hz) w (mem_univ _) ne
  exact Bool.false_ne_true (hh.symm.trans e)

theorem no_incoming_to_tail {G : Graph n} (gt : NoTwoStep G)
    {v : Fin n} (hv : v ∈ tails G) (x : Fin n) : G x v = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  have hzero : outdeg G v = 0 := indeg_zero_iff.mpr
    (fun z _ _ => Bool.eq_false_iff.mpr (fun h => gt x v z e h))
  have hp := tail_mem.mp hv
  omega

theorem tails_card_eq {G H : Graph (n+1)} (hn : 4 ≤ n) (d : SameDeck G H) :
    (tails G).card = (tails H).card := by
  have hc := reconstruct_indeg_profile hn (transpose_deck d) 0
  have side (X : Graph (n+1)) : (tails X).card + profile (transpose X) univ 0 = n+1 := by
    unfold tails profile outdeg
    have e : (fun v : Fin (n+1) => indeg (transpose X) univ v = 0) =
        (fun v => ¬0 < indeg (transpose X) univ v) := by
      funext v
      exact propext (by omega)
    simp only [e]
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have sg := side G
  have sh := side H
  omega

theorem iso_of_coloring {G H : Graph n} {κ : Type} [DecidableEq κ]
    (cG cH : Fin n → κ) (rule : κ → κ → Bool)
    (g : ∀ i j, G i j = rule (cG i) (cG j))
    (h : ∀ i j, H i j = rule (cH i) (cH j))
    (sizes : ∀ a, (univ.filter (fun v => cG v = a)).card =
      (univ.filter (fun v => cH v = a)).card) : Iso G H := by
  classical
  let f (a : κ) : {v : Fin n // cG v = a} ≃ {v : Fin n // cH v = a} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype] using sizes a)
  let e1 : Fin n ≃ (Σ a, {v : Fin n // cG v = a}) :=
    ⟨fun v => ⟨cG v, v, rfl⟩, fun z => z.2.1, fun _ => rfl, fun ⟨a,v,eq⟩ => by subst a; rfl⟩
  let e2 : Fin n ≃ (Σ a, {v : Fin n // cH v = a}) :=
    ⟨fun v => ⟨cH v, v, rfl⟩, fun z => z.2.1, fun _ => rfl, fun ⟨a,v,eq⟩ => by subst a; rfl⟩
  let p := (e1.trans (Equiv.sigmaCongrRight f)).trans e2.symm
  have cp (v : Fin n) : cH (p v) = cG v := (f (cG v) ⟨v,rfl⟩).2
  exact ⟨p,fun i j => by rw [g, h, cp, cp]⟩


theorem positive_degree_matching {G H : Graph (n+1)} (hn : 4 ≤ n) (d : SameDeck G H)
    {a b : Fin (n+1)} (ab : a ≠ b) (gt : tails G = {a,b}) :
    ∃ c e : Fin (n+1), c ≠ e ∧ tails H = {c,e} ∧
      outdeg G a = outdeg H c ∧ outdeg G b = outdeg H e := by
  have hc : (tails H).card = 2 := by
    rw [← tails_card_eq hn d,gt]
    exact card_pair ab
  obtain ⟨x,y,xy,ht⟩ := card_eq_two.mp hc
  have ha : a ∈ tails G := gt ▸ mem_insert_self _ _
  have hb : b ∈ tails G := gt ▸ mem_insert_of_mem (mem_singleton_self _)
  have hp (v : Fin (n+1)) (hv : v ∈ tails G) :
      ∃ w ∈ tails H, outdeg G v = outdeg H w := by
    have e : 0 < profile (transpose G) univ (outdeg G v) :=
      card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    rw [reconstruct_indeg_profile hn (transpose_deck d)] at e
    obtain ⟨w,hw⟩ := card_pos.mp e
    have he : outdeg H w = outdeg G v := (mem_filter.mp hw).2
    exact ⟨w,tail_mem.mpr (he.symm ▸ tail_mem.mp hv),he.symm⟩
  have reverse (v : Fin (n+1)) (hv : v ∈ tails H) :
      outdeg H v = outdeg G a ∨ outdeg H v = outdeg G b := by
    have e : 0 < profile (transpose H) univ (outdeg H v) :=
      card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    rw [← reconstruct_indeg_profile hn (transpose_deck d)] at e
    obtain ⟨w,hw⟩ := card_pos.mp e
    have he : outdeg G w = outdeg H v := (mem_filter.mp hw).2
    have hw' : w ∈ ({a,b} : Finset _) := gt ▸ (tail_mem.mpr (he.symm ▸ tail_mem.mp hv))
    rcases mem_insert.mp hw' with ha | hb
    · exact Or.inl (ha ▸ he.symm)
    · exact Or.inr (mem_singleton.mp hb ▸ he.symm)
  by_cases e : outdeg G a = outdeg G b
  · have hx : x ∈ tails H := ht ▸ mem_insert_self _ _
    have hy : y ∈ tails H := ht ▸ mem_insert_of_mem (mem_singleton_self _)
    have ex : outdeg H x = outdeg G a := (reverse x hx).elim id (fun z => z.trans e.symm)
    have ey : outdeg H y = outdeg G b := (reverse y hy).elim (fun z => z.trans e) id
    exact ⟨x,y,xy,ht,ex.symm,ey.symm⟩
  · obtain ⟨c,hc,ec⟩ := hp a ha
    obtain ⟨f,hf,ef⟩ := hp b hb
    have cf : c ≠ f := by
      intro z
      apply e
      exact ec.trans (z ▸ ef.symm)
    have sub : ({c,f} : Finset _) ⊆ tails H := by
      intro v hv
      rcases mem_insert.mp hv with h | h
      · exact h ▸ hc
      · exact mem_singleton.mp h ▸ hf
    have eq : tails H = {c,f} := by
      symm
      apply eq_of_subset_of_card_le sub
      rw [card_pair cf]
      exact tails_card_eq hn d ▸ (by rw [gt,card_pair ab] : (tails G).card ≤ 2)
    exact ⟨c,f,cf,eq,ec,ef⟩

def color (G : Graph n) (a b v : Fin n) : Fin 6 :=
  if v = a then 0 else if v = b then 1 else
    if G a v then (if G b v then 5 else 3) else (if G b v then 4 else 2)

def edgeRule (i j : Fin 6) : Bool :=
  if i = 0 then decide (j = 3 ∨ j = 5)
  else if i = 1 then decide (j = 4 ∨ j = 5) else false

def cc (G : Graph n) (a b : Fin n) (c : Fin 6) : Nat :=
  (univ.filter (fun v => color G a b v = c)).card

theorem color_first {G : Graph n} {a b v : Fin n} :
    color G a b v = 0 ↔ v = a := by
  by_cases ha : v = a <;> by_cases hb : v = b <;>
    cases e : G a v <;> cases f : G b v <;> simp [color,ha,hb,e,f]

theorem color_second {G : Graph n} {a b v : Fin n} (ab : a ≠ b) :
    color G a b v = 1 ↔ v = b := by
  by_cases ha : v = a
  · subst v
    simp [color,ab]
  by_cases hb : v = b
  · simp [color,hb,ab.symm]
  cases e : G a v <;> cases f : G b v <;> simp [color,ha,hb,e,f]

theorem color_match_first {G : Graph n} {a b v : Fin n}
    (ga : G a a = false) (gb : G a b = false) :
    (color G a b v = 3 ∨ color G a b v = 5) ↔ G a v = true := by
  by_cases ha : v = a
  · subst v; simp [color,ga]
  by_cases hb : v = b
  · subst v; simp [color,ha,gb]
  cases e : G a v <;> cases f : G b v <;> simp [color,ha,hb,e,f]

theorem color_match_second {G : Graph n} {a b v : Fin n}
    (ga : G b a = false) (gb : G b b = false) :
    (color G a b v = 4 ∨ color G a b v = 5) ↔ G b v = true := by
  by_cases ha : v = a
  · subst v; simp [color,ga]
  by_cases hb : v = b
  · subst v; simp [color,ha,gb]
  cases e : G a v <;> cases f : G b v <;> simp [color,ha,hb,e,f]

theorem color_both {G : Graph n} {a b v : Fin n} (gl : Loopless G) :
    color G a b v = 5 ↔ (G a v = true ∧ G b v = true) := by
  by_cases ha : v = a
  · subst v; simp [color,gl a]
  by_cases hb : v = b
  · subst v; simp [color,ha,gl b]
  cases e : G a v <;> cases f : G b v <;> simp [color,ha,hb,e,f]

theorem colored_edges {G : Graph n} (gl : Loopless G) (gt : NoTwoStep G)
    {a b : Fin n} (ab : a ≠ b) (t : tails G = {a,b}) :
    ∀ i j, G i j = edgeRule (color G a b i) (color G a b j) := by
  intro i j
  have bt : b ∈ tails G := t ▸ mem_insert_of_mem (mem_singleton_self _)
  have at' : a ∈ tails G := t ▸ mem_insert_self _ _
  unfold edgeRule
  by_cases ia : i = a
  · subst i
    rw [if_pos (color_first.mpr rfl)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact (color_match_first (gl a) (no_incoming_to_tail gt bt a)).symm
  rw [if_neg (fun h => ia (color_first.mp h))]
  by_cases ib : i = b
  · subst i
    rw [if_pos ((color_second ab).mpr rfl)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact (color_match_second (no_incoming_to_tail gt at' b) (gl b)).symm
  rw [if_neg (fun h => ib ((color_second ab).mp h))]
  apply Bool.eq_false_iff.mpr
  intro e
  have hi := edge_tail gl e
  rw [t] at hi
  exact (mem_insert.mp hi).elim ia (fun he => ib (mem_singleton.mp he))


theorem c0 {G : Graph n} {a b : Fin n} : cc G a b 0 = 1 := by
  unfold cc
  have e : (univ.filter (fun v => color G a b v = 0)) = ({a} : Finset (Fin n)) := by
    ext v
    simp [color_first]
  rw [e,card_singleton]

theorem c1 {G : Graph n} {a b : Fin n} (ab : a ≠ b) : cc G a b 1 = 1 := by
  unfold cc
  have e : (univ.filter (fun v => color G a b v = 1)) = ({b} : Finset (Fin n)) := by
    ext v
    simp [color_second ab]
  rw [e,card_singleton]

theorem predecessor_eq {G : Graph n} (gl : Loopless G) {a b : Fin n}
    (t : tails G = {a,b}) (v : Fin n) :
    (univ.filter (fun w => w ≠ v ∧ G w v = true)) =
      ({a,b} : Finset (Fin n)).filter (fun w => G w v = true) := by
  ext w
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · intro s
    exact ⟨t ▸ edge_tail gl s.2,s.2⟩
  · intro s
    refine ⟨?_,s.2⟩
    intro h
    subst w
    have e := gl v
    rw [e] at s
    exact Bool.false_ne_true s.2

theorem indeg_two_iff {G : Graph n} (gl : Loopless G) {a b : Fin n}
    (ab : a ≠ b) (t : tails G = {a,b}) (v : Fin n) :
    indeg G univ v = 2 ↔ color G a b v = 5 := by
  unfold indeg
  rw [predecessor_eq gl t, color_both gl]
  cases ea : G a v <;> cases eb : G b v <;> simp [
    Finset.filter_insert,Finset.filter_singleton,ea,eb,ab]

theorem c5_profile {G : Graph n} (gl : Loopless G) {a b : Fin n}
    (ab : a ≠ b) (t : tails G = {a,b}) :
    cc G a b 5 = profile G univ 2 := by
  unfold cc profile
  congr 1
  ext v
  simp [indeg_two_iff gl ab t]

theorem degree_by_cells {G : Graph n} (gl : Loopless G) (gt : NoTwoStep G)
    {a b : Fin n} (t : tails G = {a,b}) :
    outdeg G a = cc G a b 3 + cc G a b 5 ∧
    outdeg G b = cc G a b 4 + cc G a b 5 := by
  have bt : b ∈ tails G := t ▸ mem_insert_of_mem (mem_singleton_self _)
  have at' : a ∈ tails G := t ▸ mem_insert_self _ _
  have f (i : Fin 6) (ne : i ≠ 5) : Disjoint
      (univ.filter (fun v => color G a b v = i))
      (univ.filter (fun v => color G a b v = 5)) :=
    Finset.disjoint_left.mpr (fun _ x y => ne ((mem_filter.mp x).2.symm.trans (mem_filter.mp y).2))
  constructor
  · unfold outdeg indeg cc
    rw [← card_union_of_disjoint (f 3 (by decide))]
    congr 1
    ext v
    simp only [mem_union,mem_filter,mem_univ,true_and,transpose]
    rw [color_match_first (gl a) (no_incoming_to_tail gt bt a)]
    constructor
    · exact fun hv => (mem_filter.mp hv).2.2
    · intro e
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_, e⟩
      intro h
      subst v
      exact Bool.false_ne_true ((gl a).symm.trans e)
  · unfold outdeg indeg cc
    rw [← card_union_of_disjoint (f 4 (by decide))]
    congr 1
    ext v
    simp only [mem_union,mem_filter,mem_univ,true_and,transpose]
    rw [color_match_second (no_incoming_to_tail gt at' b) (gl b)]
    constructor
    · exact fun hv => (mem_filter.mp hv).2.2
    · intro e
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_, e⟩
      intro h
      subst v
      exact Bool.false_ne_true ((gl b).symm.trans e)

theorem cc_sum {G : Graph n} {a b : Fin n} :
    cc G a b 0 + cc G a b 1 + cc G a b 2 + cc G a b 3 +
      cc G a b 4 + cc G a b 5 = n := by
  classical
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (color G a b))
  rw [Fintype.card_sigma,Fintype.card_fin] at h
  simp_rw [Fintype.card_subtype] at h
  change (∑ c : Fin 6, cc G a b c) = n at h
  simpa [Fin.sum_univ_succ,Nat.add_assoc] using h

/-- A loopless digraph with no directed walk of length two and exactly
two vertices emitting arcs is reconstructible from its vertex-deleted
multiset at order at least five, even among arbitrary digraphs. -/
theorem reconstruct_two_tails {G H : Graph (n+1)} (hn : 4 ≤ n)
    (d : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G) (gc : (tails G).card = 2) :
    Iso G H := by
  obtain ⟨a,b,ab,gp⟩ := card_eq_two.mp gc
  obtain ⟨c,e,ce,hp,ha,hb⟩ := positive_degree_matching hn d ab gp
  have hl := loopless_deck (by omega) d gl
  have ht := noTwoStep_deck (by omega) d gt
  have e0 : cc G a b 0 = cc H c e 0 := by rw [c0,c0]
  have e1 : cc G a b 1 = cc H c e 1 := by rw [c1 ab,c1 ce]
  have e5 : cc G a b 5 = cc H c e 5 := by
    rw [c5_profile gl ab gp,c5_profile hl ce hp,reconstruct_indeg_profile hn d]
  have hG := degree_by_cells gl gt gp
  have hH := degree_by_cells hl ht hp
  have e3 : cc G a b 3 = cc H c e 3 := by omega
  have e4 : cc G a b 4 = cc H c e 4 := by omega
  have sg := cc_sum (G := G) (a := a) (b := b)
  have sh := cc_sum (G := H) (a := c) (b := e)
  have e2 : cc G a b 2 = cc H c e 2 := by omega
  apply iso_of_coloring (color G a b) (color H c e) edgeRule (colored_edges gl gt ab gp)
    (colored_edges hl ht ce hp)
  intro x
  change cc G a b x = cc H c e x
  fin_cases x <;> first | exact e0 | exact e1 | exact e2 | exact e3 | exact e4 | exact e5

#print axioms reconstruct_two_tails


theorem obstruction_not_noTwoStep {G H : Graph 4} (gt : NoTwoStep G)
    (ob : DagFourExact.Obstruction G H) : False := by
  have stop {K : Graph 4} (gi : Iso G K) (i j k : Fin 4)
      (e : K i j = true) (f : K j k = true) : False := by
    obtain ⟨σ,hσ⟩ := iso_symm_dag gi
    exact gt (σ i) (σ j) (σ k) ((hσ i j).symm.trans e) ((hσ j k).symm.trans f)
  rcases ob with ⟨x,_⟩ | ⟨x,_⟩ | ⟨x,_⟩ | ⟨x,_⟩
  · exact stop x 0 1 2 (by decide) (by decide)
  · exact stop x 0 1 2 (by decide) (by decide)
  · exact stop x 0 1 2 (by decide) (by decide)
  · exact stop x 0 1 3 (by decide) (by decide)

/-- Every loopless no-two-step digraph of order four is reconstructible,
regardless of the number of vertices that emit arcs. -/
theorem reconstruct_noTwoStep_four {G H : Graph 4}
    (d : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G) : Iso G H := by
  exact (DagFourExact.collision_cases d (noTwoStep_wf gl gt)).elim id
    (fun ob => (obstruction_not_noTwoStep gt ob).elim)

theorem reconstruct_two_tails_sharp {G H : Graph (n+1)} (hn : 3 ≤ n)
    (d : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G) (gc : (tails G).card = 2) :
    Iso G H := by
  by_cases h : n = 3
  · subst n
    exact reconstruct_noTwoStep_four d gl gt
  · exact reconstruct_two_tails (by omega) d gl gt gc

theorem reconstruct_two_heads_sharp {G H : Graph (n+1)} (hn : 3 ≤ n)
    (d : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    (gc : (tails (transpose G)).card = 2) : Iso G H :=
  transpose_iso (reconstruct_two_tails_sharp hn (transpose_deck d) gl
    (fun i j k e f => gt k j i f e) gc)

theorem two_tail_sharp_example :
    Loopless forkIn ∧ NoTwoStep forkIn ∧ (tails forkIn).card = 2 ∧
    SameDeck forkIn forkOut ∧ ¬ Iso forkIn forkOut := by
  obtain ⟨l,_,_,d,no⟩ := twin_source_sharp_at_three
  refine ⟨l,?_,?_,d,no⟩
  · unfold NoTwoStep
    decide
  · decide

#print axioms reconstruct_noTwoStep_four
#print axioms reconstruct_two_tails_sharp
#print axioms reconstruct_two_heads_sharp
#print axioms two_tail_sharp_example

end DagTwoTails
