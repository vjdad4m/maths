import Pentagonal

/-!
# Graphs built from pentagons and links
The given edges need only form a subgraph. Extra vertices and edges are allowed.
-/
namespace Erdos64.Pentagonal
open SimpleGraph

abbrev I := Fin 5

def side (i j : I) := i+1 = j ∨ j+1 = i
instance (i j : I) : Decidable (side i j) := by unfold side; infer_instance

def kind (i j : I) : ℕ := if side i j then 0 else 1

theorem flag_le (i j : I) : kind i j ≤ 1 := by unfold kind; split <;> decide

theorem options : ∀ i : I, ∀ t : Fin 2, ∃ j k : I, j ≠ k ∧ j ≠ i ∧ k ≠ i ∧
    kind i j = t.val ∧ kind i k = t.val := by decide

theorem one_side : ∀ i j : I, i ≠ j → kind i j = 0 →
    ∃ a b c : I, side i a ∧ side a b ∧ side b c ∧ side c j ∧ [i,a,b,c,j].Nodup := by
  decide

theorem two_sides : ∀ i j : I, i ≠ j → kind i j = 1 →
    (∃ a : I, side i a ∧ side a j ∧ [i,a,j].Nodup) ∧
    (∃ a b : I, side i a ∧ side a b ∧ side b j ∧ [i,a,b,j].Nodup) := by
  decide

variable {V Q : Type*} {G : SimpleGraph V}

/-- A family of disjoint cyclically labelled pentagons and one external
matching edge for every vertex. The two inverse laws describe the same
link read from its other end. -/
structure Factor (G : SimpleGraph V) (Q : Type*) where
  room : V → Q
  pt : Q → I → V
  inside : ∀ x i, room (pt x i) = x
  inj : ∀ x, Function.Injective (pt x)
  rim : ∀ x i, G.Adj (pt x i) (pt x (i+1))
  dest : Q → I → Q
  idx : Q → I → I
  outside : ∀ x i, dest x i ≠ x
  back : ∀ x i, dest (dest x i) (idx x i) = x
  index : ∀ x i, idx (dest x i) (idx x i) = i
  link : ∀ x i, G.Adj (pt x i) (pt (dest x i) (idx x i))

namespace Factor
variable (F : Factor G Q)

theorem adj (x : Q) {i j : I} (h : side i j) : G.Adj (F.pt x i) (F.pt x j) := by
  rcases h with rfl | rfl
  · exact F.rim _ _
  · exact (F.rim _ _).symm

theorem internal (x : Q) {i j : I} (ne : i ≠ j) (a b : ℕ)
    (ha : kind i j + a ≤ 1) (hb : b ≤ kind i j) :
    ∃ p : G.Walk (F.pt x i) (F.pt x j),
      p.length = 1 + kind i j + 3*a + b ∧ p.support.Nodup ∧
      ∀ v ∈ p.support, F.room v = x := by
  have lift (l : List I) (hn : l.Nodup) : (l.map (F.pt x)).Nodup :=
    hn.map (F.inj x)
  have ht := flag_le i j
  by_cases hh : kind i j = 0
  · have hb' : b = 0 := by omega
    subst b
    have hu : a = 0 ∨ a = 1 := by omega
    rcases hu with rfl | rfl
    · have h : side i j := by simpa [kind] using hh
      refine ⟨.cons (F.adj x h) .nil,?_,?_,?_⟩
      · simp [hh]
      · exact lift [i,j] (by simp [ne])
      · simp [F.inside]
    · obtain ⟨u,v,w,h1,h2,h3,h4,hn⟩ := one_side i j ne hh
      refine ⟨.cons (F.adj x h1) (.cons (F.adj x h2)
        (.cons (F.adj x h3) (.cons (F.adj x h4) .nil))),?_,?_,?_⟩
      · simp [hh]
      · exact lift [i,u,v,w,j] hn
      · simp [F.inside]
  · have he : kind i j = 1 := by omega
    have hu : a = 0 := by omega
    subst a
    have hv : b = 0 ∨ b = 1 := by omega
    rcases hv with rfl | rfl
    · obtain ⟨u,h1,h2,hn⟩ := (two_sides i j ne he).1
      refine ⟨.cons (F.adj x h1) (.cons (F.adj x h2) .nil),?_,?_,?_⟩
      · simp [he]
      · exact lift [i,u,j] hn
      · simp [F.inside]
    · obtain ⟨u,v,h1,h2,h3,hn⟩ := (two_sides i j ne he).2
      refine ⟨.cons (F.adj x h1) (.cons (F.adj x h2) (.cons (F.adj x h3) .nil)),?_,?_,?_⟩
      · simp [he]
      · exact lift [i,u,v,j] hn
      · simp [F.inside]

theorem piece (x : Q) (i j : I) (ne : F.idx x i ≠ j) (a b : ℕ)
    (ha : kind (F.idx x i) j + a ≤ 1) (hb : b ≤ kind (F.idx x i) j) :
    ∃ p : G.Walk (F.pt x i) (F.pt (F.dest x i) j),
      p.length = 2 + kind (F.idx x i) j + 3*a + b ∧ p.support.tail.Nodup ∧
      ∀ v ∈ p.support.tail, F.room v = F.dest x i := by
  obtain ⟨p,hp,hn,hr⟩ := F.internal (F.dest x i) ne a b ha hb
  exact ⟨.cons (F.link x i) p,by rw [Walk.length_cons,hp]; omega,hn,hr⟩


theorem span {x y : Q} {i j : I} (dest : F.dest x i = y) (ne : F.idx x i ≠ j) (a b : ℕ)
    (ha : kind (F.idx x i) j + a ≤ 1) (hb : b ≤ kind (F.idx x i) j) :
    ∃ p : G.Walk (F.pt x i) (F.pt y j),
      p.length = 2 + kind (F.idx x i) j + 3*a + b ∧ p.support.tail.Nodup ∧
      ∀ v ∈ p.support.tail, F.room v = y := by
  subst y
  exact F.piece _ _ _ ne a b ha hb

theorem pair_lengths (s t : ℕ) (hs : s ≤ 1) (ht : t ≤ 1) :
    ∃ a b c d e : ℕ, s+a ≤ 1 ∧ b ≤ s ∧ t+c ≤ 1 ∧ d ≤ t ∧
      2 ≤ e ∧ (2+s+3*a+b) + (2+t+3*c+d) = 2^e := by
  have hs' : s=0 ∨ s=1 := by omega
  have ht' : t=0 ∨ t=1 := by omega
  rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl
  · exact ⟨0,0,0,0,2,by decide⟩
  · exact ⟨1,0,0,0,3,by decide⟩
  · exact ⟨0,0,1,0,3,by decide⟩
  · exact ⟨0,1,0,1,3,by decide⟩

theorem parallel (x : Q) (i j : I) (ne : i ≠ j) (eq : F.dest x i = F.dest x j) :
    Goal G := by
  let y := F.dest x j
  let k := F.idx x j
  have inv : F.idx y k = j := F.index x j
  have diff : F.idx x i ≠ k := by
    intro he
    have hh := F.index x i
    rw [eq,he] at hh
    exact ne (hh.symm.trans inv)
  have diff' : F.idx y k ≠ i := inv ▸ ne.symm
  obtain ⟨a,b,c,d,e,ha,hb,hc,hd,he,hlen⟩ :=
    pair_lengths _ _ (flag_le (F.idx x i) k) (flag_le (F.idx y k) i)
  obtain ⟨p,hp,hpn,hpr⟩ := F.span eq diff a b ha hb
  obtain ⟨q,hq,hqn,hqr⟩ := F.span (F.back x j) diff' c d hc hd
  have hl : (p.append q).length = 2^e := by rw [Walk.length_append,hp,hq]; exact hlen
  have hn : (p.append q).support.tail.Nodup := by
    rw [Walk.tail_support_append,List.nodup_append]
    refine ⟨hpn,hqn,List.disjoint_left.mpr ?_⟩
    intro v hv hw
    exact F.outside x j ((hpr v hv).symm.trans (hqr v hw))
  have hh : 3 ≤ (p.append q).length := by
    rw [hl]
    exact le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) he)
  exact ⟨e,_,p.append q,he,Walks.close _ hh hn,hl⟩

def quotient : SimpleGraph Q where
  Adj x y := ∃ i, F.dest x i = y
  symm := by
    rintro x _ ⟨i,rfl⟩
    exact ⟨F.idx x i,F.back _ _⟩
  loopless := by
    rintro x ⟨i,hi⟩
    exact F.outside x i hi

open scoped Classical in
noncomputable def select (x y : Q) : I :=
  if h : F.quotient.Adj x y then Classical.choose h else 0

theorem selected {x y : Q} (h : F.quotient.Adj x y) : F.dest x (F.select x y) = y := by
  rw [select,dif_pos h]
  exact Classical.choose_spec h

theorem unique (ng : ¬ Goal G) (x : Q) : Function.Injective (F.dest x) := by
  intro i j he
  by_contra hn
  exact ng (F.parallel x i j hn he)

theorem port_back (ng : ¬ Goal G) {x y : Q} (h : F.quotient.Adj x y) :
    F.idx x (F.select x y) = F.select y x := by
  apply F.unique ng y
  have hh := F.back x (F.select x y)
  rw [F.selected h] at hh
  exact hh.trans (F.selected h.symm).symm

theorem pick_exit (ng : ¬ Goal G) (x y : Q) (h : F.quotient.Adj x y)
    (t : ℕ) (ht : t ≤ 1) (avoid : Q) :
    ∃ z, F.quotient.Adj y z ∧ z ≠ x ∧ z ≠ avoid ∧
      kind (F.select y x) (F.select y z) = t := by
  obtain ⟨j,k,hjk,hj,hk,tj,tk⟩ := options (F.select y x) ⟨t,by omega⟩
  have good (i : I) (hi : i ≠ F.select y x) (hit : kind (F.select y x) i = t)
      (ha : F.dest y i ≠ avoid) :
      ∃ z, F.quotient.Adj y z ∧ z ≠ x ∧ z ≠ avoid ∧
        kind (F.select y x) (F.select y z) = t := by
    have adj : F.quotient.Adj y (F.dest y i) := ⟨i,rfl⟩
    have hx : F.dest y i ≠ x :=
      fun he => hi (F.unique ng y (he.trans (F.selected h.symm).symm))
    exact ⟨_,adj,hx,ha,by rw [F.unique ng y (F.selected adj),hit]⟩
  by_cases he : F.dest y j = avoid
  · exact good k hk tk (fun hf => hjk (F.unique ng _ (he.trans hf.symm)))
  · exact good j hj tj he

noncomputable def scheme [Nonempty Q] (ng : ¬ Goal G) : Scheme G F.quotient where
  room := F.room
  port x y := F.pt x (F.select x y)
  flag x y z := kind (F.select y x) (F.select y z)
  binary _ _ _ := flag_le _ _
  start := by
    obtain ⟨x⟩ := ‹Nonempty Q›
    exact ⟨x,F.dest x 0,0,rfl⟩
  choose := F.pick_exit ng
  leg := by
    intro x y z hxy hyz hxz a b ha hb
    have diff : F.idx x (F.select x y) ≠ F.select y z := by
      rw [F.port_back ng hxy]
      intro he
      exact hxz ((F.selected hxy.symm).symm.trans
        ((congrArg (F.dest y) he).trans (F.selected hyz)))
    have hh := F.span (F.selected hxy) diff a b (by rwa [F.port_back ng hxy])
      (by rwa [F.port_back ng hxy])
    rwa [F.port_back ng hxy] at hh

/-- The factor may be a proper subgraph of G. -/
theorem single [Fintype Q] [Nonempty Q] (F : Factor G Q) :
    ∃ (e : ℕ) (v : V) (p : G.Walk v v), 2 ≤ e ∧ p.IsCycle ∧ p.length = 2^e := by
  by_contra ng
  exact ng (force (F.scheme ng))

end Factor
end Erdos64.Pentagonal

#print axioms Erdos64.Pentagonal.Factor.internal
#print axioms Erdos64.Pentagonal.Factor.parallel
#print axioms Erdos64.Pentagonal.Factor.single

namespace Erdos64.Pentagonal
open SimpleGraph Finset
variable {V Q : Type*} {G : SimpleGraph V} (f : Q × I ≃ V)
    (rim : ∀ x i, G.Adj (f (x,i)) (f (x,i+1)))

include rim in
theorem rim_edge (x : Q) {i j : I} (h : side i j) :
    G.Adj (f (x,i)) (f (x,j)) := by
  rcases h with rfl | rfl
  · exact rim _ _
  · exact (rim _ _).symm

include rim in
theorem chord (x : Q) {i j : I} (h : G.Adj (f (x,i)) (f (x,j))) (bad : ¬side i j) :
    Goal G := by
  have ne : i ≠ j := by intro hh; subst j; exact h.ne rfl
  obtain ⟨a,b,h1,h2,h3,hn⟩ := (two_sides i j ne (if_neg bad)).2
  let p : G.Walk (f (x,j)) (f (x,j)) :=
    .cons h.symm (.cons (rim_edge f rim x h1) (.cons (rim_edge f rim x h2)
      (.cons (rim_edge f rim x h3) .nil)))
  have inj : Function.Injective (fun t => f (x,t)) :=
    fun _ _ he => congrArg Prod.snd (f.injective he)
  have hc : p.IsCycle := Walks.close p (by exact (show 3 ≤ 4 by decide))
    (show (List.map (fun t => f (x,t)) [i,a,b,j]).Nodup from hn.map inj)
  exact ⟨2,_,p,by decide,hc,rfl⟩

theorem prev (i : I) : i-1+1 = i ∧ i-1 ≠ i+1 := by revert i; decide

theorem side_endpoints (i j : I) : side i j → j = i-1 ∨ j = i+1 := by
  revert i j
  decide

variable [Fintype V] [DecidableRel G.Adj]

include rim in
theorem other (cubic : ∀ v, G.degree v = 3) (ng : ¬ Goal G) (x : Q) (i : I) :
    ∃ w : Q × I, ∀ z : Q × I, (G.Adj (f (x,i)) (f z) ∧ z.1 ≠ x) ↔ z = w := by
  classical
  let N := G.neighborFinset (f (x,i))
  let R : Finset V := {f (x,i-1), f (x,i+1)}
  have sub : R ⊆ N := by
    intro v hv
    rw [show N = G.neighborFinset (f (x,i)) from rfl,mem_neighborFinset]
    rcases mem_insert.mp hv with rfl | hv
    · exact rim_edge f rim x (Or.inr (prev i).1)
    rw [mem_singleton] at hv
    rw [hv]
    exact rim _ _
  have nr : R.card = 2 := card_pair (fun he =>
    (prev i).2 (congrArg Prod.snd (f.injective he)))
  have sz : (N \ R).card = 1 := by
    have hh := card_sdiff_add_card_eq_card sub
    have hN : N.card = 3 := (G.card_neighborFinset_eq_degree _).trans (cubic _)
    omega
  obtain ⟨v,hv⟩ := card_eq_one.mp sz
  refine ⟨f.symm v,?_⟩
  rintro ⟨y,j⟩
  rw [← f.apply_eq_iff_eq,f.apply_symm_apply,← mem_singleton,← hv,mem_sdiff]
  change (G.Adj _ _ ∧ y ≠ x) ↔ f (y,j) ∈ G.neighborFinset (f (x,i)) ∧ f (y,j) ∉ R
  rw [mem_neighborFinset]
  apply and_congr_right
  intro adj
  constructor
  · intro hn hm
    rcases mem_insert.mp hm with he | he
    · exact hn (congrArg Prod.fst (f.injective he))
    exact hn (congrArg Prod.fst (f.injective (mem_singleton.mp he)))
  · intro hn he
    subst y
    have hh : side i j := by
      by_contra hb
      exact ng (chord f rim x adj hb)
    rcases side_endpoints i j hh with hj | hj
    · exact hn (mem_insert.mpr (Or.inl (congrArg (fun t => f (x,t)) hj)))
    exact hn (mem_insert.mpr (Or.inr (mem_singleton.mpr (congrArg (fun t => f (x,t)) hj))))

include rim in
/-- A spanning 2-factor consisting entirely of pentagons suffices in a cubic graph.
The equivalence labels the blocks and the cyclic positions in each block. -/
theorem cubic_pentagons [Fintype Q] [Nonempty Q] (cubic : ∀ v, G.degree v = 3) :
    ∃ (e : ℕ) (v : V) (p : G.Walk v v), 2 ≤ e ∧ p.IsCycle ∧ p.length = 2^e := by
  classical
  by_contra ng
  choose w hw using other f rim cubic ng
  have ext (x i) := (hw x i (w x i)).mpr rfl
  have inv (x i) : w (w x i).1 (w x i).2 = (x,i) :=
    ((hw _ _ _).mp ⟨(ext x i).1.symm,(ext x i).2.symm⟩).symm
  let F : Factor G Q := {
    room := fun v => (f.symm v).1
    pt := fun x i => f (x,i)
    inside := by intro x i; simp
    inj := fun x _ _ he => congrArg Prod.snd (f.injective he)
    rim := rim
    dest := fun x i => (w x i).1
    idx := fun x i => (w x i).2
    outside := fun x i => (ext x i).2
    back := fun x i => congrArg Prod.fst (inv x i)
    index := fun x i => congrArg Prod.snd (inv x i)
    link := fun x i => (ext x i).1 }
  exact ng F.single

end Erdos64.Pentagonal

#print axioms Erdos64.Pentagonal.cubic_pentagons
