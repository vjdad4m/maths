import Mathlib.Data.List.Pairwise
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import GeneralPacking

/-!
# A packing of simple cycles at a dyadic scale

The input uses Mathlib's minimum degree and the output uses IsCycle.
Each packed cycle is simple and the cycles have disjoint edges.
Only their total length is specified.
-/

namespace Erdos64.Packing
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V}

/-- A witnessed simple cycle in G, with a choice of basepoint and direction. -/
structure Piece (G : SimpleGraph V) where
  base : V
  walk : G.Walk base base
  cycle : walk.IsCycle

def Piece.edges (c : Piece G) : Finset (Sym2 V) := c.cycle.isTrail.edgesFinset

theorem Piece.size (c : Piece G) : #c.edges = c.walk.length := by
  change c.walk.edges.length = _
  exact c.walk.length_edges

def EvenEdges (X : Finset (Sym2 V)) : Prop :=
  ∀ v, #(X.filter fun e => v ∈ e) % 2 = 0

theorem Piece.even (c : Piece G) : EvenEdges c.edges := by
  classical
  intro v
  have he := (c.cycle.isTrail.even_countP_edges_iff v).mpr (by simp)
  rw [← Multiset.coe_countP, Multiset.countP_eq_card_filter, Nat.even_iff] at he
  exact he

private theorem leftover {X Y : Finset (Sym2 V)} (hx : EvenEdges X)
    (hy : EvenEdges Y) (sub : Y ⊆ X) : EvenEdges (X \ Y) := by
  intro v
  have eq : ((X \ Y).filter fun e => v ∈ e) =
      (X.filter fun e => v ∈ e) \ (Y.filter fun e => v ∈ e) := by
    ext e
    simp only [mem_sdiff,mem_filter]
    tauto
  rw [eq,card_sdiff (filter_subset_filter _ sub)]
  have := hx v
  have := hy v
  have := card_le_card (filter_subset_filter (fun e => v ∈ e) sub)
  omega

/-- Cut parity, proved directly on a set of unordered edges. -/
private theorem cut [Fintype V] (X : Finset (Sym2 V)) (hx : EvenEdges X)
    (S : Finset V) :
    (∑ e ∈ X, #(S.filter fun v => v ∈ e)) % 2 = 0 := by
  simp only [card_filter]
  rw [sum_comm]
  have add : ∀ s : Finset V, (∑ v ∈ s, #(X.filter fun e => v ∈ e)) % 2 = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert v s h ih => rw [sum_insert h,Nat.add_mod,hx v,ih]
  simpa only [card_filter] using add S

private theorem pair (S : Finset V) (x y : V) :
    (S.filter fun v => v ∈ s(x,y)) =
    (({x,y} : Finset V).filter fun v => v ∈ S) := by
  ext v
  simp [Sym2.mem_iff,and_comm]

private theorem on_cycle [Fintype V] (X : Finset (Sym2 V))
    (sub : ∀ e ∈ X, e ∈ G.edgeSet) (hx : EvenEdges X) {a b : V} (hab : s(a,b) ∈ X) :
    ∃ c : Piece G, c.edges ⊆ X ∧ s(a,b) ∈ c.edges := by
  let H := fromEdgeSet (X : Set (Sym2 V))
  have g : G.Adj a b := (G.mem_edgeSet).mp (sub _ hab)
  have hg : H ≤ G := fun _ _ h => G.mem_edgeSet.mp (sub _ ((fromEdgeSet_adj _).mp h).1)
  have edge : H.Adj a b := (fromEdgeSet_adj _).mpr ⟨hab,g.ne⟩
  let D := H \ fromEdgeSet {s(a,b)}
  have reach : D.Reachable a b := by
    by_contra hn
    let S := univ.filter (D.Reachable a)
    have ha : a ∈ S := mem_filter.mpr ⟨mem_univ _,Reachable.refl _⟩
    have hb : b ∉ S := fun h => hn (mem_filter.mp h).2
    have one : #(S.filter fun v => v ∈ s(a,b)) = 1 := by
      rw [pair]
      simp [filter_insert,filter_singleton,ha,hb]
    have other (e : Sym2 V) (he : e ∈ X.erase s(a,b)) :
        #(S.filter fun v => v ∈ e) % 2 = 0 := by
      induction e using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨ne,mem⟩ := mem_erase.mp he
        have nxy := (G.mem_edgeSet.mp (sub _ mem)).ne
        have adj : D.Adj x y := by
          refine (sdiff_adj _ _ _ _).mpr ⟨(fromEdgeSet_adj _).mpr ⟨mem,nxy⟩,?_⟩
          exact fun h => ne ((fromEdgeSet_adj _).mp h).1
        have iff : x ∈ S ↔ y ∈ S :=
          ⟨fun h => mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp h).2).trans adj.reachable⟩,
           fun h => mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp h).2).trans adj.symm.reachable⟩⟩
        rw [pair]
        by_cases hy : y ∈ S
        · simp [filter_insert,filter_singleton,iff.mpr hy,hy,nxy]
        · simp [filter_insert,filter_singleton,mt iff.mp hy,hy]
    have sum : ∀ t ⊆ X.erase s(a,b), (∑ e ∈ t, #(S.filter fun v => v ∈ e)) % 2 = 0 := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert e t h ih =>
        intro hs
        obtain ⟨he,ht⟩ := insert_subset_iff.mp hs
        rw [sum_insert h,Nat.add_mod,other e he,ih ht]
    have hcut := cut X hx S
    rw [← add_sum_erase _ _ hab,one,Nat.add_mod,sum _ (Subset.refl _)] at hcut
    contradiction
  obtain ⟨v,p,hp,hm⟩ := adj_and_reachable_delete_edges_iff_exists_cycle.mp ⟨edge,reach⟩
  have eq : (p.mapLe hg).edges = p.edges := by
    rw [Walk.mapLe,Walk.edges_map]
    have idmap : Sym2.map (⇑(SimpleGraph.Hom.ofLE hg)) = id := by
      funext e
      induction e using Sym2.inductionOn with
      | _ x y => rfl
    rw [idmap,List.map_id]
  refine ⟨⟨v,p.mapLe hg,hp.mapLe hg⟩,?_,?_⟩
  · intro e he
    change e ∈ (p.mapLe hg).edges at he
    rw [eq] at he
    have hh := p.edges_subset_edgeSet he
    unfold H at hh
    rw [edgeSet_fromEdgeSet] at hh
    exact hh.1
  · change s(a,b) ∈ (p.mapLe hg).edges
    rwa [eq]

/-- The selected edges are partitioned by a list of genuine simple cycles. -/
theorem decompose [Fintype V] (X : Finset (Sym2 V))
    (sub : ∀ e ∈ X, e ∈ G.edgeSet) (hx : EvenEdges X) :
    ∃ cs : List (Piece G),
      cs.Pairwise (fun i j => Disjoint i.edges j.edges) ∧
      (∀ e, e ∈ X ↔ ∃ c ∈ cs, e ∈ c.edges) ∧
      (cs.map fun c => c.walk.length).sum = #X := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases h : X.Nonempty
    · obtain ⟨e,he⟩ := h
      obtain ⟨c,hc,hem⟩ : ∃ c : Piece G, c.edges ⊆ X ∧ e ∈ c.edges := by
        induction e using Sym2.inductionOn with
        | _ a b => exact on_cycle X sub hx he
      have ss : X \ c.edges ⊂ X := ⟨sdiff_subset,fun hs => (mem_sdiff.mp (hs he)).2 hem⟩
      obtain ⟨cs,dis,cov,tot⟩ := ih _ ss (fun a ha => sub a (mem_sdiff.mp ha).1)
        (leftover hx c.even hc)
      refine ⟨c :: cs,List.pairwise_cons.mpr ⟨?_,dis⟩,?_,?_⟩
      · intro d hd
        exact disjoint_left.mpr fun a ha had =>
          (mem_sdiff.mp ((cov a).mpr ⟨d,hd,had⟩)).2 ha
      · intro a
        simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,← cov,mem_sdiff]
        exact ⟨fun ha => or_iff_not_imp_left.mpr fun hn => ⟨ha,hn⟩,
          fun h => h.elim (fun h => hc h) And.left⟩
      · rw [List.map_cons,List.sum_cons,tot,card_sdiff hc,← c.size]
        have := card_le_card hc
        omega
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨[], by simp⟩

private theorem scale (s : ℕ) (hs : 0 < s) : ∃ k : ℕ, 2^k ≤ s ∧ s < 2 * 2^k := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases h : 0 < s
    · obtain ⟨k,hl,hu⟩ := ih h
      by_cases h' : s + 1 < 2 * 2^k
      · exact ⟨k,by omega,h'⟩
      · exact ⟨k+1,by rw [pow_succ]; omega,by rw [pow_succ]; omega⟩
    · exact ⟨0,by simp,by simp; omega⟩

/-- Count a filter after transporting along an embedding covering its support. -/
private theorem filter_bij {A B : Type*} [Fintype A] (T : Finset B)
    (f : A → B) (inj : Function.Injective f) (into : ∀ a, f a ∈ T)
    (onto : ∀ b ∈ T, ∃ a, f a = b) (P : B → Prop) [DecidablePred P] :
    #(@Finset.filter A (fun a => P (f a)) (fun _ => Classical.propDecidable _) univ) = #(T.filter P) := by
  have de : @Finset.filter A (fun a => P (f a)) (fun _ => Classical.propDecidable _) univ =
      univ.filter (fun a => P (f a)) := by ext a; simp
  rw [de]
  refine card_bij (fun a _ => f a) (fun a ha =>
    mem_filter.mpr ⟨into a,(mem_filter.mp ha).2⟩) (fun _ _ _ _ eq => inj eq) ?_
  intro b hb
  obtain ⟨hb,hp⟩ := mem_filter.mp hb
  obtain ⟨a,rfl⟩ := onto b hb
  exact ⟨a,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩

private theorem ends_card [Fintype V] (e : Sym2 V) (he : e ∈ G.edgeSet) :
    #(univ.filter fun v => v ∈ e) = 2 := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have ne := (G.mem_edgeSet.mp he).ne
    rw [pair]
    simp [ne]

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- At the largest dyadic scale below the edge excess, the packing can
avoid a prescribed set of incident edges, up to the stated budget. -/
theorem prescribed (hg : G.minDegree ≥ 3) (x : V)
    (J : Finset (Sym2 V)) (inc : ∀ e ∈ J, e ∈ G.edgeSet ∧ x ∈ e)
    (k : ℕ) (hl : Fintype.card V + 2^k ≤ Fintype.card G.edgeSet)
    (hu : Fintype.card G.edgeSet < Fintype.card V + 2*2^k)
    (hj : #J + Fintype.card V + 2^k ≤ Fintype.card G.edgeSet + 1) :
    ∃ cs : List (Piece G),
      cs.Pairwise (fun i j => Disjoint i.edges j.edges) ∧
      (∀ c ∈ cs, Disjoint c.edges J) ∧
      ((cs.map fun c => c.walk.length).sum = 2^k ∨
        (cs.map fun c => c.walk.length).sum = 2^(k+1)) := by
  classical
  let A := Fin (Fintype.card G.edgeSet)
  let B := Fin (Fintype.card V)
  let ea : A ≃ G.edgeSet := (Fintype.equivFin _).symm
  let eb : B ≃ V := (Fintype.equivFin _).symm
  let f (i : A) := (ea i).val
  have inj : Function.Injective f := Subtype.val_injective.comp ea.injective
  have mem (i : A) : f i ∈ G.edgeSet := (ea i).property
  have into (i : A) : f i ∈ G.edgeFinset := mem_edgeFinset.mpr (mem i)
  have onto (e : Sym2 V) (he : e ∈ G.edgeFinset) : ∃ i, f i = e := by
    obtain ⟨i,hi⟩ := ea.surjective ⟨e,mem_edgeFinset.mp he⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  let R (i : A) (j : B) := eb j ∈ f i
  have ends (i : A) : #(col R i) = 2 := by
    have bij := filter_bij univ eb eb.injective (fun _ => mem_univ _)
      (fun v _ => eb.surjective v) (fun v => v ∈ f i)
    exact bij.trans (ends_card (f i) (mem i))
  have deg (j : B) : 3 ≤ #(row R univ j) := by
    have bij := filter_bij _ f inj into onto (fun e => eb j ∈ e)
    rw [← G.incidenceFinset_eq_filter,G.card_incidenceFinset_eq_degree] at bij
    refine le_trans ?_ bij.ge
    exact hg.trans (G.minDegree_le_degree _)
  let K := univ.filter (fun i => f i ∈ J)
  have incK : K ⊆ row R univ (eb.symm x) := by
    intro i hi
    have hr : R i (eb.symm x) := by
      unfold R
      rw [Equiv.apply_symm_apply]
      exact (inc _ (mem_filter.mp hi).2).2
    simpa only [row,mem_filter,mem_univ,true_and] using hr
  have sizeK : #K ≤ #J := by
    rw [← card_image_of_injective K inj]
    apply card_le_card
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hi).2
  obtain ⟨y,dis,even,w⟩ := star_packing R ends deg (eb.symm x) K incK k
    (by simpa only [A,B,Fintype.card_fin] using hl)
    (by simpa only [A,B,Fintype.card_fin] using hu)
    (by simp only [A,B,Fintype.card_fin]; omega)
  let X := y.image f
  have sub (e : Sym2 V) (he : e ∈ X) : e ∈ G.edgeSet := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact mem i
  have ex : EvenEdges X := by
    intro v
    obtain ⟨j,rfl⟩ := eb.surjective v
    unfold X
    rw [filter_image,card_image_of_injective _ inj]
    have eq : (y.filter fun a => eb j ∈ f a) = row R y j := by
      ext a
      simp [row,R]
    rw [eq]
    exact even j
  obtain ⟨cs,pairwise,covers,tot⟩ := decompose X sub ex
  refine ⟨cs,pairwise,?_,?_⟩
  · intro c hc
    apply disjoint_left.mpr
    intro e he heJ
    have heX := (covers e).mpr ⟨c,hc,he⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp heX
    exact disjoint_left.mp dis hi (mem_filter.mpr ⟨mem_univ _,heJ⟩)
  · rw [tot,show #X = #y from card_image_of_injective _ inj]
    exact w

theorem dyadic_scale (hg : G.minDegree ≥ 3) :
    ∃ k : ℕ, Fintype.card V + 2^k ≤ Fintype.card G.edgeSet ∧
      Fintype.card G.edgeSet < Fintype.card V + 2*2^k := by
  classical
  have hn : Nonempty V := by
    by_contra h
    haveI : IsEmpty V := not_nonempty_iff.mp h
    rw [G.minDegree_of_isEmpty] at hg
    omega
  have hp := Fintype.card_pos (α := V)
  have h := Finset.sum_le_sum (s := (univ : Finset V))
    (f := fun _ => 3) (g := fun v => G.degree v) (fun v _ => hg.trans (G.minDegree_le_degree v))
  rw [G.sum_degrees_eq_twice_card_edges,edgeFinset_card,
    sum_const_nat (m := 3) (fun _ _ => rfl),card_univ] at h
  obtain ⟨k,hl,hu⟩ := scale (Fintype.card G.edgeSet - Fintype.card V) (by omega)
  exact ⟨k,by omega,by omega⟩

/-- Multiplication by powers of two is ignored in this divisibility preorder. -/
def dividesOddPart (a b : ℕ) : Prop := ∃ j : ℕ, a ∣ b * 2^j

private theorem dom_self (n : ℕ) : dividesOddPart n n :=
  ⟨0,by simp⟩

private theorem dom_trans {a b d : ℕ} (u : dividesOddPart a b) (v : dividesOddPart b d) :
    dividesOddPart a d := by
  obtain ⟨i,hi⟩ := u
  obtain ⟨j,hj⟩ := v
  refine ⟨j+i,hi.trans ?_⟩
  rw [pow_add,← mul_assoc]
  exact mul_dvd_mul_right hj _

private theorem dom_sum {a : ℕ} (s : List ℕ) (h : ∀ b ∈ s, dividesOddPart a b) :
    dividesOddPart a s.sum := by
  induction s with
  | nil => exact ⟨0,by simp⟩
  | cons n s ih =>
    obtain ⟨i,hi⟩ := h n List.mem_cons_self
    obtain ⟨j,hj⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨i+j,?_⟩
    rw [List.sum_cons,add_mul,pow_add]
    apply dvd_add
    · rw [← mul_assoc]
      exact dvd_mul_of_dvd_left hi _
    · rw [mul_comm (2^i),← mul_assoc]
      exact dvd_mul_of_dvd_left hj _

private theorem least_length (s : List ℕ) (hne : s ≠ [])
    (comp : ∀ a ∈ s, ∀ b ∈ s, dividesOddPart a b ∨ dividesOddPart b a) :
    ∃ a ∈ s, ∀ b ∈ s, dividesOddPart a b := by
  induction s with
  | nil => contradiction
  | cons n s ih =>
    by_cases empty : s = []
    · subst s
      exact ⟨n,List.mem_cons_self,by simp [dom_self]⟩
    obtain ⟨a,ha,low⟩ := ih empty (fun i hi j hj =>
      comp i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))
    rcases comp n List.mem_cons_self a (List.mem_cons_of_mem _ ha) with h | h
    · refine ⟨n,List.mem_cons_self,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact dom_self _
      · exact dom_trans h (low b hb)
    · refine ⟨a,List.mem_cons_of_mem _ ha,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h
      · exact low b hb

/-- Either a single power-of-two cycle already exists away from J, or
two edge-disjoint cycles away from J have incomparable odd parts.
This theorem does not rule out the second alternative. -/
theorem alternative (hg : G.minDegree ≥ 3) (x : V)
    (J : Finset (Sym2 V)) (inc : ∀ e ∈ J, e ∈ G.edgeSet ∧ x ∈ e)
    (k : ℕ) (hl : Fintype.card V + 2^k ≤ Fintype.card G.edgeSet)
    (hu : Fintype.card G.edgeSet < Fintype.card V + 2*2^k)
    (hj : #J + Fintype.card V + 2^k ≤ Fintype.card G.edgeSet + 1) :
    (∃ (j : ℕ) (c : Piece G), 2 ≤ j ∧ c.walk.length = 2^j ∧ Disjoint c.edges J) ∨
    ∃ c d : Piece G, Disjoint c.edges J ∧ Disjoint d.edges J ∧
      Disjoint c.edges d.edges ∧ ¬ dividesOddPart c.walk.length d.walk.length ∧
      ¬ dividesOddPart d.walk.length c.walk.length := by
  obtain ⟨cs,pairwise,avoid,tot⟩ := prescribed G hg x J inc k hl hu hj
  let L := cs.map fun c => c.walk.length
  obtain ⟨j,hj⟩ : ∃ j : ℕ, L.sum = 2^j :=
    tot.elim (fun h => ⟨k,h⟩) (fun h => ⟨k+1,h⟩)
  have nonempty : L ≠ [] := by
    intro he
    rw [he,List.sum_nil] at hj
    exact (Nat.pow_pos (by decide : 0 < 2) (n := j)).ne hj
  by_cases comp : ∀ a ∈ L, ∀ b ∈ L, dividesOddPart a b ∨ dividesOddPart b a
  · obtain ⟨a,ha,low⟩ := least_length L nonempty comp
    obtain ⟨i,div⟩ := dom_sum L low
    rw [hj,← pow_add] at div
    obtain ⟨t,_,ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp div
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
    refine Or.inl ⟨t,c,?_,ht,avoid c hc⟩
    have := c.cycle.three_le_length
    by_contra! h
    have small : t = 0 ∨ t = 1 := by omega
    rcases small with rfl | rfl <;> simp at ht <;> omega
  · push_neg at comp
    obtain ⟨a,ha,b,hb,h1,h2⟩ := comp
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
    have ne : c ≠ d := by rintro rfl; exact h1 (dom_self _)
    have dis := pairwise.forall (fun _ _ h => h.symm) hc hd ne
    exact Or.inr ⟨c,d,avoid _ hc,avoid _ hd,dis,h1,h2⟩

/-- The selected cycles are simple, edge-disjoint, and avoid the given edge. -/
theorem avoid_edge (hg : G.minDegree ≥ 3) (e : Sym2 V) (he : e ∈ G.edgeSet) :
    ∃ (j : ℕ) (cs : List (Piece G)), 2 ≤ j ∧
      cs.Pairwise (fun i l => Disjoint i.edges l.edges) ∧
      (∀ c ∈ cs, e ∉ c.edges) ∧ (cs.map fun c => c.walk.length).sum = 2^j := by
  obtain ⟨x,hx⟩ : ∃ x : V, x ∈ e := by
    induction e using Sym2.inductionOn with
    | _ a b => exact ⟨a,by simp⟩
  obtain ⟨k,hl,hu⟩ := dyadic_scale G hg
  have inc : ∀ a ∈ ({e} : Finset _), a ∈ G.edgeSet ∧ x ∈ a := by
    simpa using And.intro he hx
  obtain ⟨cs,pairwise,avoid,tot⟩ := prescribed G hg x {e} inc k hl hu
    (by rw [card_singleton]; omega)
  obtain ⟨j,hj⟩ : ∃ j : ℕ, (cs.map fun c => c.walk.length).sum = 2^j :=
    tot.elim (fun h => ⟨k,h⟩) (fun h => ⟨k+1,h⟩)
  refine ⟨j,cs,?_,pairwise,fun c hc => disjoint_singleton_right.mp (avoid c hc),hj⟩
  cases cs with
  | nil =>
    simp only [List.map_nil,List.sum_nil] at hj
    exact ((Nat.pow_pos (by decide : 0 < 2) (n := j)).ne hj).elim
  | cons c cs =>
    have := c.cycle.three_le_length
    rw [List.map_cons,List.sum_cons] at hj
    by_contra! h
    have small : j = 0 ∨ j = 1 := by omega
    rcases small with rfl | rfl <;> simp only [pow_zero,pow_one] at hj <;> omega

/-- This is the remaining alternative, a necessary condition on a counterexample. -/
def Separated (H : SimpleGraph V) : Prop :=
  ∀ e ∈ H.edgeSet, ∃ c d : Piece H, e ∉ c.edges ∧ e ∉ d.edges ∧
    Disjoint c.edges d.edges ∧ ¬ dividesOddPart c.walk.length d.walk.length ∧
    ¬ dividesOddPart d.walk.length c.walk.length

end
end Erdos64.Packing

namespace Erdos64
open SimpleGraph Packing

/-- The first disjunct is the target of Formal Conjectures, Erdős 64.
The second disjunct remains a genuine obstacle. -/
theorem power_or_separated :
    ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      G.minDegree ≥ 3 → (∃ (k : ℕ) (v : V) (c : G.Walk v v),
        k ≥ 2 ∧ c.IsCycle ∧ c.length = 2^k) ∨ Separated G := by
  classical
  intro V G _ _ hg
  by_cases hit : ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2^k
  · exact Or.inl hit
  right
  intro e he
  obtain ⟨x,hx⟩ : ∃ x : V, x ∈ e := by
    induction e using Sym2.inductionOn with
    | _ a b => exact ⟨a,by simp⟩
  obtain ⟨k,hl,hu⟩ := dyadic_scale G hg
  have inc : ∀ a ∈ ({e} : Finset _), a ∈ G.edgeSet ∧ x ∈ a := by
    simpa using And.intro he hx
  rcases alternative G hg x {e} inc k hl hu (by rw [Finset.card_singleton]; omega) with
    ⟨j,c,hj,sz,_⟩ | ⟨c,d,hc,hd,rest⟩
  · exact (hit ⟨j,c.base,c.walk,hj,c.cycle,sz⟩).elim
  · exact ⟨c,d,Finset.disjoint_singleton_right.mp hc,Finset.disjoint_singleton_right.mp hd,rest⟩

#print axioms Packing.decompose
#print axioms Packing.prescribed
#print axioms Packing.dyadic_scale
#print axioms Packing.alternative
#print axioms Packing.avoid_edge
#print axioms power_or_separated
end Erdos64
