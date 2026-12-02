import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Lattice.Nat

/-! Any total dominating set D gives a maximal matching of size at most
|E|−|V|+|D|. For trees this resolves normalized survivor 604. -/
namespace MatchingTotal
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V]
abbrev Family (V : Type*) := Finset (Finset V)
def Matching (M : Family V) : Prop := ∀ p∈M, ∀ q∈M, p≠q → Disjoint p q
def Hits (F E : Family V) : Prop := ∀ e∈E, ∃ p∈F, ¬Disjoint e p
/-- A matching is inclusion-maximal iff no edge can be added disjointly. -/
def MaxMatching (E M : Family V) : Prop := M⊆E ∧ Matching M ∧ Hits M E

private theorem extend (E B : Family V) (hne : ∀ e∈E, e.Nonempty) (hB : B⊆E) (hm : Matching B) :
    ∃ M : Family V, B⊆M ∧ MaxMatching E M := by
  classical
  let L := E.powerset.filter fun M => B⊆M ∧ Matching M
  have hb : B∈L := mem_filter.mpr ⟨mem_powerset.mpr hB,Subset.rfl,hm⟩
  obtain ⟨M,hM,hmax⟩ := exists_max_image L Finset.card ⟨B,hb⟩
  obtain ⟨hME,hBM,hmatch⟩ := mem_filter.mp hM
  have hsub := mem_powerset.mp hME
  refine ⟨M,hBM,hsub,hmatch,?_⟩
  intro e he
  by_contra! h
  have hn : e∉M := by
    intro heM
    obtain ⟨x,hx⟩ := hne _ he
    exact Finset.disjoint_left.mp (h e heM) hx hx
  have him : Matching (insert e M) := by
    intro p hp q hq hne
    by_cases hpe : p=e
    · subst p
      have hqM := (mem_insert.mp hq).resolve_left (Ne.symm hne)
      exact h _ hqM
    · have hpM := (mem_insert.mp hp).resolve_left hpe
      by_cases hqe : q=e
      · subst q; exact (h _ hpM).symm
      · exact hmatch _ hpM _ ((mem_insert.mp hq).resolve_left hqe) hne
  have hcard := hmax (insert e M) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he hsub),
    hBM.trans (subset_insert _ _),him⟩)
  rw [card_insert_of_notMem hn] at hcard
  omega

/-- Conversion from any edge dominating family F to a no-larger maximal matching.
First match maximally inside F, then extend. An F-edge not already used has
one endpoint blocked by the first matching, so cannot account for two new
mutually disjoint edges of the extension. -/
theorem matching_of_edge_dom (E F : Family V) (h2 : ∀ e∈E, e.card=2) (hF : F⊆E) (hits : Hits F E) :
    ∃ M : Family V, MaxMatching E M ∧ M.card ≤ F.card := by
  classical
  have nonempty (e : Finset V) (he : e∈E) : e.Nonempty := card_pos.mp (by rw [h2 e he];decide)
  obtain ⟨B,_,hB,hbm,hbh⟩ := extend F ∅ (fun e he => nonempty e (hF he)) (empty_subset _) (by simp [Matching])
  obtain ⟨M,hBM,hM⟩ := extend E B nonempty (hB.trans hF) hbm
  have assign (e : M) : ∃ f∈F, ¬Disjoint e.val f ∧ (e.val∈B → f=e.val) ∧ (e.val∉B → f∉B) := by
    by_cases h : e.val∈B
    · obtain ⟨v,hv⟩ := nonempty _ (hM.1 e.2)
      exact ⟨_,hB h,fun hd => Finset.disjoint_left.mp hd hv hv,fun _ => rfl,fun hn => False.elim (hn h)⟩
    · obtain ⟨f,hf,ht⟩ := hits _ (hM.1 e.2)
      refine ⟨f,hf,ht,fun he => False.elim (h he),fun _ hfb => ?_⟩
      have hne : e.val≠f := fun he => h (he ▸ hfb)
      exact ht (hM.2.1 _ e.2 _ (hBM hfb) hne)
  choose c hc htouch hind hout using assign
  have inj : Function.Injective c := by
    intro a b he
    by_contra ne
    have hab : a.val≠b.val := fun H => ne (Subtype.ext H)
    have hdis := hM.2.1 _ a.2 _ b.2 hab
    by_cases ha : a.val∈B <;> by_cases hb : b.val∈B
    · exact hab ((hind a ha).symm.trans (he.trans (hind b hb)))
    · exact hout b hb (he ▸ ((hind a ha) ▸ ha))
    · exact hout a ha (he ▸ ((hind b hb) ▸ hb))
    · let f := c a
      obtain ⟨g,hg,hgf⟩ := hbh f (hc a)
      have hag := hM.2.1 _ a.2 _ (hBM hg) (fun h => ha (h ▸ hg))
      have hbg := hM.2.1 _ b.2 _ (hBM hg) (fun h => hb (h ▸ hg))
      obtain ⟨x,hxa,hxf⟩ := not_disjoint_iff.mp (htouch a)
      obtain ⟨y,hyb,hyf⟩ := not_disjoint_iff.mp (htouch b)
      obtain ⟨z,hzf,hzg⟩ := not_disjoint_iff.mp hgf
      have hxy : x≠y := fun h => Finset.disjoint_left.mp hdis hxa (h ▸ hyb)
      have hxz : x≠z := fun h => Finset.disjoint_left.mp hag hxa (h ▸ hzg)
      have hyz : y≠z := fun h => Finset.disjoint_left.mp hbg hyb (h ▸ hzg)
      rw [←he] at hyf
      have hthree : 2<f.card := two_lt_card_iff.mpr ⟨x,y,z,hxf,hyf,hzf,hxy,hxz,hyz⟩
      rw [h2 f (hF (hc a))] at hthree; omega
  let embed (e : M) : F := ⟨c e,hc e⟩
  have hinj : Function.Injective embed := fun _ _ he => inj (congrArg Subtype.val he)
  exact ⟨M,hM,by simpa using Fintype.card_le_of_injective embed hinj⟩

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
def edges : Family V := G.edgeFinset.image Sym2.toFinset
private theorem edge_iff (e : Finset V) : e∈edges G ↔ ∃ x y, G.Adj x y ∧ e={x,y} := by
  constructor
  · intro he; obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    induction p using Sym2.inductionOn with
    | _ x y => exact ⟨x,y,G.mem_edgeFinset.mp hp,Sym2.toFinset_mk_eq⟩
  · rintro ⟨x,y,ha,rfl⟩
    exact mem_image.mpr ⟨s(x,y),G.mem_edgeFinset.mpr ha,Sym2.toFinset_mk_eq⟩
private theorem pair_card {e : Finset V} (he : e∈edges G) : e.card=2 := by
  obtain ⟨x,y,h,rfl⟩ := (edge_iff G _).mp he
  simp [h.ne]

def TotalDom (D : Finset V) : Prop := ∀ v, ∃ d∈D, G.Adj v d
private def monoEdges (D : Finset V) :=
  (edges G).filter fun e => (∀ v∈e, v∈D) ∨ (∀ v∈e, v∉D)

private theorem dom_hits {D : Finset V} (hD : TotalDom G D) : Hits (monoEdges G D) (edges G) := by
  intro e he
  by_cases hem : e∈monoEdges G D
  · obtain ⟨v,hv⟩ := card_pos.mp (by rw [pair_card G he]; decide)
    exact ⟨e,hem,fun hd => Finset.disjoint_left.mp hd hv hv⟩
  · have hnot : ¬∀ v∈e, v∉D := fun h => hem (mem_filter.mpr ⟨he,Or.inr h⟩)
    push Not at hnot
    obtain ⟨v,hv,hvD⟩ := hnot
    obtain ⟨w,hw,hadj⟩ := hD v
    refine ⟨{v,w},mem_filter.mpr ⟨(edge_iff G _).mpr ⟨v,w,hadj,rfl⟩,Or.inl ?_⟩,?_⟩
    · intro z hz; rcases mem_insert.mp hz with rfl|he; exact hvD; exact (mem_singleton.mp he) ▸ hw
    · exact fun hd => Finset.disjoint_left.mp hd hv (mem_insert_self ..)

private theorem cross_count {D : Finset V} (hD : TotalDom G D) :
    (univ \ D).card ≤ (edges G \ monoEdges G D).card := by
  classical
  let O := univ \ D
  choose p hp he using hD
  have outside (v : O) : v.val∉D := (mem_sdiff.mp v.2).2
  have chosen (v : O) : {v.val,p v.val}∈edges G \ monoEdges G D := by
    refine mem_sdiff.mpr ⟨(edge_iff G _).mpr ⟨_,_,he _,rfl⟩,?_⟩
    intro hm
    rcases (mem_filter.mp hm).2 with h|h
    · exact outside v (h _ (mem_insert_self ..))
    · exact h _ (mem_insert_of_mem (mem_singleton_self _)) (hp _)
  let f (v : O) : ↥(edges G \ monoEdges G D) := ⟨_,chosen v⟩
  have inj : Function.Injective f := by
    intro v w h
    have eq : {v.val,p v.val} = ({w.val,p w.val} : Finset V) := congrArg Subtype.val h
    have hv : v.val∈({w.val,p w.val} : Finset V) := eq ▸ mem_insert_self ..
    rcases mem_insert.mp hv with e|e
    · exact Subtype.ext e
    · exact False.elim (outside v ((mem_singleton.mp e) ▸ hp _))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

/-- Cyclomatic refinement, in subtraction-free notation and without
connectedness. -/
theorem witness (D : Finset V) (hD : TotalDom G D) :
    ∃ M : Family V, MaxMatching (edges G) M ∧ M.card+Fintype.card V ≤ G.edgeFinset.card+D.card := by
  classical
  have sub : monoEdges G D ⊆ edges G := filter_subset ..
  obtain ⟨M,hm,hsize⟩ := matching_of_edge_dom (edges G) (monoEdges G D) (fun _ he=>pair_card G he) sub (dom_hits G hD)
  have hc := cross_count G hD
  have hp := card_sdiff_add_card_eq_card sub
  have ho := card_sdiff_add_card_eq_card (subset_univ D)
  rw [card_univ] at ho
  have hcard : (edges G).card≤G.edgeFinset.card := card_image_le
  exact ⟨M,hm,by omega⟩

noncomputable def minMaxMatch :=
  sInf {n | ∃ M : Family V, MaxMatching (edges G) M ∧ M.card=n}
noncomputable def totalNumber := sInf {n | ∃ D : Finset V, TotalDom G D ∧ D.card=n}

theorem cyclomatic (hiso : ∀ v, ∃ w, G.Adj v w) :
    minMaxMatch G+Fintype.card V ≤ G.edgeFinset.card+totalNumber G := by
  have ht : TotalDom G univ := by intro v; obtain ⟨w,hw⟩ := hiso v; exact ⟨w,mem_univ _,hw⟩
  obtain ⟨D,hD,he⟩ := Nat.sInf_mem (s:={n | ∃ D : Finset V, TotalDom G D ∧ D.card=n})
    ⟨_,univ,ht,rfl⟩
  obtain ⟨M,hM,hsize⟩ := witness G D hD
  have hm : minMaxMatch G ≤ M.card :=
    Nat.sInf_le (s:={n | ∃ M : Family V, MaxMatching (edges G) M ∧ M.card=n}) ⟨M,hM,rfl⟩
  change D.card=totalNumber G at he
  omega

theorem normalized_604 (hn : 2≤Fintype.card V) (hT : G.IsTree) :
    minMaxMatch G+1 ≤ totalNumber G := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  have hiso (v : V) : ∃ w, G.Adj v w := by
    obtain ⟨w,hw⟩ := exists_ne v
    obtain ⟨p⟩ := hT.connected.preconnected v w
    cases p with
    | nil => exact False.elim (hw rfl)
    | cons h _ => exact ⟨_,h⟩
  have bound := cyclomatic G hiso
  have tree_size := hT.card_edgeFinset
  omega

#print axioms matching_of_edge_dom
#print axioms cyclomatic
#print axioms normalized_604

/-- The classical converse bound: on a graph without isolates, the endpoints
of an inclusion-maximal matching are a total dominating set. -/
theorem normalized_218 (hiso : ∀ v, ∃ w, G.Adj v w) :
    totalNumber G ≤ 2*minMaxMatch G := by
  classical
  have hn : ∀ e∈edges G, e.Nonempty := by
    intro e he
    obtain ⟨x,_,_,rfl⟩ := (edge_iff G _).mp he
    exact insert_nonempty x _
  obtain ⟨M,_,hm⟩ := extend (edges G) ∅ hn (empty_subset _) (by simp [Matching])
  let A := {n | ∃ M : Family V, MaxMatching (edges G) M ∧ M.card=n}
  obtain ⟨M,hM,he⟩ := Nat.sInf_mem (s:=A) ⟨_,M,hm,rfl⟩
  let D := M.biUnion id
  have inD {e : Finset V} (he : e∈M) {x : V} (hx : x∈e) : x∈D :=
    mem_biUnion.mpr ⟨e,he,hx⟩
  have hD : TotalDom G D := by
    intro x
    by_cases h : x∈D
    · obtain ⟨e,me,hxe⟩ := mem_biUnion.mp h
      obtain ⟨u,v,ad,rfl⟩ := (edge_iff G e).mp (hM.1 me)
      simp only [id_eq,mem_insert,mem_singleton] at hxe
      rcases hxe with rfl|rfl
      · exact ⟨v,inD me (mem_insert_of_mem (mem_singleton_self _)),ad⟩
      · exact ⟨u,inD me (mem_insert_self ..),ad.symm⟩
    · obtain ⟨v,ad⟩ := hiso x
      have e : ({x,v}:Finset V)∈edges G := (edge_iff G _).mpr ⟨x,v,ad,rfl⟩
      obtain ⟨p,hp,hit⟩ := hM.2.2 _ e
      obtain ⟨z,hze,hzp⟩ := not_disjoint_iff.mp hit
      simp only [mem_insert,mem_singleton] at hze
      rcases hze with rfl|rfl
      · exact (h (inD hp hzp)).elim
      · exact ⟨_,inD hp hzp,ad⟩
  have hsize : D.card ≤ 2*M.card := by
    calc D.card ≤ ∑ e∈M, (id e).card := card_biUnion_le
      _ = ∑ _e∈M, 2 := sum_congr rfl (fun e he => pair_card G (hM.1 he))
      _ = 2*M.card := by simp [Nat.mul_comm]
  have hmin : totalNumber G≤D.card :=
    Nat.sInf_le (s:={n | ∃ D : Finset V,TotalDom G D ∧ D.card=n}) ⟨D,hD,rfl⟩
  change M.card=minMaxMatch G at he
  omega

#print axioms normalized_218

/- The walk to the root supplies a strictly shallower neighbor. -/
omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
private theorem shallower_exists (hT : G.IsTree) {r v : V} (h : v≠r) :
    ∃ p, G.Adj v p ∧ G.dist r p < G.dist r v := by
  obtain ⟨q,hq⟩ := hT.connected.exists_walk_length_eq_dist v r
  cases q with
  | nil => exact (h rfl).elim
  | @cons v p r e w =>
    refine ⟨p,e,?_⟩
    rw [Walk.length_cons,dist_comm] at hq
    have low := G.dist_le w
    rw [dist_comm] at low
    omega

/- In a tree all shallower neighbors lie at the same unique parent. -/
omit [Fintype V] [DecidableRel G.Adj] in
private theorem shallower_unique (hT : G.IsTree) (r v : V) {a b : V}
    (ea : G.Adj v a) (eb : G.Adj v b)
    (ha : G.dist r a < G.dist r v) (hb : G.dist r b < G.dist r v) : a=b := by
  obtain ⟨p,hp,hplen⟩ := (hT.connected r v).exists_path_of_dist
  have H (w : V) (ew : G.Adj v w) (hshort : G.dist r w < G.dist r v) : p.penultimate=w := by
    obtain ⟨q,hq,hqlen⟩ := (hT.connected r w).exists_path_of_dist
    have hmem : w∈p.support := by
      by_contra hn
      have hh := hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hq hp ew.symm hn
      have ee := hT.isAcyclic.path_concat hp hq ew hh
      rw [← hplen,← hqlen,ee,Walk.length_concat] at hshort
      omega
    rw [hT.isAcyclic.path_concat hq hp ew.symm hmem,Walk.penultimate_concat]
  exact (H a ea ha).symm.trans (H b eb hb)

def Dominates (D : Finset V) : Prop := ∀ v, v∈D ∨ ∃ d∈D, G.Adj v d

/-- Every dominating set of a nontrivial tree produces an edge-dominating set
of no larger size, by taking the parent edge of each of its vertices. -/
theorem tree_edge_dom_from_vertex_dom (hn : 2≤Fintype.card V) (hT : G.IsTree)
    (D : Finset V) (hD : Dominates G D) :
    ∃ F : Family V, F⊆edges G ∧ Hits F (edges G) ∧ F.card≤D.card := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨r⟩ := hT.connected.nonempty
  have pick (v : V) : ∃ p, G.Adj v p ∧ (v≠r → G.dist r p < G.dist r v) := by
    by_cases h : v=r
    · obtain ⟨w,hw⟩ := exists_ne v
      obtain ⟨p⟩ := hT.connected.preconnected v w
      cases p with
      | nil => exact (hw rfl).elim
      | cons e _ => exact ⟨_,e,fun hh => (hh h).elim⟩
    · obtain ⟨p,hp,hs⟩ := shallower_exists G hT h
      exact ⟨p,hp,fun _ => hs⟩
  choose p ep hp using pick
  let f (v : V) : Finset V := {v,p v}
  let F := D.image f
  have hsub : F⊆edges G := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact (edge_iff G _).mpr ⟨_,_,ep v,rfl⟩
  have hF (v) (hv : v∈D) : f v∈F := mem_image_of_mem f hv
  have hit {q : V} {e : Finset V} (hv : q∈D) (he : q∈e) :
      ∃ s∈F, ¬Disjoint e s := ⟨f q,hF q hv,not_disjoint_iff.mpr ⟨q,he,mem_insert_self ..⟩⟩
  have oriented {v w : V} (evw : G.Adj v w) (hab : G.dist r v < G.dist r w) :
      ∃ s∈F, ¬Disjoint ({v,w}:Finset V) s := by
    rcases hD w with hw|⟨d,hd,ed⟩
    · exact hit hw (mem_insert_of_mem (mem_singleton_self _))
    by_cases eq : d=v
    · exact hit (eq ▸ hd) (mem_insert_self ..)
    have hwd : G.dist r w < G.dist r d := by
      rcases hT.dist_eq_dist_add_one_of_adj r ed with h|h
      · have ee : d=v := shallower_unique G hT r w ed evw.symm (by omega) hab
        exact (eq ee).elim
      · omega
    have hdroot : d≠r := by
      intro ee
      subst d
      simp only [dist_self] at hwd
      omega
    have heq : p d=w := shallower_unique G hT r d (ep d) ed.symm (hp d hdroot) hwd
    refine ⟨f d,hF d hd,not_disjoint_iff.mpr ⟨w,mem_insert_of_mem (mem_singleton_self _),?_⟩⟩
    simp [f,heq]
  refine ⟨F,hsub,?_,card_image_le⟩
  intro e he
  obtain ⟨a,b,ab,rfl⟩ := (edge_iff G _).mp he
  rcases hT.dist_eq_dist_add_one_of_adj r ab with h|h
  · rw [pair_comm]
    exact oriented ab.symm (by omega)
  · exact oriented ab (by omega)

noncomputable def dominationNumber := sInf {n | ∃ D : Finset V, Dominates G D ∧ D.card=n}

theorem tree_saturation_le_domination (hn : 2≤Fintype.card V) (hT : G.IsTree) :
    minMaxMatch G≤dominationNumber G := by
  have hd : Dominates G univ := fun _ => Or.inl (mem_univ _)
  obtain ⟨D,hD,he⟩ := Nat.sInf_mem (s:={n | ∃ D : Finset V,Dominates G D ∧ D.card=n})
    ⟨_,univ,hd,rfl⟩
  obtain ⟨F,hsub,hdF,hφ⟩ := tree_edge_dom_from_vertex_dom G hn hT D hD
  obtain ⟨M,hM,hsize⟩ := matching_of_edge_dom (edges G) F (fun _ he=>pair_card G he) hsub hdF
  have hm : minMaxMatch G ≤ M.card :=
    Nat.sInf_le (s:={n | ∃ M : Family V, MaxMatching (edges G) M ∧ M.card=n}) ⟨M,hM,rfl⟩
  exact hm.trans (hsize.trans (hφ.trans he.le))

noncomputable def independentDominationNumber :=
  sInf {n | ∃ D : Finset V, Dominates G D ∧ G.IsIndepSet (↑D : Set V) ∧ D.card=n}

theorem tree_saturation_le_independent_domination (hn : 2≤Fintype.card V) (hT : G.IsTree) :
    minMaxMatch G ≤ independentDominationNumber G := by
  classical
  obtain ⟨S,hS⟩ := G.maximumIndepSet_exists
  have hD : Dominates G S := by
    intro v
    by_contra hv
    push Not at hv
    have hInd : G.IsIndepSet (↑(insert v S) : Set V) := by
      intro x hx y hy nxy hxy
      change x∈insert v S at hx
      change y∈insert v S at hy
      rcases mem_insert.mp hx with hxv|hxs <;> rcases mem_insert.mp hy with hyv|hys
      · exact nxy (hxv.trans hyv.symm)
      · rw [hxv] at hxy
        exact hv.2 y hys hxy
      · rw [hyv] at hxy
        exact hv.2 x hxs hxy.symm
      · exact hS.isIndepSet hxs hys nxy hxy
    have lb := hInd.card_le_indepNum
    rw [card_insert_of_notMem hv.1,G.maximumIndepSet_card_eq_indepNum S hS] at lb
    omega
  obtain ⟨D,hD,_,he⟩ := Nat.sInf_mem (s:={n | ∃ D : Finset V, Dominates G D ∧
    G.IsIndepSet (↑D : Set V) ∧ D.card=n}) ⟨_,S,hD,hS.isIndepSet,rfl⟩
  have bd : dominationNumber G ≤ D.card :=
    Nat.sInf_le (s:={n | ∃ D : Finset V, Dominates G D ∧ D.card=n}) ⟨D,hD,rfl⟩
  exact (tree_saturation_le_domination G hn hT).trans (bd.trans he.le)

#print axioms tree_edge_dom_from_vertex_dom
#print axioms tree_saturation_le_domination
#print axioms tree_saturation_le_independent_domination

omit [Fintype V] [DecidableRel G.Adj] in
/-- Keep one edge from each outside vertex to its chosen dominator, then extend
the resulting star forest to a spanning tree. -/
theorem domination_spanning_tree (hc : G.Connected) (D : Finset V) (hD : Dominates G D) :
    ∃ T : SimpleGraph V, T≤G ∧ T.IsTree ∧ Dominates T D := by
  classical
  have pick (x : V) : ∃ p, x∉D → p∈D ∧ G.Adj x p := by
    rcases hD x with hx|⟨p,hp,e⟩
    · exact ⟨x,fun h => (h hx).elim⟩
    · exact ⟨p,fun _ => ⟨hp,e⟩⟩
  choose p hp using pick
  let H : SimpleGraph V := {
    Adj := fun x y => (x∉D ∧ p x=y) ∨ (y∉D ∧ p y=x)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨by
      intro x h
      rcases h with ⟨hx,e⟩|⟨hx,e⟩ <;> exact hx (e ▸ (hp x hx).1)⟩ }
  have leG : H≤G := by
    intro a b h
    rcases h with ⟨ha,rfl⟩|⟨hb,rfl⟩
    · exact (hp a ha).2
    · exact (hp b hb).2.symm
  have only {x z : V} (hx : x∉D) (he : H.Adj x z) : z=p x := by
    rcases he with ⟨_,h⟩|⟨hz,h⟩
    · exact h.symm
    · exact (hx (h ▸ (hp z hz).1)).elim
  have noReach {x y : V} (hx : x∉D) (he : H.Adj x y) :
      ¬ (H.deleteEdges {s(x,y)}).Reachable x y := by
    rintro ⟨w⟩
    cases w with
    | nil => exact he.ne rfl
    | @cons _ z _ ew _ =>
      obtain ⟨hh,hno⟩ := deleteEdges_adj.mp ew
      have ez : z=y := (only hx hh).trans (only hx he).symm
      subst z
      exact hno (Set.mem_singleton _)
  have acyc : H.IsAcyclic := by
    apply isAcyclic_iff_forall_adj_isBridge.mpr
    intro x y he
    rcases he with h|h
    · exact isBridge_iff.mpr (noReach h.1 (Or.inl h))
    · have h₁ := isBridge_iff.mpr (noReach h.1 (Or.inl h))
      exact Sym2.eq_swap ▸ h₁
  obtain ⟨T,leT,leGT,hT⟩ := hc.exists_isTree_le_of_le_of_isAcyclic leG acyc
  refine ⟨T,leGT,hT,?_⟩
  intro x
  by_cases hx : x∈D
  · exact Or.inl hx
  · exact Or.inr ⟨p x,(hp x hx).1,leT (Or.inl ⟨hx,rfl⟩)⟩

private theorem edge_count_exact : (edges G).card=G.edgeFinset.card := by
  apply card_image_of_injective
  intro a b h
  apply Sym2.ext
  intro x
  rw [← Sym2.mem_toFinset,← Sym2.mem_toFinset,h]

/-- Every connected nontrivial graph satisfies saturation at most ordinary
domination plus the cyclomatic number. -/
theorem domination_cyclomatic (hn : 2≤Fintype.card V) (hc : G.Connected) :
    minMaxMatch G+Fintype.card V ≤ G.edgeFinset.card+1+dominationNumber G := by
  classical
  have hw : Dominates G univ := fun _ => Or.inl (mem_univ _)
  obtain ⟨D,hD,he⟩ := Nat.sInf_mem (s:={n | ∃ D : Finset V,Dominates G D ∧ D.card=n})
    ⟨_,univ,hw,rfl⟩
  obtain ⟨T,hTG,hT,hdT⟩ := domination_spanning_tree G hc D hD
  obtain ⟨F,hF,hHit,hSize⟩ := tree_edge_dom_from_vertex_dom T hn hT D hdT
  have tsub : edges T⊆edges G := by
    intro e he
    obtain ⟨x,y,h,rfl⟩ := (edge_iff T e).mp he
    exact (edge_iff G _).mpr ⟨x,y,hTG h,rfl⟩
  let A := F ∪ (edges G \ edges T)
  have aSub : A⊆edges G := union_subset_iff.mpr ⟨hF.trans tsub,sdiff_subset⟩
  have aHits : Hits A (edges G) := by
    intro e he
    by_cases h : e∈edges T
    · obtain ⟨p,hp,hh⟩ := hHit e h
      exact ⟨p,mem_union.mpr (Or.inl hp),hh⟩
    · refine ⟨e,mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨he,h⟩)),?_⟩
      have e_nonempty : e.Nonempty := by
        obtain ⟨x,_,_,rfl⟩ := (edge_iff G e).mp he
        exact insert_nonempty _ _
      obtain ⟨x,hx⟩ := e_nonempty
      exact not_disjoint_iff.mpr ⟨x,hx,hx⟩
  obtain ⟨M,hM,hSize'⟩ := matching_of_edge_dom (edges G) A
    (fun _ h => pair_card G h) aSub aHits
  have hm : minMaxMatch G≤M.card :=
    Nat.sInf_le (s:={n | ∃ M : Family V,MaxMatching (edges G) M ∧ M.card=n}) ⟨M,hM,rfl⟩
  have ACard : A.card ≤ F.card+(edges G \ edges T).card := card_union_le _ _
  have rank := card_sdiff_add_card_eq_card tsub
  rw [edge_count_exact,edge_count_exact] at rank
  have tcard := hT.card_edgeFinset
  change D.card=dominationNumber G at he
  omega

#print axioms domination_spanning_tree
#print axioms domination_cyclomatic

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
private theorem geodesic_index_gap {u v : V} {p : G.Walk u v}
    (hp : p.length=G.dist u v) (i j : Fin (p.length+1))
    (q : G.Walk (p.getVert i.val) (p.getVert j.val)) :
    j.val ≤ i.val+q.length := by
  let w := (p.take i.val).append (q.append (p.drop j.val))
  have h := G.dist_le w
  rw [← hp] at h
  change p.length ≤ ((p.take i.val).append (q.append (p.drop j.val))).length at h
  simp only [Walk.length_append,Walk.take_length,Walk.drop_length] at h
  rw [Nat.min_eq_left (by have := i.isLt; omega)] at h
  have := j.isLt
  omega

private theorem matching_path_bound {M : Family V} (hM : MaxMatching (edges G) M)
    {u v : V} {p : G.Walk u v} (hp : p.length=G.dist u v) :
    p.length ≤ 3*M.card := by
  classical
  let I := Fin (p.length+1)
  let z (i : I) := p.getVert i.val
  let D := M.biUnion id
  let On := (univ : Finset I).filter fun i => z i∈D
  let Off := (univ : Finset I).filter fun i => z i∉D ∧ 0 < i.val
  have zInj : Function.Injective z := by
    intro i j h
    let a : G.Walk (z i) (z j) := Walk.nil.copy rfl h
    let b : G.Walk (z j) (z i) := Walk.nil.copy rfl h.symm
    have h₁ := geodesic_index_gap G hp i j a
    have h₂ := geodesic_index_gap G hp j i b
    simp [a,b] at h₁ h₂
    exact Fin.ext (by omega)
  have OnSmall : On.card≤D.card := by
    let f (i : On) : D := ⟨z i.val,(mem_filter.mp i.2).2⟩
    have e : Function.Injective f := fun _ _ h => Subtype.ext (zInj (congrArg Subtype.val h))
    simpa using Fintype.card_le_of_injective f e
  have DSmall : D.card≤2*M.card := by
    calc D.card ≤ ∑ e∈M,(id e).card := card_biUnion_le
      _ = ∑ _e∈M,2 := sum_congr rfl fun e he => pair_card G (hM.1 he)
      _ = 2*M.card := by simp [Nat.mul_comm]
  let prev (i : Off) : I := ⟨i.val.val-1, by have := i.val.isLt; omega⟩
  have cover {a b : V} (h : G.Adj a b) : a∈D ∨ b∈D := by
    have he : ({a,b}:Finset V)∈edges G := (edge_iff G _).mpr ⟨a,b,h,rfl⟩
    obtain ⟨e,hm,hit⟩ := hM.2.2 _ he
    obtain ⟨x,hx,hxe⟩ := not_disjoint_iff.mp hit
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Or.inl (mem_biUnion.mpr ⟨e,hm,hxe⟩)
    · exact Or.inr (mem_biUnion.mpr ⟨e,hm,hxe⟩)
  have next (i : Off) : (prev i).val+1=i.val.val := by
    have h := (mem_filter.mp i.2).2.2
    change i.val.val-1+1=i.val.val
    omega
  have prevOn (i : Off) : z (prev i)∈D := by
    have hh := i.val.isLt
    have hs : (prev i).val < p.length := by have := next i; omega
    have ad := p.adj_getVert_succ hs
    rw [next i] at ad
    exact (cover ad).resolve_right (mem_filter.mp i.2).2.1
  have select (i : Off) : ∃ e∈M,z (prev i)∈e := by
    simpa [D] using (mem_biUnion.mp (prevOn i))
  choose f mf hf using select
  let q (i : Off) : M := ⟨f i,mf i⟩
  have same_pair {e : Finset V} (he : e∈edges G) {a b : V} (ha : a∈e) (hb : b∈e) :
      a=b ∨ G.Adj a b := by
    obtain ⟨x,y,h,rfl⟩ := (edge_iff G e).mp he
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact Or.inl (ha.trans hb.symm)
    · exact Or.inr (ha.symm ▸ hb.symm ▸ h)
    · exact Or.inr (ha.symm ▸ hb.symm ▸ h.symm)
    · exact Or.inl (ha.trans hb.symm)
  have qinj : Function.Injective q := by
    intro i j h
    have e : f i=f j := congrArg Subtype.val h
    have hx : z (prev j)∈f i := e.symm ▸ hf j
    rcases same_pair (hM.1 (mf i)) (hf i) hx with he|ha
    · have hpv := congrArg Fin.val (zInj he)
      have := next i
      have := next j
      exact Subtype.ext (Fin.ext (by omega))
    · let a : G.Walk (z (prev i)) (z (prev j)) := .cons ha .nil
      let b : G.Walk (z (prev j)) (z (prev i)) := .cons ha.symm .nil
      have g₁ := geodesic_index_gap G hp (prev i) (prev j) a
      have g₂ := geodesic_index_gap G hp (prev j) (prev i) b
      simp only [a,b,Walk.length_cons,Walk.length_nil,zero_add] at g₁ g₂
      have neq : (prev i).val ≠ (prev j).val := by
        intro he
        exact ha.ne (congrArg z (Fin.ext he))
      have near : (prev i).val=(prev j).val+1 ∨ (prev j).val=(prev i).val+1 := by omega
      rcases near with l|l
      · have ep : prev i=j.val := Fin.ext (l.trans (next j))
        exact ((mem_filter.mp j.2).2.1 (ep ▸ prevOn i)).elim
      · have ep : prev j=i.val := Fin.ext (l.trans (next i))
        exact ((mem_filter.mp i.2).2.1 (ep ▸ prevOn j)).elim
  have OffSmall : Off.card≤M.card := by
    simpa using Fintype.card_le_of_injective q qinj
  let zero : I := ⟨0,by omega⟩
  have all : (univ.erase zero) ⊆ On∪Off := by
    intro i hi
    have neq : i.val ≠ 0 := fun h => (mem_erase.mp hi).1 (Fin.ext h)
    by_cases h : z i∈D
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,h⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,h,by omega⟩))
  have ll := card_le_card all
  have rr := card_union_le On Off
  have ee : (univ.erase zero).card=p.length := by
    rw [card_erase_of_mem (mem_univ _)]
    simp [I]
  rw [ee] at ll
  omega

/-- Row 918: a geodesic pays at most three positions per matching edge. -/
theorem normalized_918 (hc : G.Connected) :
    G.diam ≤ 3*minMaxMatch G := by
  classical
  let : Nonempty V := hc.nonempty
  have hn : ∀ e∈edges G, e.Nonempty := by
    intro e he
    obtain ⟨x,_,_,rfl⟩ := (edge_iff G _).mp he
    exact insert_nonempty x _
  obtain ⟨M,_,hm⟩ := extend (edges G) ∅ hn (empty_subset _) (by simp [Matching])
  let A := {n | ∃ M : Family V, MaxMatching (edges G) M ∧ M.card=n}
  obtain ⟨M,hM,he⟩ := Nat.sInf_mem (s:=A) ⟨_,M,hm,rfl⟩
  obtain ⟨u,v,hh⟩ := G.exists_dist_eq_diam
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist u v
  have h := matching_path_bound G hM hp
  change M.card=minMaxMatch G at he
  rwa [hp,hh,he] at h

#print axioms normalized_918

private theorem monotone_walk {n : ℕ} {u v : Fin n} (p : (pathGraph n).Walk u v) :
    v.val≤u.val+p.length := by
  induction p with
  | nil => simp
  | @cons a b c e w ih =>
    obtain h|h := pathGraph_adj.mp e <;> simp only [Walk.length_cons] <;> omega

noncomputable local instance pathGraphAdjDecidable (n : ℕ) :
    DecidableRel (pathGraph n).Adj := Classical.decRel _

/-- All paths with 3k+1 vertices attain the sharp factor three. -/
theorem diam_matching_sharp (k : ℕ) :
    (pathGraph (3*k+1)).diam=3*k ∧ minMaxMatch (pathGraph (3*k+1))=k := by
  let T := pathGraph (3*k+1)
  let a : Fin (3*k+1) := ⟨0,by omega⟩
  let b : Fin (3*k+1) := ⟨3*k,by omega⟩
  let : Nonempty (Fin (3*k+1)) := ⟨a⟩
  have hc : T.Connected := pathGraph_connected (3*k)
  have he : T.dist a b≤T.diam := T.dist_le_diam (T.connected_iff_ediam_ne_top.mp hc)
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist a b
  have hl := monotone_walk p
  change 3*k≤0+p.length at hl
  have diamLower : 3*k≤T.diam := by omega
  let L (i : Fin k) : Fin (3*k+1) := ⟨3*i.val+1,by have := i.isLt; omega⟩
  let R (i : Fin k) : Fin (3*k+1) := ⟨3*i.val+2,by have := i.isLt; omega⟩
  let E (i : Fin k) : Finset (Fin (3*k+1)) := {L i,R i}
  let M := (univ : Finset (Fin k)).image E
  have adjE (i : Fin k) : T.Adj (L i) (R i) := pathGraph_adj.mpr (Or.inl rfl)
  have E_disjoint {i j : Fin k} (hn : i≠j) : Disjoint (E i) (E j) := by
    apply Finset.disjoint_left.mpr
    intro w h₁ h₂
    simp only [E,mem_insert,mem_singleton] at h₁ h₂
    rcases h₁ with e₁|e₁ <;> rcases h₂ with e₂|e₂ <;>
      have h := congrArg Fin.val (e₁.symm.trans e₂)
    all_goals
      change (_ : ℕ)=_ at h
      first
      | change 3*i.val+1=3*j.val+1 at h; exact hn (Fin.ext (by omega))
      | change 3*i.val+1=3*j.val+2 at h; omega
      | change 3*i.val+2=3*j.val+1 at h; omega
      | change 3*i.val+2=3*j.val+2 at h; exact hn (Fin.ext (by omega))
  have cardM : M.card=k := by
    have inj : Function.Injective E := by
      intro i j h
      by_contra hn
      have hh := E_disjoint hn
      have hL : L i∈E i := mem_insert_self ..
      exact Finset.disjoint_left.mp hh hL (h ▸ hL)
    change ((univ : Finset (Fin k)).image E).card = k
    rw [card_image_of_injective _ inj]
    simp
  have fwd {x y : Fin (3*k+1)} (hxy : x.val+1=y.val) :
      ∃ s∈M, ¬Disjoint ({x,y}:Finset (Fin (3*k+1))) s := by
    let j : Fin k := ⟨x.val/3,by have := y.isLt; omega⟩
    refine ⟨E j,mem_image_of_mem E (mem_univ _),?_⟩
    have jl : (L j).val=3*(x.val/3)+1 := rfl
    have jr : (R j).val=3*(x.val/3)+2 := rfl
    rcases (show x.val%3=0 ∨ x.val%3=1 ∨ x.val%3=2 by omega) with h|h|h
    · have eq : y=L j := Fin.ext (by omega)
      exact not_disjoint_iff.mpr ⟨y,mem_insert_of_mem (mem_singleton_self _),
        (show y∈E j by rw [eq]; exact mem_insert_self ..)⟩
    · have eq : x=L j := Fin.ext (by omega)
      exact not_disjoint_iff.mpr ⟨x,mem_insert_self ..,by rw [eq]; exact mem_insert_self ..⟩
    · have eq : x=R j := Fin.ext (by omega)
      exact not_disjoint_iff.mpr ⟨x,mem_insert_self ..,by rw [eq]; exact mem_insert_of_mem (mem_singleton_self _)⟩
  have hM : MaxMatching (edges T) M := by
    refine ⟨?_,?_,?_⟩
    · intro e he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact (edge_iff T _).mpr ⟨_,_,adjE i,rfl⟩
    · intro e he r hr hne
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      obtain ⟨j,_,rfl⟩ := mem_image.mp hr
      exact E_disjoint (fun h => hne (congrArg E h))
    · intro e he
      obtain ⟨x,y,ed,rfl⟩ := (edge_iff T _).mp he
      rcases pathGraph_adj.mp ed with h|h
      · exact fwd h
      · rw [pair_comm]
        exact fwd h
  have mm : minMaxMatch T≤k := Nat.sInf_le (s:={n | ∃ M : Family (Fin (3*k+1)),
    MaxMatching (edges T) M ∧ M.card=n}) ⟨M,hM,cardM⟩
  have dd := normalized_918 T hc
  change T.diam=3*k ∧ minMaxMatch T=k
  omega

#print axioms diam_matching_sharp

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
private theorem geodesic_split {u v : V} (hc : G.Connected) {p : G.Walk u v}
    (hp : p.length=G.dist u v) (i : ℕ) (hi : i≤p.length) :
    G.dist u (p.getVert i)=i ∧ G.dist (p.getVert i) v=p.length-i := by
  have ha := G.dist_le (p.take i)
  have hb := G.dist_le (p.drop i)
  rw [Walk.take_length,Nat.min_eq_left hi] at ha
  rw [Walk.drop_length] at hb
  have hh := hc.dist_triangle (u:=u) (v:=p.getVert i) (w:=v)
  omega

omit [DecidableRel G.Adj] in
/-- The midpoint of a diametral path in a tree has the classical center
bound. If neither endpoint-to-vertex path met it, concatenate and shorten
them to obtain a different diametral path avoiding the midpoint. -/
theorem midpoint_bound (ht : G.IsTree) :
    ∃ c : V, ∀ w, G.dist c w≤(G.diam+1)/2 := by
  let : Nonempty V := ht.connected.nonempty
  obtain ⟨a,b,dab⟩ := G.exists_dist_eq_diam
  obtain ⟨p,hp,plen⟩ := (ht.connected a b).exists_path_of_dist
  let i := p.length/2
  let c := p.getVert i
  have dlen : p.length=G.diam := plen.trans dab
  refine ⟨c,?_⟩
  have ⟨aC,cB⟩ := geodesic_split G ht.connected plen i (by dsimp [i]; omega)
  have bC : G.dist b c=p.length-i := by rw [dist_comm]; exact cB
  have midpoint_min : p.length/2 ≤ G.dist a c ∧ p.length/2≤G.dist b c := by
    constructor
    · exact aC.ge
    · rw [bC]; dsimp [i]; omega
  have radius_from {u w : V} {q : G.Walk u w}
      (hq : q.length=G.dist u w) (hm : c∈q.support) (hl : p.length/2≤G.dist u c) :
      G.dist c w≤(G.diam+1)/2 := by
    obtain ⟨j,hj,hjl⟩ := Walk.mem_support_iff_exists_getVert.mp hm
    have ⟨he,hf⟩ := geodesic_split G ht.connected hq j hjl
    rw [hj] at he hf
    have hw : G.dist u w≤G.diam := G.dist_le_diam (G.connected_iff_ediam_ne_top.mp ht.connected)
    omega
  intro w
  obtain ⟨q,hq,hql⟩ := (ht.connected a w).exists_path_of_dist
  obtain ⟨r,hr,hrl⟩ := (ht.connected b w).exists_path_of_dist
  by_cases he : c∈q.support
  · exact radius_from hql he midpoint_min.1
  by_cases hf : c∈r.support
  · exact radius_from hrl hf midpoint_min.2
  let s := q.append r.reverse
  have hPath : (⟨p,hp⟩ : G.Path a b) = s.toPath := (ht.isAcyclic.subsingleton_path a b).elim _ _
  have hs : p = (s.toPath : G.Walk a b) := congrArg Subtype.val hPath
  have hm : c∈(s.toPath : G.Walk a b).support := hs ▸ p.getVert_mem_support i
  have hm' := s.support_toPath_subset_support hm
  rcases (Walk.mem_support_append_iff q r.reverse).mp hm' with h|h
  · exact (he h).elim
  · exact (hf (by simpa using h)).elim

private theorem matching_spanning_tree (hc : G.Connected) {M : Family V}
    (hM : MaxMatching (edges G) M) :
    ∃ T : SimpleGraph V, T≤G ∧ T.IsTree ∧
      ∀ [DecidableRel T.Adj], MaxMatching (edges T) M := by
  classical
  let H : SimpleGraph V := {
    Adj := fun x y => x≠y ∧ ({x,y}:Finset V)∈M
    symm := ⟨by
      intro x y h
      refine ⟨h.1.symm,?_⟩
      rw [pair_comm]
      exact h.2⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have leG : H≤G := by
    intro x y h
    obtain ⟨a,b,e,eq⟩ := (edge_iff G _).mp (hM.1 h.2)
    have hxa : x∈({a,b}:Finset V) := eq ▸ mem_insert_self ..
    have hyb : y∈({a,b}:Finset V) := eq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert,mem_singleton] at hxa hyb
    rcases hxa with xx|xx <;> rcases hyb with yy|yy
    · exact (h.1 (xx.trans yy.symm)).elim
    · rwa [xx,yy]
    · rw [xx,yy]
      exact e.symm
    · exact (h.1 (xx.trans yy.symm)).elim
  have unique_nb {x y z : V} (hy : H.Adj x y) (hz : H.Adj x z) : y=z := by
    by_contra hn
    have hs : ({x,y}:Finset V)≠{x,z} := by
      intro eq
      have m : y∈({x,z}:Finset V) := eq ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.mp m with h2|h2
      · exact hy.1 h2.symm
      · exact hn (mem_singleton.mp h2)
    have h := hM.2.1 _ hy.2 _ hz.2 hs
    exact Finset.disjoint_left.mp h (mem_insert_self ..) (mem_insert_self ..)
  have acyc : H.IsAcyclic := by
    apply isAcyclic_iff_forall_adj_isBridge.mpr
    intro x y adj
    apply isBridge_iff.mpr
    rintro ⟨w⟩
    cases w with
    | nil => exact adj.ne rfl
    | @cons _ z _ ew _ =>
      obtain ⟨hh,hno⟩ := deleteEdges_adj.mp ew
      have ez := unique_nb hh adj
      subst z
      exact hno (Set.mem_singleton _)
  obtain ⟨T,ht,hg,tree⟩ := hc.exists_isTree_le_of_le_of_isAcyclic leG acyc
  refine ⟨T,hg,tree,?_⟩
  intro inst
  have sm : M⊆edges T := by
    intro e he
    obtain ⟨x,y,h,rfl⟩ := (edge_iff G _).mp (hM.1 he)
    exact (edge_iff T _).mpr ⟨x,y,ht ⟨h.ne,he⟩,rfl⟩
  have subT : edges T⊆edges G := by
    intro e he
    obtain ⟨x,y,h,rfl⟩ := (edge_iff T _).mp he
    exact (edge_iff G _).mpr ⟨x,y,hg h,rfl⟩
  exact ⟨sm,hM.2.1,fun e he => hM.2.2 e (subT he)⟩

/-- Row 1171 in integer form. Choose a spanning tree keeping a smallest
maximal matching. Its midpoint bounds the original graph radius too. -/
theorem normalized_1171 (hc : G.Connected) :
    G.radius ≤ (((3*minMaxMatch G+1)/2 : ℕ) : ℕ∞) := by
  classical
  have hn : ∀ e∈edges G, e.Nonempty := by
    intro e he
    obtain ⟨x,_,_,rfl⟩ := (edge_iff G _).mp he
    exact insert_nonempty x _
  obtain ⟨M,_,hm⟩ := extend (edges G) ∅ hn (empty_subset _) (by simp [Matching])
  let A := {n | ∃ M : Family V, MaxMatching (edges G) M ∧ M.card=n}
  obtain ⟨M,hM,he⟩ := Nat.sInf_mem (s:=A) ⟨_,M,hm,rfl⟩
  change M.card=minMaxMatch G at he
  obtain ⟨T,hTG,hT,keep⟩ := matching_spanning_tree G hc hM
  have mm : minMaxMatch T≤M.card := Nat.sInf_le (s:={n | ∃ N : Family V,
    MaxMatching (edges T) N ∧ N.card=n}) ⟨M,keep,rfl⟩
  have td := normalized_918 T hT.connected
  obtain ⟨c,hcT⟩ := midpoint_bound T hT
  apply (G.radius_le_eccent (u:=c)).trans
  unfold SimpleGraph.eccent
  apply iSup_le
  intro w
  have h := edist_anti (u:=c) (v:=w) hTG
  rw [← (hT.connected c w).coe_dist_eq_edist] at h
  apply h.trans
  have bd : T.dist c w≤(3*minMaxMatch G+1)/2 := by
    have := hcT w
    omega
  exact_mod_cast bd

#print axioms midpoint_bound
#print axioms matching_spanning_tree
#print axioms normalized_1171

theorem radius_matching_sharp (k : ℕ) :
    (pathGraph (3*k+1)).radius = (((3*k+1)/2 : ℕ) : ℕ∞) := by
  let T := pathGraph (3*k+1)
  let : Nonempty (Fin (3*k+1)) := ⟨0⟩
  have hc : T.Connected := pathGraph_connected (3*k)
  have ⟨hd,hm⟩ := diam_matching_sharp k
  change T.diam=3*k at hd
  change minMaxMatch T=k at hm
  have upper := normalized_1171 T hc
  rw [hm] at upper
  change T.radius = _
  apply le_antisymm upper
  let r := T.radius.toNat
  have hr : (r:ℕ∞)=T.radius := ENat.natCast_toNat ((T.radius_ne_top_iff).mpr hc)
  have hD : ((T.diam:ℕ):ℕ∞)=T.ediam :=
    ENat.natCast_toNat ((T.connected_iff_ediam_ne_top).mp hc)
  have asN : T.diam≤2*r := by
    have H := T.ediam_le_two_mul_radius
    rw [← hD,← hr] at H
    exact_mod_cast H
  have H : (3*k+1)/2≤r := by omega
  rw [← hr]
  exact_mod_cast H

#print axioms radius_matching_sharp

noncomputable def maxMatch : ℕ := by
  classical
  exact ((edges G).powerset.filter Matching).sup Finset.card

private theorem matching_le_max {M : Family V} (hs : M⊆edges G) (hm : Matching M) :
    M.card ≤ maxMatch G := by
  classical
  exact le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hs,hm⟩)

private theorem geodesic_alternate_edges {H : SimpleGraph V} (hle : H≤G)
    {u v : V} {p : H.Walk u v} (hp : p.length=H.dist u v) :
    (p.length+1)/2≤maxMatch G := by
  classical
  let k := (p.length+1)/2
  let I := Fin (p.length+1)
  let z (i : I) := p.getVert i.val
  have inj : Function.Injective z := by
    intro i j h
    let a : H.Walk (z i) (z j) := Walk.nil.copy rfl h
    let b : H.Walk (z j) (z i) := Walk.nil.copy rfl h.symm
    have th₁ := geodesic_index_gap H hp i j a
    have th₂ := geodesic_index_gap H hp j i b
    simp [a,b] at th₁ th₂
    exact Fin.ext (by omega)
  let a (j : Fin k) : I := ⟨2*j.val,by have := j.isLt; dsimp [k] at *; omega⟩
  let b (j : Fin k) : I := ⟨2*j.val+1,by have := j.isLt; dsimp [k] at *; omega⟩
  let A (j : Fin k) : Finset V := {z (a j),z (b j)}
  let M := (univ : Finset (Fin k)).image A
  have allowed (j : Fin k) : A j∈edges G := by
    have h : (a j).val < p.length := by have := (b j).isLt; change 2*j.val+1 < p.length+1 at this; dsimp [a]; omega
    exact (edge_iff G _).mpr ⟨_,_,hle (p.adj_getVert_succ h),rfl⟩
  have disjoint {i j : Fin k} (hn : i≠j) : Disjoint (A i) (A j) := by
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    simp only [A,mem_insert,mem_singleton] at h₁ h₂
    rcases h₁ with e₁|e₁ <;> rcases h₂ with e₂|e₂ <;>
      have h := congrArg Fin.val (inj (e₁.symm.trans e₂))
    all_goals
      first
      | change 2*i.val=2*j.val at h; exact hn (Fin.ext (by omega))
      | change 2*i.val=2*j.val+1 at h; omega
      | change 2*i.val+1=2*j.val at h; omega
      | change 2*i.val+1=2*j.val+1 at h; exact hn (Fin.ext (by omega))
  have cardM : M.card=k := by
    have hh : Function.Injective A := by
      intro i j eq
      by_contra hn
      have hh := disjoint hn
      have ha : z (a i)∈A i := mem_insert_self ..
      exact Finset.disjoint_left.mp hh ha (eq ▸ ha)
    change ((univ : Finset (Fin k)).image A).card = k
    rw [card_image_of_injective _ hh]
    simp
  have edgesM : M⊆edges G := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact allowed i
  have matchM : Matching M := by
    intro e he f hf ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    exact disjoint (fun h => ne (congrArg A h))
  have ll := matching_le_max G edgesM matchM
  rwa [cardM] at ll

/-- Row 263: the radius is at most the ordinary maximum matching number.
A diameter path in a spanning tree supplies the needed matching. -/
theorem normalized_263 (hc : G.Connected) :
    G.radius ≤ (maxMatch G : ℕ∞) := by
  classical
  let : Nonempty V := hc.nonempty
  obtain ⟨T,leG,hT⟩ := hc.exists_isTree_le
  obtain ⟨u,v,dd⟩ := T.exists_dist_eq_diam
  obtain ⟨p,hp⟩ := hT.connected.exists_walk_length_eq_dist u v
  have mm := geodesic_alternate_edges G leG hp
  rw [hp,dd] at mm
  obtain ⟨c,hcT⟩ := midpoint_bound T hT
  apply (G.radius_le_eccent (u:=c)).trans
  unfold SimpleGraph.eccent
  apply iSup_le
  intro w
  have hh := edist_anti (u:=c) (v:=w) leG
  rw [← (hT.connected c w).coe_dist_eq_edist] at hh
  apply hh.trans
  exact_mod_cast (hcT w).trans mm

#print axioms normalized_263
end MatchingTotal
