import Mathlib.Combinatorics.SimpleGraph.Acyclic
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
end MatchingTotal
