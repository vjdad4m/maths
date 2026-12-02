import MatchingTotal
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Assign each edge outside a dominating set to a distinct seed.
At degree two, Hall's inequality follows by counting the two possible seeds
per exterior edge and the at most two edges possible for any seed. -/
namespace DegreeTwoMatching
open Finset SimpleGraph MatchingTotal
open scoped Sym2
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def TriangleFree : Prop := ∀ a b c,G.Adj a b → G.Adj a c → ¬G.Adj b c
def ClawFree : Prop := ∀ a x y z,G.Adj a x → G.Adj a y → G.Adj a z →
  x≠y → x≠z → y≠z → G.Adj x y ∨ G.Adj x z ∨ G.Adj y z

def Dominates (D : Finset V) : Prop := ∀ v∉D,∃ d∈D,G.Adj v d
def VertexCover (D : Finset V) : Prop := ∀ x y,G.Adj x y → x∈D ∨ y∈D

omit [DecidableEq V] in
theorem degree_le_two (tri : TriangleFree G) (claw : ClawFree G) :
    ∀ x,G.degree x≤2 := by
  intro x
  by_contra! h
  have C : 2<(G.neighborFinset x).card := by rwa [card_neighborFinset_eq_degree]
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp C
  have ea := (G.mem_neighborFinset x a).mp ha
  have eb := (G.mem_neighborFinset x b).mp hb
  have ec := (G.mem_neighborFinset x c).mp hc
  rcases claw x a b c ea eb ec ab ac bc with e|e|e
  · exact tri x a b ea eb e
  · exact tri x a c ea ec e
  · exact tri x b c eb ec e

theorem edge_iff (e : Finset V) :
    e∈edges G ↔ ∃ x y,G.Adj x y ∧ e={x,y} := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    induction p using Sym2.inductionOn with
    | _ x y => exact ⟨x,y,G.mem_edgeFinset.mp hp,Sym2.toFinset_mk_eq⟩
  · rintro ⟨x,y,e,rfl⟩
    exact mem_image.mpr ⟨s(x,y),G.mem_edgeFinset.mpr e,Sym2.toFinset_mk_eq⟩

theorem edge_card {e : Finset V} (h : e∈edges G) : e.card=2 := by
  obtain ⟨x,y,a,rfl⟩ := (edge_iff G _).mp h
  exact card_pair a.ne

private theorem edge_at {p : Finset V} (hp : p∈edges G) {x : V} (hx : x∈p) :
    ∃ y,G.Adj x y ∧ p={x,y} := by
  obtain ⟨a,b,e,rfl⟩ := (edge_iff G _).mp hp
  rcases mem_insert.mp hx with rfl|hs
  · exact ⟨_,e,rfl⟩
  · obtain rfl := mem_singleton.mp hs
    exact ⟨_,e.symm,by rw [pair_comm]⟩

private theorem outside_edge_neigh_unique (deg : ∀ x,G.degree x≤2)
    {D : Finset V} {p q : Finset V}
    (hp : p∈edges G) (hq : q∈edges G) (pd : Disjoint p D) (qd : Disjoint q D)
    {d x : V} (dm : d∈D) (adj : G.Adj d x) (xp : x∈p) (xq : x∈q) : p=q := by
  obtain ⟨y,e,ep⟩ := edge_at G hp xp
  obtain ⟨z,f,eq⟩ := edge_at G hq xq
  have yd : y≠d := fun he=> Finset.disjoint_left.mp pd (he ▸ (ep.symm ▸ mem_insert_of_mem (mem_singleton_self y))) dm
  have zd : z≠d := fun he=> Finset.disjoint_left.mp qd (he ▸ (eq.symm ▸ mem_insert_of_mem (mem_singleton_self z))) dm
  have n : y=z := by
    by_contra ne
    have H : ({d,y,z}:Finset V)⊆G.neighborFinset x := by
      intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · exact (G.mem_neighborFinset _ _).mpr adj.symm
      · rcases mem_insert.mp hw with rfl|hw
        · exact (G.mem_neighborFinset _ _).mpr e
        · obtain rfl := mem_singleton.mp hw
          exact (G.mem_neighborFinset _ _).mpr f
    have N := card_le_card H
    rw [card_insert_of_notMem (by simp [Ne.symm yd,Ne.symm zd]),card_pair ne,
      card_neighborFinset_eq_degree] at N
    exact (by have z := deg x; omega : False)
  rw [ep,eq,n]

private noncomputable def exterior (D : Finset V) : Family V := by
  classical
  exact (edges G).filter (fun e=>Disjoint e D)

private noncomputable def candidates (D : Finset V) (p : Finset V) : Finset V := by
  classical
  exact D.filter (fun d=> ∃ x∈p,G.Adj d x)

private theorem pair_choices {D : Finset V} (tri : TriangleFree G) (dom : Dominates G D)
    {p : Finset V} (hp : p∈exterior G D) : 2≤(candidates G D p).card := by
  classical
  obtain ⟨he,hdis⟩ := mem_filter.mp hp
  obtain ⟨x,y,e,rfl⟩ := (edge_iff G _).mp he
  obtain ⟨a,ha,ea⟩ := dom x (fun h=> Finset.disjoint_left.mp hdis (mem_insert_self _ _) h)
  obtain ⟨b,hb,eb⟩ := dom y (fun h=> Finset.disjoint_left.mp hdis
    (mem_insert_of_mem (mem_singleton_self _)) h)
  have neb : a≠b := fun eq=>tri a x y ea.symm (eq.symm ▸ eb.symm) e
  have ab : ({a,b}:Finset V)⊆candidates G D {x,y} := by
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact mem_filter.mpr ⟨ha,x,mem_insert_self _ _,ea.symm⟩
    · obtain rfl := mem_singleton.mp hw
      exact mem_filter.mpr ⟨hb,y,mem_insert_of_mem (mem_singleton_self _),eb.symm⟩
  have H := card_le_card ab
  rwa [card_pair neb] at H

private theorem at_most_two {D : Finset V} (deg : ∀ x,G.degree x≤2)
    (d : V) (K : Finset (exterior G D)) :
    (K.filter (fun p=>d∈candidates G D p.val)).card≤2 := by
  classical
  let L := K.filter (fun p=>d∈candidates G D p.val)
  have w (p : L) : ∃ x∈p.val.val,G.Adj d x :=
    (mem_filter.mp (mem_filter.mp p.prop).2).2
  choose x hx ha using w
  let f (p : L) : G.neighborFinset d := ⟨x p,(G.mem_neighborFinset _ _).mpr (ha p)⟩
  have inj : Function.Injective f := by
    intro a b eq
    have r : x a=x b := congrArg Subtype.val eq
    have da : d∈D := (mem_filter.mp (mem_filter.mp a.prop).2).1
    obtain ⟨e,ed⟩ := mem_filter.mp a.val.prop
    obtain ⟨h,hd⟩ := mem_filter.mp b.val.prop
    apply Subtype.ext
    apply Subtype.ext
    exact outside_edge_neigh_unique G deg e h ed hd da (ha a) (hx a) (r.symm ▸ hx b)
  have H := Fintype.card_le_of_injective f inj
  simpa only [Fintype.card_coe,card_neighborFinset_eq_degree] using H.trans (by
    rw [Fintype.card_coe,card_neighborFinset_eq_degree]; exact deg d)

theorem assign_exterior {D : Finset V} (tri : TriangleFree G) (deg : ∀ x,G.degree x≤2)
    (dom : Dominates G D) :
    ∃ f : exterior G D→V, Function.Injective f ∧ ∀ p,f p∈candidates G D p.val := by
  classical
  let C (p : exterior G D) := candidates G D p.val
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' C).mp
  intro K
  let B := K.biUnion C
  let w (a : exterior G D) (b : V) : ℕ := if b∈C a then 1 else 0
  have front (a : exterior G D) (ha : a∈K) : 2≤∑ b∈B,w a b := by
    have E : B.filter (fun b=>b∈C a)=C a := by
      ext b
      exact ⟨fun h=>(mem_filter.mp h).2,
        fun h=>mem_filter.mpr ⟨mem_biUnion.mpr ⟨a,ha,h⟩,h⟩⟩
    dsimp [w]
    rw [←sum_filter,E,←card_eq_sum_ones]
    exact pair_choices G tri dom a.prop
  have back (b : V) : (∑ a∈K,w a b)≤2 := by
    dsimp [w]
    rw [←sum_filter,←card_eq_sum_ones]
    exact at_most_two G deg b K
  have H : K.card*2 ≤ B.card*2 := calc
    _ = ∑ _a∈K,2 := by simp
    _ ≤ ∑ a∈K,∑ b∈B,w a b := sum_le_sum front
    _ = ∑ b∈B,∑ a∈K,w a b := sum_comm
    _ ≤ ∑ _b∈B,2 := sum_le_sum fun b _=>back b
    _ = _ := by simp
  change K.card≤B.card
  omega

theorem maximal_matching_le_dominating {D : Finset V}
    (tri : TriangleFree G) (deg : ∀ x,G.degree x≤2) (dom : Dominates G D) :
    ∃ M : Family V, MaxMatching (edges G) M ∧ M.card≤D.card := by
  classical
  obtain ⟨f,inj,hf⟩ := assign_exterior G tri deg dom
  have opt (d : D) : ∃ x : V,
      (∀ p : exterior G D, f p=d.val → x∈p.val ∧ G.Adj d.val x) ∧
      ((∃ y,G.Adj d.val y) → G.Adj d.val x) := by
    by_cases q : ∃ p,f p=d.val
    · obtain ⟨p,e⟩ := q
      obtain ⟨x,hx,he⟩ := (mem_filter.mp (hf p)).2
      refine ⟨x,?_ ,fun _=>e ▸ he⟩
      intro r hr
      have eq : r=p := inj (hr.trans e.symm)
      subst r
      exact ⟨hx,e ▸ he⟩
    · by_cases s : ∃ y,G.Adj d.val y
      · obtain ⟨x,e⟩ := s
        exact ⟨x,fun p hp=>False.elim (q ⟨p,hp⟩),fun _=>e⟩
      · exact ⟨d.val,fun p hp=>False.elim (q ⟨p,hp⟩),fun h=>False.elim (s h)⟩
  choose x assign good using opt
  let A := (univ : Finset D).filter (fun d=>G.Adj d.val (x d))
  let F : Family V := A.image (fun d=>{d.val,x d})
  have sub : F⊆edges G := by
    intro p hp
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    exact (edge_iff G _).mpr ⟨_,_,(mem_filter.mp hd).2,rfl⟩
  have hit : Hits F (edges G) := by
    intro p hp
    by_cases dis : Disjoint p D
    · let q : exterior G D := ⟨p,mem_filter.mpr ⟨hp,dis⟩⟩
      let d : D := ⟨f q,(mem_filter.mp (hf q)).1⟩
      have a := assign d q rfl
      refine ⟨{d.val,x d},mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,a.2⟩),?_⟩
      intro hd
      exact Finset.disjoint_left.mp hd a.1 (mem_insert_of_mem (mem_singleton_self _))
    · obtain ⟨v,hv,hD⟩ := not_disjoint_iff.mp dis
      obtain ⟨y,e,_⟩ := edge_at G hp hv
      let d : D := ⟨v,hD⟩
      refine ⟨{d.val,x d},mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,good d ⟨y,e⟩⟩),?_⟩
      intro hd
      exact Finset.disjoint_left.mp hd hv (mem_insert_self _ _)
  obtain ⟨M,hm,hc⟩ := matching_of_edge_dom (edges G) F (fun _=>edge_card G) sub hit
  have Fcard : F.card≤D.card := card_image_le.trans (card_le_univ A |>.trans_eq (Fintype.card_coe _))
  exact ⟨M,hm,hc.trans Fcard⟩

theorem edge_count_le_twice_cover {D : Finset V} (deg : ∀ x,G.degree x≤2)
    (cv : VertexCover G D) : G.edgeFinset.card≤2*D.card := by
  classical
  let A := D.biUnion (fun v=>G.incidenceFinset v)
  have sub : G.edgeFinset⊆A := by
    intro p hp
    induction p using Sym2.inductionOn with
    | _ x y =>
      have e := G.mem_edgeFinset.mp hp
      rcases cv x y e with h|h
      · exact mem_biUnion.mpr ⟨x,h,by rw [G.incidenceFinset_eq_filter]; simp [hp,Sym2.mem_iff]⟩
      · exact mem_biUnion.mpr ⟨y,h,by rw [G.incidenceFinset_eq_filter]; simp [hp,Sym2.mem_iff]⟩
  have C : A.card≤D.card*2 := card_biUnion_le_card_mul D (fun v=>G.incidenceFinset v) 2
    (fun x _=>by rw [card_incidenceFinset_eq_degree]; exact deg x)
  exact (card_le_card sub).trans (by simpa [Nat.mul_comm] using C)

#print axioms degree_le_two
#print axioms assign_exterior
#print axioms maximal_matching_le_dominating
#print axioms edge_count_le_twice_cover
end DegreeTwoMatching
