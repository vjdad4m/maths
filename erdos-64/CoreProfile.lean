import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Tactic.Linarith

/-!
# Cubic components of a minimal graph of minimum degree three

We use the proper subgraph condition of Carr, arXiv:2605.22844, Lemma 0.1.
The component and density argument below does not assume that the whole graph is cubic.
-/
namespace Erdos64.Core
open Finset SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def cubic := univ.filter (fun v => G.degree v = 3)
def high := univ \ cubic G
def hits (x : V) (s : Finset V) := #(G.neighborFinset x ∩ s)
def mass (s : Finset V) := ∑ x ∈ s, hits G x s

omit [DecidableEq V] in
theorem mem_cubic (x : V) : x ∈ cubic G ↔ G.degree x = 3 := by simp [cubic]

theorem hit_formula (x : V) (s : Finset V) :
    hits G x s = ∑ y ∈ s, if G.Adj x y then 1 else 0 := by
  rw [hits,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  congr 1
  ext y
  simp [and_comm]

theorem hit_mono (x : V) {s t : Finset V} (h : s ⊆ t) : hits G x s ≤ hits G x t :=
  card_le_card (inter_subset_inter (Subset.refl _) h)

theorem flip_sum (s t : Finset V) :
    ∑ x ∈ s, hits G x t = ∑ y ∈ t, hits G y s := by
  simp_rw [hit_formula]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  simp only [G.adj_comm]

theorem increase {s : Finset V} {x y : V} (hx : x ∈ s) (hy : y ∉ s) (e : G.Adj x y) :
    mass G s + 2 ≤ mass G (insert y s) := by
  have h : 0 < hits G y s :=
    card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,hx⟩⟩
  have hh : hits G y s ≤ hits G y (insert y s) := hit_mono G y (subset_insert _ _)
  rw [mass,mass,sum_insert hy,flip_sum G s (insert y s),sum_insert hy]
  omega

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
def Joined (s : Finset V) := ∀ x ∈ s, ∀ y ∈ s, ∃ p : G.Walk x y, p.IsPath ∧
    ∀ v ∈ p.support, v ∈ s

omit [DecidableRel G.Adj] [Fintype V] in
theorem extend {s : Finset V} {x y : V} (h : Joined G s)
    (hx : x ∈ s) (hy : y ∉ s) (e : G.Adj x y) : Joined G (insert y s) := by
  have fromY (u) (hu : u ∈ s) :
      ∃ p : G.Walk y u, p.IsPath ∧ ∀ v ∈ p.support, v ∈ insert y s := by
    obtain ⟨p,hp,hs⟩ := h x hx u hu
    refine ⟨Walk.cons e.symm p,(Walk.cons_isPath_iff _ _).mpr ⟨hp,fun f => hy (hs _ f)⟩,?_⟩
    intro v hv
    rw [Walk.support_cons,List.mem_cons] at hv
    exact mem_insert.mpr (hv.imp_right (hs _))
  intro a ha b hb
  rcases mem_insert.mp ha with rfl | ha0
  · rcases mem_insert.mp hb with rfl | hb
    · exact ⟨.nil,Walk.IsPath.nil,by simp⟩
    exact fromY _ hb
  rcases mem_insert.mp hb with rfl | hb
  · obtain ⟨p,hp,hs⟩ := fromY a ha0
    refine ⟨p.reverse,hp.reverse,?_⟩
    simpa only [Walk.support_reverse,List.mem_reverse] using hs
  obtain ⟨p,hp,hs⟩ := h a ha0 b hb
  exact ⟨p,hp,fun z hz => mem_insert_of_mem (hs _ hz)⟩

/-- Minimum degree three and no proper nonempty subgraph of minimum degree three.
An ambient subgraph on the same type is restricted to the retained vertices. -/
structure Critical : Prop where
  floor : ∀ x, 3 ≤ G.degree x
  minimal : ∀ (s : Finset V) (F : SimpleGraph V) [DecidableRel F.Adj],
    F ≤ G → s.Nonempty → (∀ x ∈ s, 3 ≤ hits F x s) → s = univ ∧ F = G

def Closed (s : Finset V) :=
  ∀ x ∈ s, ∀ y ∈ cubic G, G.Adj x y → y ∈ s

variable {G}

theorem independent (h : Critical G) {u v : V} (hu : u ∈ high G) (hv : v ∈ high G) :
    ¬G.Adj u v := by
  classical
  intro e
  have h1 : G.degree u ≠ 3 := fun a => (mem_sdiff.mp hu).2 ((mem_cubic G u).mpr a)
  have h2 : G.degree v ≠ 3 := fun a => (mem_sdiff.mp hv).2 ((mem_cubic G v).mpr a)
  let F := G.deleteEdges {s(u,v)}
  have hmin (x : V) (_ : x ∈ univ) : 3 ≤ hits F x univ := by
    rw [hits,inter_univ]
    have hsub : G.neighborFinset x ⊆ insert (if x=u then v else u) (F.neighborFinset x) := by
      intro y hy
      rw [mem_insert,F.mem_neighborFinset,deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff]
      by_cases hxy : x = u ∧ y = v ∨ x = v ∧ y = u
      · rcases hxy with ⟨hh,rfl⟩ | ⟨hh,rfl⟩
        · simp [hh]
        · simp [hh,e.ne.symm]
      · exact Or.inr ⟨(G.mem_neighborFinset _ _).mp hy,hxy⟩
    have hh := (card_le_card hsub).trans (card_insert_le _ _)
    rw [G.card_neighborFinset_eq_degree] at hh
    have hf := h.floor x
    by_cases he : G.degree x = 3
    · have hxu : x ≠ u := by rintro rfl; contradiction
      have hxv : x ≠ v := by rintro rfl; contradiction
      have hx : G.neighborFinset x ⊆ F.neighborFinset x := by
        intro y hy
        rw [F.mem_neighborFinset,deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff]
        exact ⟨(G.mem_neighborFinset _ _).mp hy,by simp [hxu,hxv]⟩
      simpa only [G.card_neighborFinset_eq_degree,he] using card_le_card hx
    omega
  have eq := (h.minimal _ F (G.deleteEdges_le _) ⟨u,mem_univ _⟩ hmin).2
  have hn : ¬ F.Adj u v := by simp [F]
  exact hn (eq.symm ▸ e : F.Adj u v)

theorem loss (h : Critical G) {s : Finset V} (hn : s.Nonempty) (hp : s ≠ univ) :
    ∃ v ∉ s, G.degree v ≤ hits G v s + 2 := by
  by_contra! bad
  have hh : (univ \ s).Nonempty := by
    apply sdiff_nonempty.mpr
    exact fun he => hp (Subset.antisymm (subset_univ _) he)
  have low (x) (hx : x ∈ univ \ s) : 3 ≤ hits G x (univ \ s) := by
    have hh' := bad x (mem_sdiff.mp hx).2
    have he : G.neighborFinset x ∩ (univ \ s) = G.neighborFinset x \ s := by
      ext; simp
    rw [hits,he]
    unfold hits at hh'
    have hh'' := card_sdiff_add_card_inter (G.neighborFinset x) s
    rw [G.card_neighborFinset_eq_degree] at hh''
    omega
  have eq := (h.minimal _ G le_rfl hh low).1
  obtain ⟨x,hx⟩ := hn
  exact (mem_sdiff.mp (eq.symm ▸ mem_univ x : x ∈ univ \ s)).2 hx

/-- Removing a closed group of cubic vertices must take at least all but two
neighbors of some higher-degree vertex with it. -/
theorem exposed (h : Critical G) {s : Finset V} (hn : s.Nonempty) (hp : s ≠ univ)
    (hc : Closed G s) : ∃ v ∈ high G, v ∉ s ∧ G.degree v ≤ hits G v s + 2 ∧
      2 ≤ hits G v s := by
  obtain ⟨v,hv,hd⟩ := loss h hn hp
  have hf := h.floor v
  have hl : 0 < hits G v s := by omega
  obtain ⟨x,hx⟩ := card_pos.mp hl
  have he := mem_inter.mp hx
  have hne : v ∉ cubic G := fun f => hv (hc x he.2 v f ((G.mem_neighborFinset _ _).mp he.1).symm)
  have hm : G.degree v ≠ 3 := mt (mem_cubic G _).mpr hne
  exact ⟨v,mem_sdiff.mpr ⟨mem_univ _,hne⟩,hv,hd,by omega⟩

/-- A cycle through just one vertex outside the cubic set. -/
def Lone (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :=
  ∃ (u : V) (p : G.Walk u u) (v : V), p.IsCycle ∧ p.length ≤ n ∧ v ∈ p.support ∧ 4 ≤ G.degree v ∧
    ∀ x ∈ p.support, x ≠ v → G.degree x = 3

theorem local_cycle (h : Critical G) {s : Finset V} (hn : s.Nonempty)
    (hs : s ⊆ cubic G) (hp : s ≠ univ) (hc : Closed G s) (hj : Joined G s) :
    Lone G (#s+1) := by
  obtain ⟨v,hv,hout,_,hl⟩ := exposed h hn hp hc
  have hf : 4 ≤ G.degree v := by
    have hc' := mt (mem_cubic G v).mpr (mem_sdiff.mp hv).2
    have := h.floor v
    omega
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hl
  obtain ⟨h1,h2⟩ := mem_inter.mp hx
  obtain ⟨h3,h4⟩ := mem_inter.mp hy
  obtain ⟨p,pp,inside⟩ := hj x h2 y h4
  have ax := (G.mem_neighborFinset _ _).mp h1
  have ay := (G.mem_neighborFinset _ _).mp h3
  have use : v ∉ p.support := fun f => hout (inside _ f)
  have hh : (Walk.cons ax p).IsPath := (Walk.cons_isPath_iff _ _).mpr ⟨pp,use⟩
  have ne : s(y,v) ∉ (Walk.cons ax p).edges := by
    rw [Walk.edges_cons,List.mem_cons,Sym2.eq_iff]
    exact fun t => t.elim
      (fun e => e.elim (fun z => ay.ne z.1.symm) (fun z => hxy z.1.symm))
      (fun e => use (p.snd_mem_support_of_mem_edges e))
  have sub : p.support.toFinset ⊆ s := fun z hz => inside _ (List.mem_toFinset.mp hz)
  have bound := card_le_card sub
  rw [List.toFinset_card_of_nodup pp.support_nodup,Walk.length_support] at bound
  refine ⟨y,Walk.cons ay.symm (Walk.cons ax p),v,?_,?_,by simp,hf,?_⟩
  · exact (Walk.cons_isCycle_iff _ _).mpr ⟨hh,ne⟩
  · simp only [Walk.length_reverse,Walk.length_cons]; omega
  intro z hz he
  simp only [Walk.support_reverse,List.mem_reverse,Walk.support_cons,List.mem_cons] at hz
  exact (mem_cubic G _).mp (hs (hz.elim (fun hv => hv.symm ▸ h4)
    (fun hv => inside _ (hv.resolve_left he))))

theorem pair (h : Critical G) {x y : V} (e : G.Adj x y)
    (only : Closed G {x,y}) : ∃ v, G.degree v = 4 ∧ G.Adj v x ∧ G.Adj v y := by
  have small : #({x,y} : Finset V) = 2 := by simp [e.ne]
  have hp : ({x,y} : Finset V) ≠ univ := by
    intro hh
    have := h.floor x
    have h1 := card_le_card (subset_univ (G.neighborFinset x))
    rw [G.card_neighborFinset_eq_degree,← hh] at h1
    omega
  obtain ⟨v,hv,_,hd,hl⟩ := exposed h ⟨x,by simp⟩ hp only
  have hm : G.degree v ≠ 3 := mt (mem_cubic G _).mpr (mem_sdiff.mp hv).2
  have hh := h.floor v
  have he : G.neighborFinset v ∩ {x,y} ⊆ ({x,y} : Finset V) := inter_subset_right
  have hsub := (eq_of_subset_of_card_le he (by rw [small]; exact hl)).symm
  unfold hits at hd
  rw [← hsub,small] at hd
  have both : ({x,y} : Finset V) ⊆ G.neighborFinset v := by
    intro z hz
    rw [hsub] at hz
    exact (mem_inter.mp hz).1
  exact ⟨v,by omega,(G.mem_neighborFinset _ _).mp (both (by simp)),
    (G.mem_neighborFinset _ _).mp (both (by simp))⟩

theorem patch {s : Finset V} (hn : s.Nonempty) (hc : Closed G s) :
    ∃ t ⊆ s, t.Nonempty ∧ Closed G t ∧ Joined G t ∧ 2 * #t ≤ mass G t + 2 := by
  classical
  let F := s.powerset.filter (fun t => t.Nonempty ∧ Joined G t ∧ 2 * #t ≤ mass G t + 2)
  obtain ⟨v,hv⟩ := hn
  have one : ({v} : Finset V) ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hv),
      ⟨v,by simp⟩,?_,by simp⟩
    intro x hx y hy
    rw [mem_singleton] at hx hy
    subst x; subst y
    exact ⟨.nil,Walk.IsPath.nil,by simp⟩
  obtain ⟨t,ht,largest⟩ := exists_max_image F Finset.card ⟨_,one⟩
  obtain ⟨hi,hne,hj,hm⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp hi
  refine ⟨t,sub,hne,?_,hj,hm⟩
  intro x hx y hy e
  by_contra he
  have h1 := hc _ (sub hx) _ hy e
  have h2 := increase G hx he e
  have h3 := card_insert_of_not_mem he
  have h4 : insert y t ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset h1 sub),⟨y,by simp⟩,extend G hj hx he e,by omega⟩
  have hh := largest _ h4
  omega

theorem dense (h : Critical G) {k : ℕ} (no : ¬ Lone G k)
    (proper : cubic G ≠ univ) (s : Finset V) (sub : s ⊆ cubic G) (hc : Closed G s) :
    2*k * #s ≤ k * mass G s + 2 * #s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · obtain ⟨t,ht,hn,cl,hj,weight⟩ := patch ne hc
      have htu : t ≠ univ :=
        fun e => proper (Subset.antisymm (subset_univ _) (e ▸ ht.trans sub))
      have kt : k ≤ #t := by
        by_contra! he
        obtain ⟨u,p,v,hp,hl,hs,hv,hc'⟩ := local_cycle h hn (ht.trans sub) htu cl hj
        exact no ⟨u,p,v,hp,by omega,hs,hv,hc'⟩
      have cls : Closed G (s \ t) := by
        intro x hx y hy e
        obtain ⟨hs,hx'⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨hc _ hs _ hy e,fun hh => hx' (cl y hh x (sub hs) e.symm)⟩
      have hi := ih (s \ t) (sdiff_ssubset ht hn) (sdiff_subset.trans sub) cls
      have bound : mass G (s \ t) + mass G t ≤ mass G s := by
        unfold mass
        conv_rhs => rw [← sum_sdiff ht]
        exact add_le_add (sum_le_sum fun x _ => hit_mono G x sdiff_subset)
          (sum_le_sum fun x _ => hit_mono G x ht)
      rw [← card_sdiff_add_card_eq_card ht]
      linarith [Nat.mul_le_mul_left k bound,Nat.mul_le_mul_left k weight]
    · simp [not_nonempty_iff_eq_empty.mp ne]

theorem balance (h : Critical G) :
    4 * #(high G) + mass G (cubic G) ≤ 3 * #(cubic G) := by
  have hh (x) (hx : x ∈ high G) : 4 ≤ hits G x (cubic G) := by
    have hl : G.neighborFinset x ⊆ cubic G := by
      intro y hy
      by_contra he
      exact independent h hx (show y ∈ high G from mem_sdiff.mpr ⟨mem_univ _,he⟩)
        ((G.mem_neighborFinset _ _).mp hy)
    rw [hits,inter_eq_left.mpr hl,G.card_neighborFinset_eq_degree]
    have := h.floor x
    have : G.degree x ≠ 3 := mt (mem_cubic G x).mpr (mem_sdiff.mp hx).2
    omega
  have low := sum_le_sum (s := high G) (f := fun _ => 4) (g := fun x => hits G x (cubic G)) hh
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm,flip_sum] at low
  refine (Nat.add_le_add_right low _).trans ?_
  rw [mass,← sum_add_distrib]
  have eq (x) (hx : x ∈ cubic G) : hits G x (high G) + hits G x (cubic G) = 3 := by
    have hs : G.neighborFinset x ∩ high G = G.neighborFinset x \ cubic G := by
      ext; simp [high]
    rw [hits,hits,hs,card_sdiff_add_card_inter,G.card_neighborFinset_eq_degree,(mem_cubic G _).mp hx]
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]

/-- In the absence of squares, a closed star has an outside cubic neighbor.
For a high center the intermediate vertex is also cubic by independence. -/
theorem star (h : Critical G)
    (noSquare : ∀ x (p : G.Walk x x), p.IsCycle → p.length ≠ 4)
    (v : V) :
    ∃ x y, G.Adj v x ∧ G.Adj x y ∧ v ≠ y ∧ ¬ G.Adj v y ∧ G.degree y = 3 := by
  let t := insert v (G.neighborFinset v)
  have single (w : V) (ne : w ≠ v) : hits G w (G.neighborFinset v) ≤ 1 := by
    by_contra! big
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp big
    simp only [mem_inter,G.mem_neighborFinset] at ha hb
    let p := Walk.cons ha.1 (Walk.cons ha.2.symm (Walk.cons hb.2 (Walk.cons hb.1.symm .nil)))
    have cyc : p.IsCycle := by
      rw [Walk.cons_isCycle_iff,Walk.isPath_def]
      simp only [Walk.support_cons,Walk.support_nil,List.nodup_cons,List.mem_cons,
        List.not_mem_nil,Walk.edges_cons,Walk.edges_nil,Sym2.eq_iff]
      have h1 := ha.1.ne
      have h2 := ha.2.ne
      have h3 := hb.1.ne
      have h4 := hb.2.ne
      simp [h1,h1.symm,h2,h2.symm,h3,h3.symm,h4,h4.symm,hab,hab.symm,ne,ne.symm]
    exact noSquare w p cyc rfl
  have proper : t ≠ univ := by
    intro ht
    have hp : 0 < #(G.neighborFinset v) := by rw [G.card_neighborFinset_eq_degree]; have := h.floor v; omega
    obtain ⟨w,hw⟩ := card_pos.mp hp
    have hu := single w ((G.mem_neighborFinset _ _).mp hw).ne.symm
    have hh : hits G w t ≤ hits G w (G.neighborFinset v)+1 := by
      unfold t; rw [hit_formula,hit_formula,sum_insert]
      · split <;> omega
      · simp
    rw [ht,hits,inter_univ,G.card_neighborFinset_eq_degree] at hh
    have := h.floor w
    omega
  obtain ⟨y,hy,hl⟩ := loss h (show t.Nonempty from ⟨_,mem_insert_self _ _⟩) proper
  have hn : y ≠ v := fun e => hy (e.symm ▸ mem_insert_self _ _)
  have ha : ¬ G.Adj v y := fun e => hy (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr e))
  have he : hits G y t = hits G y (G.neighborFinset v) := by
    unfold t; rw [hit_formula,hit_formula,sum_insert]
    · rw [if_neg (fun hh => ha hh.symm),zero_add]
    · simp
  rw [he] at hl
  have hy' := single y hn
  have hf := h.floor y
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < hits G y (G.neighborFinset v) by omega)
  simp only [mem_inter,G.mem_neighborFinset] at hx
  exact ⟨x,y,hx.2,hx.1.symm,hn.symm,ha,by omega⟩

/-- A sparse cubic set forces a short simple cycle with exactly one exceptional vertex. -/
theorem dichotomy (h : Critical G) (k : ℕ) :
    4*k*Fintype.card V ≤ (5*k+2)*#(cubic G) ∨ Lone G k := by
  by_cases he : cubic G = univ
  · left
    rw [he,card_univ]
    exact Nat.mul_le_mul_right _ (by omega)
  by_cases no : Lone G k
  · exact Or.inr no
  left
  have hd := dense h no he (cubic G) (Subset.refl _) (fun _ _ _ hy _ => hy)
  have hn : #(high G) + #(cubic G) = Fintype.card V := by
    rw [high,card_sdiff_add_card_eq_card (subset_univ _),card_univ]
  rw [← hn]
  linarith [Nat.mul_le_mul_left k (balance h)]

theorem two_thirds (h : Critical G) : 2*Fintype.card V ≤ 3*#(cubic G) := by
  rcases dichotomy h 2 with he|⟨u,p,v,hp,hl,_⟩
  · omega
  have := hp.three_le_length
  omega

/-- The next bound when mixed triangles and all squares are excluded. -/
theorem four (h : Critical G)
    (noTriangle : ¬ Lone G 3)
    (noSquare : ∀ x (p : G.Walk x x), p.IsCycle → p.length ≠ 4) :
    8*Fintype.card V ≤ 11*#(cubic G) := by
  rcases dichotomy h 4 with he|⟨u,p,v,hp,hl,rest⟩
  · omega
  have := noSquare u p hp
  exact (noTriangle ⟨u,p,v,hp,by omega,rest⟩).elim

end
end Erdos64.Core

#print axioms Erdos64.Core.star
#print axioms Erdos64.Core.exposed
#print axioms Erdos64.Core.pair
#print axioms Erdos64.Core.local_cycle
#print axioms Erdos64.Core.dichotomy
#print axioms Erdos64.Core.two_thirds
#print axioms Erdos64.Core.four
