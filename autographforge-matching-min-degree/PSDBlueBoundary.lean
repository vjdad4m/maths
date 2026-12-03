import CographPSD
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.EquivFin

namespace PSDBlueBoundary
open SimpleGraph Finset
open CographPSD (CanForce Trace psdNumber)
open private restr restrict_mono at_least_one_seed from CographPSD
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)

noncomputable def boundary (U : Finset V) (r : V) : Finset V := by
  classical
  exact univ.filter (fun p=>p∉U ∧ ∃ x∈U,(restr G U).Reachable r x ∧ G.Adj p x)

theorem mem_boundary {U : Finset V} {r p : V} :
    p∈boundary G U r ↔ p∉U ∧ ∃ x∈U,(restr G U).Reachable r x ∧ G.Adj p x := by
  classical
  simp [boundary]

/-- At each positive-semidefinite force, the blue boundary of every
surviving white component is no larger than its old component's boundary. -/
theorem boundary_step {U : Finset V} {p t r : V} (force : CanForce G U p t) :
    (boundary G (U.erase t) r).card≤(boundary G U r).card := by
  classical
  let old := boundary G U r
  let new := boundary G (U.erase t) r
  change new.card≤old.card
  have mono := restrict_mono (H:=G) (erase_subset t U)
  have old_of_other {b : V} (bnew : b∈new) (bt : b≠t) : b∈old := by
    obtain ⟨boff,x,hx,reach,bx⟩ := (mem_boundary G).mp bnew
    refine (mem_boundary G).mpr ⟨fun h=>boff (mem_erase.mpr ⟨bt,h⟩),
      x,mem_of_mem_erase hx,reach.mono mono,bx⟩
  by_cases enters : t∈new
  · obtain ⟨_,x,hx,hreach,tx⟩ := (mem_boundary G).mp enters
    have reachT : (restr G U).Reachable r t :=
      (hreach.mono mono).trans
        ((show (restr G U).Adj x t from ⟨mem_of_mem_erase hx,force.2.1,tx.symm⟩).reachable)
    have oldP : p∈old :=
      (mem_boundary G).mpr ⟨force.1,t,force.2.1,reachT,force.2.2.1⟩
    have notNewP : p∉new := by
      intro c
      obtain ⟨_,y,hy,rY,py⟩ := (mem_boundary G).mp c
      have reachY := reachT.symm.trans (rY.mono mono)
      exact (ne_of_mem_erase hy) (force.2.2.2 y (mem_of_mem_erase hy) reachY py)
    have inc : new.erase t⊆old.erase p := by
      intro b hb
      obtain ⟨bt,bnew⟩ := mem_erase.mp hb
      exact mem_erase.mpr ⟨fun e=>notNewP (e ▸ bnew),old_of_other bnew bt⟩
    have le := card_le_card inc
    rw [card_erase_of_mem enters,card_erase_of_mem oldP] at le
    have q := card_pos.mpr ⟨p,oldP⟩
    omega
  · exact card_le_card (fun _ m=>old_of_other m (fun e=>enters (e ▸ m)))

private theorem checked_coloring {U : Finset V} (t : Trace G U) (B : ℕ)
    (bounds : ∀ v∈U,(boundary G U v).card≤B)
    (c : V→Fin (B+1))
    (ok : ∀ a b,a∉U → b∉U → G.Adj a b → c a≠c b) :
    G.Colorable (B+1) := by
  classical
  induction t generalizing c with
  | done =>
    exact ⟨Coloring.mk c (fun e=>ok _ _ (notMem_empty _) (notMem_empty _) e)⟩
  | @step U p z force tail ih =>
    let used := (boundary G U z).image c
    have size : used.card≤B := card_image_le.trans (bounds z force.2.1)
    have le : used.card<(univ : Finset (Fin (B+1))).card := by
      rw [card_univ,Fintype.card_fin]; omega
    obtain ⟨k,_,notUsed⟩ := exists_mem_notMem_of_card_lt_card le
    let next : V→Fin (B+1) := fun v=>if v=z then k else c v
    have no_hit (v : V) (voff : v∉U) (e : G.Adj v z) : c v≠k := by
      intro eq
      have mem : v∈boundary G U z :=
        (mem_boundary G).mpr ⟨voff,z,force.2.1,.rfl,e⟩
      exact notUsed (eq ▸ mem_image_of_mem c mem)
    apply ih (fun v hv=>(boundary_step G force).trans (bounds v (mem_of_mem_erase hv))) next
    intro a b ha hb e
    by_cases az : a=z <;> by_cases bz : b=z
    · exact (e.ne (az.trans bz.symm)).elim
    · subst a
      have old : b∉U := fun h=>hb (mem_erase.mpr ⟨bz,h⟩)
      simpa [next,bz] using (no_hit b old e.symm).symm
    · subst b
      have old : a∉U := fun h=>ha (mem_erase.mpr ⟨az,h⟩)
      simpa [next,az] using no_hit a old e
    · have aold : a∉U := fun h=>ha (mem_erase.mpr ⟨az,h⟩)
      have bold : b∉U := fun h=>hb (mem_erase.mpr ⟨bz,h⟩)
      simpa [next,az,bz] using ok a b aold bold e

private theorem colorable_with_initial_bound {S : Finset V} (t : Trace G (univ\S))
    (B : ℕ) (size : S.card≤B+1) (bound : ∀ v∈univ\S,(boundary G (univ\S) v).card≤B) :
    G.Colorable (B+1) := by
  classical
  let f := Fintype.equivFin S
  let extend : Fin (Fintype.card ↥S) ↪ Fin (B+1) :=
    ⟨Fin.castLE (by simpa only [Fintype.card_coe] using size),
      fun a b e=>Fin.ext (congrArg (fun v : Fin (B+1)=>v.val) e)⟩
  let c (v : V) : Fin (B+1) := if h : v∈S then extend (f ⟨v,h⟩) else 0
  refine checked_coloring G t B bound c ?_
  intro a b ha hb e eq
  have aS : a∈S := not_not.mp (fun h=>ha (mem_sdiff.mpr ⟨mem_univ _,h⟩))
  have bS : b∈S := not_not.mp (fun h=>hb (mem_sdiff.mpr ⟨mem_univ _,h⟩))
  have q : extend (f ⟨a,aS⟩)=extend (f ⟨b,bS⟩) := by simpa [c,aS,bS] using eq
  exact e.ne (congrArg Subtype.val (f.injective (extend.injective q)))

theorem colorable_from_psd {S : Finset V} (t : Trace G (univ\S)) : G.Colorable (S.card+1) := by
  refine colorable_with_initial_bound G t S.card (by omega) ?_
  intro v _
  apply card_le_card
  intro q qm
  exact not_not.mp (fun h=>(mem_boundary G).mp qm |>.1 (mem_sdiff.mpr ⟨mem_univ _,h⟩))

theorem chromatic_bound : G.chromaticNumber≤(↑(psdNumber G+1):ℕ∞) := by
  have ex : {n | ∃ S : Finset V,S.card=n ∧ Trace G (univ\S)}.Nonempty :=
    ⟨_,univ,rfl,by rw [sdiff_self]; exact .done⟩
  obtain ⟨S,sz,t⟩ := Nat.sInf_mem ex
  change S.card=psdNumber G at sz
  rw [←sz]
  exact chromaticNumber_le_iff_colorable.mpr (colorable_from_psd G t)

private theorem clique_free_of_small (h : psdNumber G≤2) : G.CliqueFree 4 := by
  intro K c
  have f := c.isClique.card_le_cliqueNum
  rw [c.card_eq] at f
  have b := G.cliqueNum_le_chromaticNumber.trans (chromatic_bound G)
  have q : G.cliqueNum≤psdNumber G+1 := by exact_mod_cast b
  omega

theorem row5464 (h : psdNumber G≤2) : G.CliqueFree 4 := clique_free_of_small G h

theorem row5456 (h : (↑(3*psdNumber G):ℕ∞)≤2*G.chromaticNumber) : G.CliqueFree 4 := by
  apply clique_free_of_small G
  have a := chromatic_bound G
  have b : 2*G.chromaticNumber≤(↑(2*(psdNumber G+1)):ℕ∞) := by
    rw [Nat.cast_mul,show ((2:ℕ):ℕ∞)=(2:ℕ∞) from rfl,two_mul,two_mul]
    exact add_le_add a a
  have q : 3*psdNumber G≤2*(psdNumber G+1) := by exact_mod_cast h.trans b
  omega

theorem disconnected_chromatic_bound [Nonempty V] (nc : ¬G.Connected) :
    G.chromaticNumber≤(↑(psdNumber G):ℕ∞) := by
  classical
  have ex : {n | ∃ S : Finset V,S.card=n ∧ Trace G (univ\S)}.Nonempty :=
    ⟨_,univ,rfl,by rw [sdiff_self]; exact .done⟩
  obtain ⟨S,sz,t⟩ := Nat.sInf_mem ex
  change S.card=psdNumber G at sz
  obtain ⟨r⟩ := ‹Nonempty V›
  have hr := at_least_one_seed t (G.connectedComponentMk r)
  have size : 1≤S.card := hr.trans (card_le_card (filter_subset _ _))
  have bound (v : V) (_ : v∈univ\S) : (boundary G (univ\S) v).card≤S.card-1 := by
    have d : ∃ w,¬G.Reachable v w := by
      by_contra! h
      exact nc ⟨fun a b=>(h a).symm.trans (h b)⟩
    obtain ⟨w,unreach⟩ := d
    have one := at_least_one_seed t (G.connectedComponentMk w)
    obtain ⟨s,hs⟩ := card_pos.mp (by omega : 0<(S.filter (fun v=>v∈G.connectedComponentMk w)).card)
    have ⟨ss,sw⟩ := mem_filter.mp hs
    have inc : boundary G (univ\S) v⊆S.erase s := by
      intro q qm
      obtain ⟨off,x,_,rx,qx⟩ := (mem_boundary G).mp qm
      have qS : q∈S := not_not.mp (fun n=>off (mem_sdiff.mpr ⟨mem_univ _,n⟩))
      refine mem_erase.mpr ⟨?_,qS⟩
      intro eq
      subst q
      have sub : restr G (univ\S) ≤ G := fun _ _ h=>h.2.2
      have step : G.Reachable v s := (rx.mono sub).trans qx.symm.reachable
      have r : G.Reachable s w := SimpleGraph.ConnectedComponent.eq.mp sw
      exact unreach (step.trans r)
    exact (card_le_card inc).trans (by rw [card_erase_of_mem ss])
  have c := colorable_with_initial_bound G t (S.card-1) (by omega) bound
  rw [show S.card-1+1=S.card by omega,sz] at c
  exact chromaticNumber_le_iff_colorable.mpr c

theorem psd_pos [Nonempty V] : 1≤psdNumber G := by
  classical
  have ex : {n | ∃ S : Finset V,S.card=n ∧ Trace G (univ\S)}.Nonempty :=
    ⟨_,univ,rfl,by rw [sdiff_self]; exact .done⟩
  obtain ⟨S,sz,t⟩ := Nat.sInf_mem ex
  change S.card=psdNumber G at sz
  obtain ⟨r⟩ := ‹Nonempty V›
  exact sz ▸ (at_least_one_seed t (G.connectedComponentMk r)).trans (card_le_card (filter_subset _ _))

theorem row5457 [Nonempty V] (h : (↑(3*psdNumber G):ℕ∞)≤2*G.chromaticNumber) :
    G.Connected ∧ G.CliqueFree 4 := by
  refine ⟨?_,row5456 G h⟩
  by_contra c
  have a := disconnected_chromatic_bound G c
  have b : 2*G.chromaticNumber≤(↑(2*psdNumber G):ℕ∞) := by
    rw [Nat.cast_mul,show ((2:ℕ):ℕ∞)=(2:ℕ∞) from rfl,two_mul,two_mul]
    exact add_le_add a a
  have q : 3*psdNumber G≤2*psdNumber G := by exact_mod_cast h.trans b
  have p := psd_pos G
  omega

section Degrees
variable [DecidableRel G.Adj]

private theorem last_vertex {U W : Finset V} (t : Trace G U)
    (alive : (W∩U).Nonempty) {B : ℕ} (b : ∀ v∈U,(boundary G U v).card≤B) :
    ∃ x∈W,((G.neighborFinset x)∩W).card≤B := by
  classical
  induction t with
  | done => simp at alive
  | @step U p z force tail ih =>
    by_cases still : (W∩U.erase z).Nonempty
    · exact ih still (fun v hv=>(boundary_step G force).trans (b v (mem_of_mem_erase hv)))
    · obtain ⟨x,hx⟩ := alive
      obtain ⟨xw,xu⟩ := mem_inter.mp hx
      have eq : x=z := by
        by_contra h
        exact still ⟨x,mem_inter.mpr ⟨xw,mem_erase.mpr ⟨h,xu⟩⟩⟩
      subst x
      refine ⟨z,xw,?_⟩
      apply le_trans (card_le_card ?_) (b z xu)
      intro y hy
      obtain ⟨near,yw⟩ := mem_inter.mp hy
      have e := (G.mem_neighborFinset _ _).mp near
      have off : y∉U := fun yu=>
        still ⟨y,mem_inter.mpr ⟨yw,mem_erase.mpr ⟨e.ne.symm,yu⟩⟩⟩
      exact (mem_boundary G).mpr ⟨off,z,xu,.rfl,e.symm⟩

/-- Every nonempty induced subgraph has a vertex with at most Z+ neighbors
inside that subgraph; in particular degeneracy is at most Z+. -/
theorem degeneracy_bound {W : Finset V} (hn : W.Nonempty) :
    ∃ x∈W,((G.neighborFinset x)∩W).card≤psdNumber G := by
  classical
  have ex : {n | ∃ S : Finset V,S.card=n ∧ Trace G (univ\S)}.Nonempty :=
    ⟨_,univ,rfl,by rw [sdiff_self]; exact .done⟩
  obtain ⟨S,sz,t⟩ := Nat.sInf_mem ex
  change S.card=psdNumber G at sz
  rw [←sz]
  by_cases alive : (W∩(univ\S)).Nonempty
  · apply last_vertex G t alive
    intro v _
    apply card_le_card
    intro q qm
    exact not_not.mp (fun h=>(mem_boundary G).mp qm |>.1 (mem_sdiff.mpr ⟨mem_univ _,h⟩))
  · obtain ⟨x,hx⟩ := hn
    refine ⟨x,hx,?_⟩
    have sub : W⊆S := by
      intro v hv
      by_contra h
      exact alive ⟨v,mem_inter.mpr ⟨hv,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩⟩
    exact card_le_card (inter_subset_right.trans sub)

theorem row5467 [Nonempty V] (small : psdNumber G≤2) : ¬G.IsRegularOfDegree 3 := by
  intro cubic
  obtain ⟨x,_,hx⟩ := degeneracy_bound G (W:=univ) univ_nonempty
  rw [inter_univ,card_neighborFinset_eq_degree,cubic x] at hx
  omega

theorem row5461 [Nonempty V] (h : (↑(3*psdNumber G):ℕ∞)≤2*G.chromaticNumber) :
    ¬G.IsRegularOfDegree 3 := by
  apply row5467 G
  have a := chromatic_bound G
  have b : 2*G.chromaticNumber≤(↑(2*(psdNumber G+1)):ℕ∞) := by
    rw [Nat.cast_mul,show ((2:ℕ):ℕ∞)=(2:ℕ∞) from rfl,two_mul,two_mul]
    exact add_le_add a a
  have q : 3*psdNumber G≤2*(psdNumber G+1) := by exact_mod_cast h.trans b
  omega

#print axioms degeneracy_bound
#print axioms row5461
#print axioms row5467
end Degrees

#print axioms row5457
#print axioms boundary_step
#print axioms chromatic_bound
#print axioms row5456
#print axioms row5464
end PSDBlueBoundary
