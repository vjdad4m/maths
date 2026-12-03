import CubicMatchingIndependence
import Mathlib.Combinatorics.SimpleGraph.Matching

namespace CubicMatchingIndependence
open Finset SimpleGraph ParitySegments
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

theorem full_half_bipartition (cub : ∀ x,G.degree x=3) (A : Finset V)
    (ind : ∀ x∈A,∀ y∈A,¬G.Adj x y) (half : 2*A.card=Fintype.card V) :
    ∀ x∉A,∀ y∉A,¬G.Adj x y := by
  let B := (univ : Finset V) \ A
  have hB := card_sdiff_add_card_eq_card (subset_univ A)
  rw [card_univ,←half] at hB
  change B.card+A.card=2*A.card at hB
  have eq : cross G B A=3*B.card := by
    rw [cross_symm]
    have h := cross_compl_degree G cub A ind
    change cross G A B=3*A.card at h
    rw [h, show B.card=A.card by omega]
  have sets (x : V) : A.filter (fun y=>G.Adj x y)⊆G.neighborFinset x :=
    fun y hy=>(G.mem_neighborFinset x y).mpr (mem_filter.mp hy).2
  have le (x : V) (_ : x∈B) : (A.filter (fun y=>G.Adj x y)).card≤3 := by
    simpa [card_neighborFinset_eq_degree,cub] using card_le_card (sets x)
  have total : (∑ x∈B,(A.filter (fun y=>G.Adj x y)).card)= ∑ x∈B,(3:ℕ) := by
    simpa [cross,Nat.mul_comm] using eq
  have all := (sum_eq_sum_iff_of_le le).mp total
  intro x hx y hy adj
  have xy := all x (by simp [B,hx])
  have hs := eq_of_subset_of_card_le (sets x) (by rw [xy,card_neighborFinset_eq_degree,cub])
  exact hy (mem_filter.mp (hs.symm ▸ (G.mem_neighborFinset x y).mpr adj)).1

theorem full_neighbors (cub : ∀ x,G.degree x=3) {x : V} {B : Finset V}
    (sz : B.card=3) (dom : ∀ y,G.Adj x y→y∈B) : ∀ y∈B,G.Adj x y := by
  have e : G.neighborFinset x=B := eq_of_subset_of_card_le
    (fun y hy=>dom y ((G.mem_neighborFinset x y).mp hy)) (by rw [sz,card_neighborFinset_eq_degree,cub])
  intro y hy
  exact (G.mem_neighborFinset x y).mp (e.symm ▸ hy)

@[simp] private theorem seg_two (x y : V) : segments [x,y]=[(x,y)] := rfl
@[simp] private theorem seg_three (x y z : V) : segments [x,y,z]=[(x,y),(y,z)] := rfl

/-- A K₃,₃ whose third row has been subdivided once in each column. -/
private def three_routes (a b u : V) (l r : Fin 3→V)
    (ab : a≠b) (au : a≠u) (bu : b≠u)
    (ri : Function.Injective r)
    (al : ∀ j,a≠l j) (ar : ∀ j,a≠r j)
    (bl : ∀ j,b≠l j) (br : ∀ j,b≠r j)
    (ur : ∀ j,u≠r j)
    (lr : ∀ j k,l j≠r k)
    (aR : ∀ j,G.Adj a (r j)) (bR : ∀ j,G.Adj b (r j))
    (uL : ∀ j,G.Adj u (l j)) (lR : ∀ j,G.Adj (l j) (r j)) : K33Subdivision G where
  left := ![a,b,u]
  right := r
  right_inj := ri
  link := fun i j=> (![ [a,r j], [b,r j], [u,l j,r j] ] : Fin 3→List V) i
  head_link := by intro i j; fin_cases i <;> rfl
  tail_link := by intro i j; fin_cases i <;> rfl
  adj_link := by
    intro i j e he
    fin_cases i <;> simp at he
    · rcases he with rfl
      exact aR j
    · rcases he with rfl
      exact bR j
    · rcases he with rfl|rfl
      · exact uL j
      · exact lR j
  independent_links := by
    intro i j k p ik jp e he f hf
    have rr : r j≠r p := fun h=>jp (ri h)
    fin_cases i <;> fin_cases k <;> try contradiction
    all_goals
      first
      | change e ∈ [(a,r j)] at he
      | change e ∈ [(b,r j)] at he
      | change e ∈ [(u,l j),(l j,r j)] at he
      first
      | change f ∈ [(a,r p)] at hf
      | change f ∈ [(b,r p)] at hf
      | change f ∈ [(u,l p),(l p,r p)] at hf
      simp at he hf
    · rcases he with rfl
      rcases hf with rfl
      exact ⟨ab,ar p,(br j).symm,rr⟩
    · rcases he with rfl
      rcases hf with rfl|rfl
      · exact ⟨au,al p,(ur j).symm,(lr p j).symm⟩
      · exact ⟨al p,ar p,(lr p j).symm,rr⟩
    · rcases he with rfl
      rcases hf with rfl
      exact ⟨ab.symm,br p,(ar j).symm,rr⟩
    · rcases he with rfl
      rcases hf with rfl|rfl
      · exact ⟨bu,bl p,(ur j).symm,(lr p j).symm⟩
      · exact ⟨bl p,br p,(lr p j).symm,rr⟩
    · rcases he with rfl|rfl <;> rcases hf with rfl
      · exact ⟨au.symm,ur p,(al j).symm,lr j p⟩
      · exact ⟨(al j).symm,lr j p,(ar j).symm,rr⟩
    · rcases he with rfl|rfl <;> rcases hf with rfl
      · exact ⟨bu.symm,ur p,(bl j).symm,lr j p⟩
      · exact ⟨(bl j).symm,lr j p,(br j).symm,rr⟩

theorem ten_exception_nonplanar (cub : ∀ x,G.degree x=3)
    (A : Finset V) (ind : ∀ x∈A,∀ y∈A,¬G.Adj x y)
    (hA : A.card=5) (n : Fintype.card V=10) (M : G.Subgraph) [Fintype M.verts] (mat : M.IsMatching)
    (sz : M.verts.toFinset.card=6) (maximal : ∀ x∉M.verts,∀ y∉M.verts,¬G.Adj x y)
    (plan : CubicAttachment.PlanarTheorem.HasIndependentEdgeDrawing G) : False := by
  classical
  let S := M.verts.toFinset
  let L := S.filter (· ∈ A)
  let R := S.filter (· ∉ A)
  have Lmem (x : V) : x∈L ↔ x∈M.verts ∧ x∈A := by simp [L,S]
  have Rmem (x : V) : x∈R ↔ x∈M.verts ∧ x∉A := by simp [R,S]
  have indB := full_half_bipartition G cub A ind (by omega)
  have mleft (x : L) : ∃ y : R,M.Adj x.val y.val := by
    have h := (Lmem x).mp x.prop
    obtain ⟨y,hy,_⟩ := mat h.1
    exact ⟨⟨y,(Rmem y).mpr ⟨M.edge_vert hy.symm,fun ya=>ind _ h.2 _ ya (M.adj_sub hy)⟩⟩,hy⟩
  have mright (y : R) : ∃ x : L,M.Adj y.val x.val := by
    have h := (Rmem y).mp y.prop
    obtain ⟨x,hx,_⟩ := mat h.1
    have xa : x∈A := by by_contra hn; exact indB _ h.2 _ hn (M.adj_sub hx)
    exact ⟨⟨x,(Lmem x).mpr ⟨M.edge_vert hx.symm,xa⟩⟩,hx⟩
  have uniq (x : V) (hx : x∈M.verts) (u v : V) (hu : M.Adj x u) (hv : M.Adj x v) : u=v := by
    obtain ⟨w,_,only⟩ := mat hx
    exact (only u hu).trans (only v hv).symm
  let E : L ≃ R :=
    ⟨fun x=>Classical.choose (mleft x),fun y=>Classical.choose (mright y),by
        intro x
        apply Subtype.ext
        exact uniq _ ((Rmem _).mp (Classical.choose (mleft x)).prop).1 _ _
          (Classical.choose_spec (mright (Classical.choose (mleft x))))
          ((Classical.choose_spec (mleft x)).symm),
      by
        intro y
        apply Subtype.ext
        exact uniq _ ((Lmem _).mp (Classical.choose (mright y)).prop).1 _ _
          (Classical.choose_spec (mleft (Classical.choose (mright y))))
          ((Classical.choose_spec (mright y)).symm)⟩
  have equal := Fintype.card_congr E
  rw [Fintype.card_coe,Fintype.card_coe] at equal
  have union : L∪R=S := by ext x; simp [L,R]; tauto
  have dis : Disjoint L R := Finset.disjoint_left.mpr fun x hx hy=>
    ((Rmem x).mp hy).2 ((Lmem x).mp hx).2
  have cards : L.card+R.card=6 := by
    rw [←card_union_of_disjoint dis,union]
    exact sz
  have lc : L.card=3 := by omega
  have rc : R.card=3 := by omega
  let idx : Fin 3≃L := (Fintype.equivFinOfCardEq ((Fintype.card_coe L).trans lc)).symm
  let l (j : Fin 3) : V := (idx j).val
  let r (j : Fin 3) : V := (E (idx j)).val
  have lj (j) : l j∈L := (idx j).prop
  have rj (j) : r j∈R := (E (idx j)).prop
  have ri : Function.Injective r := Subtype.val_injective.comp (E.injective.comp idx.injective)
  have pair (j) : G.Adj (l j) (r j) := M.adj_sub (Classical.choose_spec (mleft (idx j)))
  let U := A \ L
  have LA : L⊆A := fun x hx=>((Lmem x).mp hx).2
  have u2 := card_sdiff_add_card_eq_card LA
  change U.card+L.card=A.card at u2
  have ucard : U.card=2 := by omega
  have cut : ∃ a∈U,∃ b∈U,a≠b := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0<U.card by omega)
    have cc := card_erase_of_mem ha
    obtain ⟨b,hb⟩ := card_pos.mp (show 0<(U.erase a).card by omega)
    exact ⟨a,ha,b,(mem_erase.mp hb).2,(mem_erase.mp hb).1.symm⟩
  obtain ⟨a,ha,b,hb,ab⟩ := cut
  let B := (univ : Finset V) \ A
  have RB : R⊆B := fun x hx=>mem_sdiff.mpr ⟨mem_univ _,((Rmem x).mp hx).2⟩
  have b5 := card_sdiff_add_card_eq_card (subset_univ A)
  rw [card_univ,n,hA] at b5
  change B.card+5=10 at b5
  have u2' := card_sdiff_add_card_eq_card RB
  obtain ⟨u,hu⟩ := card_pos.mp (show 0<(B \ R).card by omega)
  have aa := (mem_sdiff.mp ha).1
  have ba := (mem_sdiff.mp hb).1
  have ua := (mem_sdiff.mp (mem_sdiff.mp hu).1).2
  have aM : a∉M.verts := fun am=>(mem_sdiff.mp ha).2 ((Lmem a).mpr ⟨am,aa⟩)
  have bM : b∉M.verts := fun bm=>(mem_sdiff.mp hb).2 ((Lmem b).mpr ⟨bm,ba⟩)
  have uM : u∉M.verts := fun um=>(mem_sdiff.mp hu).2 ((Rmem u).mpr ⟨um,ua⟩)
  have toR (x : V) (xa : x∈A) (xm : x∉M.verts) (j : Fin 3) : G.Adj x (r j) := by
    apply full_neighbors G cub rc _ _ (rj j)
    intro y xy
    apply (Rmem y).mpr
    exact ⟨by by_contra yn; exact maximal x xm y yn xy,fun ya=>ind x xa y ya xy⟩
  have toL (j : Fin 3) : G.Adj u (l j) := by
    apply full_neighbors G cub lc _ _ (lj j)
    intro y uy
    apply (Lmem y).mpr
    exact ⟨by by_contra yn; exact maximal u uM y yn uy,by by_contra yn; exact indB u ua y yn uy⟩
  have sep (x : V) (xm : x∉M.verts) (y : V) (ym : y∈M.verts) : x≠y :=
    fun e=>xm (e.symm ▸ ym)
  exact (three_routes G a b u l r ab (fun e=>ua (e ▸ aa)) (fun e=>ua (e ▸ ba)) ri
    (fun j=>sep a aM _ ((Lmem _).mp (lj j)).1)
    (fun j=>sep a aM _ ((Rmem _).mp (rj j)).1)
    (fun j=>sep b bM _ ((Lmem _).mp (lj j)).1)
    (fun j=>sep b bM _ ((Rmem _).mp (rj j)).1)
    (fun j=>sep u uM _ ((Rmem _).mp (rj j)).1)
    (fun j k e=>((Rmem _).mp (rj k)).2 (e ▸ ((Lmem _).mp (lj j)).2))
    (toR a aa aM) (toR b ba bM) toL pair).no_drawing plan

#print axioms ten_exception_nonplanar
end CubicMatchingIndependence
