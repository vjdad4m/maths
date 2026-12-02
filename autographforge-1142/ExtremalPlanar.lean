import ExtremalShape
import PlanarTheorem

/-! A structural if-and-only-if for minimum edge-cover equality at order 30m−2. -/
namespace CubicExtremalCut
open Finset SimpleGraph MatchingTotal SharpCoverTranslation TuttePadding
open CubicOddDeficiency CubicLocalCut CubicCutQuotient
open CubicAttachment
open scoped Sym2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem pair_info (e : Finset V) (he : e∈edges G) :
    e.card=2 ∧ ∀ x∈e,∀ y∈e,x≠y → G.Adj x y := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he
  induction p using Sym2.inductionOn with
  | _ a b =>
    rw [Sym2.toFinset_mk_eq]
    have ab := G.mem_edgeFinset.mp hp
    refine ⟨card_pair ab.ne,?_⟩
    intro x hx y hy ne
    rcases (show x=a∨x=b by simpa using hx) with hx|hx <;>
      rcases (show y=a∨y=b by simpa using hy) with hy|hy
    · exact (ne (hx.trans hy.symm)).elim
    · rw [hx,hy]; exact ab
    · rw [hx,hy]; exact ab.symm
    · exact (ne (hx.trans hy.symm)).elim

theorem cover_lower_of_shape {m : ℕ} {S : Set V} (hs : Shape G m S)
    {E : Family V} (he : EdgeCover G E) : 16*m-1≤E.card := by
  classical
  let : Fintype (CC G S) := Fintype.ofFinite _
  let B (c : CC G S) := E.filter (fun e=>∃ x∈e,x∈region G S c)
  have subset (c : CC G S) : B c⊆E := filter_subset _ _
  have Bdis {c d : CC G S} (ne : c≠d) : Disjoint (B c) (B d) := by
    rw [Finset.disjoint_left]
    intro e ec ed
    obtain ⟨x,xe,xc⟩ := (mem_filter.mp ec).2
    obtain ⟨y,ye,yd⟩ := (mem_filter.mp ed).2
    have dj := Finset.disjoint_left.mp (region_disjoint G S ne)
    have xy : x≠y := fun e=>dj xc (e.symm ▸ yd)
    have ab := (pair_info G e (he.1 (subset _ ec))).2 x xe y ye xy
    exact dj (region_near G S c xc (region_out G S d yd) ab) yd
  have Bsize (c : CC G S) : (region G S c).card≤2*(B c).card := by
    have covered : region G S c⊆(B c).biUnion id := by
      intro x hx
      obtain ⟨e,ee,ex⟩ := he.2 x
      exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨ee,x,ex,hx⟩,ex⟩
    have h := (card_le_card covered).trans
      (card_biUnion_le_card_mul (B c) id 2 fun e h=>(pair_info G e (he.1 (subset c h))).1.le)
    simpa [Nat.mul_comm] using h
  let A (i : ℕ) := {c : CC G S | (region G S c).card=i}.toFinset
  have acard : (A 1).card=m-1 := (Set.ncard_eq_toFinset_card' _).symm.trans hs.oneCount
  have bcard : (A 9).card=3*m := (Set.ncard_eq_toFinset_card' _).symm.trans hs.nineCount
  have part (c : CC G S) :
      (if c∈A 1 then 1 else 0)+(if c∈A 9 then 5 else 0)≤(B c).card := by
    have k := Bsize c
    have mem (i : ℕ) : c∈A i ↔ (region G S c).card=i := Set.mem_toFinset
    rcases hs.pieces c with ⟨size,_⟩|⟨size,_⟩
    · have h : c∈A 1 := (mem 1).mpr size
      have j : c∉A 9 := fun h=>by have := (mem 9).mp h; omega
      rw [if_pos h,if_neg j]
      omega
    · have h : c∈A 9 := (mem 9).mpr size
      have j : c∉A 1 := fun h=>by have := (mem 1).mp h; omega
      rw [if_pos h,if_neg j]
      omega
  have L := sum_le_sum (s:=(univ : Finset (CC G S))) (fun c _=>part c)
  rw [sum_add_distrib] at L
  simp only [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_one] at L
  have H := card_le_card (show (univ : Finset (CC G S)).biUnion B⊆E from by
    intro e h
    obtain ⟨c,_,hb⟩ := mem_biUnion.mp h
    exact subset _ hb)
  rw [card_biUnion (fun _ _ _ _ ne=>Bdis ne)] at H
  omega

theorem characterize (hG : ∀u,G.degree u=3) (conn : G.Connected)
    (tri : ∀ u v w,G.Adj u v → G.Adj u w → ¬G.Adj v w)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {m : ℕ} (hm : 0<m) (ord : Fintype.card V=30*m-2) :
    (∀ E : Family V,EdgeCover G E → 16*m-1≤E.card) ↔ ∃ S : Set V,Shape G m S := by
  refine ⟨fun ex=>?_,fun ⟨S,hs⟩ E he=>cover_lower_of_shape G hs he⟩
  have small (s : Finset V) (_ : s.Nonempty) (_ : s≠univ) (odd : Odd s.card)
      (cross : crossing G s=1) : 9≤s.card := by
    have ge := seven_of_single_crossing G hG tri odd cross
    have ne : s.card≠7 := by
      intro eq
      obtain ⟨f⟩ := PlanarCutBound.seven_cut_subdivision G hG tri eq cross
      exact (PlanarTheorem.geometric_exclusion plane).false f
    obtain ⟨q,hq⟩ := odd
    omega
  obtain ⟨S,hS⟩ := cut_deficit_exact G hG conn small hm ord ex
  exact ⟨S,shape_of_deficit G hG conn small hm ord S hS⟩

theorem attained_iff (hG : ∀u,G.degree u=3) (conn : G.Connected)
    (tri : ∀ u v w,G.Adj u v → G.Adj u w → ¬G.Adj v w)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {m : ℕ} (hm : 0<m) (ord : Fintype.card V=30*m-2) :
    ((∃ E : Family V,EdgeCover G E ∧ E.card=16*m-1) ∧
       ∀ E : Family V,EdgeCover G E → 16*m-1≤E.card) ↔ ∃ S : Set V,Shape G m S := by
  have equiv := characterize G hG conn tri plane hm ord
  refine ⟨fun h=>equiv.mp h.2,fun hs=>?_⟩
  have lo := equiv.mpr hs
  obtain ⟨E,Ecover,up⟩ := PlanarTheorem.planar_edge_cover G hG conn tri plane
  refine ⟨⟨E,Ecover,le_antisymm ?_ (lo E Ecover)⟩,lo⟩
  rw [ord] at up
  omega

#print axioms cover_lower_of_shape
#print axioms attained_iff
end CubicExtremalCut
