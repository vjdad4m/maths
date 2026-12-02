import Shape30
import ExtremalPlanar

/-! The two exact-extremal profiles at the next even order. -/
namespace CubicExtremalCut
open Finset SimpleGraph MatchingTotal SharpCoverTranslation TuttePadding
open CubicOddDeficiency CubicLocalCut CubicCutQuotient
open CubicAttachment

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cover_weighted_component_bound (S : Set V) [Fintype (CC G S)]
    {E : Family V} (he : EdgeCover G E) (w : CC G S→ℕ)
    (bound : ∀ c, 2*w c≤(region G S c).card+1) :
    (∑ c : CC G S,w c)≤E.card := by
  classical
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
  have L := sum_le_sum (s:=(univ : Finset (CC G S))) (f:=w)
    (g:=fun c=>(B c).card) (fun c _=>by have s:=Bsize c; have b:=bound c; omega)
  have H := card_le_card (show (univ : Finset (CC G S)).biUnion B⊆E from by
    intro e h
    obtain ⟨c,_,hb⟩ := mem_biUnion.mp h
    exact subset _ hb)
  rw [card_biUnion (fun _ _ _ _ ne=>Bdis ne)] at H
  exact L.trans H

theorem cover_lower_of_shape30 {m : ℕ} (hm : 0<m) {S : Set V} (hs : Shape30 G m S)
    {E : Family V} (hE : EdgeCover G E) : 16*m≤E.card := by
  classical
  let : Fintype (CC G S) := Fintype.ofFinite _
  let A (i : ℕ) := {c : CC G S | (region G S c).card=i}.toFinset
  let w (c : CC G S) : ℕ :=
    (if c∈A 1 then 1 else 0)+(if c∈A 9 then 5 else 0)+(if c∈A 11 then 6 else 0)
  have wbound (c : CC G S) : 2*w c≤(region G S c).card+1 := by
    rcases hs.pieces c with ⟨sz,r⟩|⟨sz|sz,r⟩ <;> simp [w,A,sz]
  have low := cover_weighted_component_bound G S hE w wbound
  have x : (A 1).card=if S.ncard=2*m-1 then m-1 else m :=
    (Set.ncard_eq_toFinset_card' _).symm.trans hs.oneCount
  have y : (A 9).card=if S.ncard=2*m-1 then 3*m-1 else 3*m :=
    (Set.ncard_eq_toFinset_card' _).symm.trans hs.nineCount
  have z : (A 11).card=if S.ncard=2*m-1 then 1 else 0 :=
    (Set.ncard_eq_toFinset_card' _).symm.trans hs.elevenCount
  have sum : (∑ c,w c)=(A 1).card+5*(A 9).card+6*(A 11).card := by
    simp only [w,sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_one,Nat.mul_comm]
  rw [sum] at low
  by_cases a : S.ncard=2*m-1 <;> simp [a] at x y z <;> omega

theorem characterized_at_30 (hG : ∀u,G.degree u=3) (conn : G.Connected)
    (tri : ∀ u v w,G.Adj u v → G.Adj u w → ¬G.Adj v w)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {m : ℕ} (hm : 0<m) (ord : Fintype.card V=30*m) :
    ((∃ E : Family V,EdgeCover G E ∧ E.card=16*m) ∧
       ∀ E : Family V,EdgeCover G E → 16*m≤E.card) ↔ ∃ S : Set V,Shape30 G m S := by
  refine ⟨fun h=>?_,fun ⟨S,hs⟩=>?_⟩
  · have small (s : Finset V) (_ : s.Nonempty) (_ : s≠univ) (odd : Odd s.card)
          (cross : crossing G s=1) : 9≤s.card := by
      have ge := seven_of_single_crossing G hG tri odd cross
      have ne : s.card≠7 := by
        intro eq
        obtain ⟨f⟩ := PlanarCutBound.seven_cut_subdivision G hG tri eq cross
        exact (PlanarTheorem.geometric_exclusion plane).false f
      obtain ⟨q,hq⟩ := odd
      omega
    obtain ⟨S,hS⟩ := cut_exists_even G hG hm ⟨15*m,by omega⟩ (fun E e=>by have lo:=h.2 E e; omega)
    have boundD := deficiency_scaled G true hG conn small S
    change 15*(D G S).coe.oddComponents.ncard≤Fintype.card V+15*S.ncard+2 at boundD
    exact ⟨S,shape_at_30_of_deficit G hG conn tri small hm ord S (by omega)⟩
  · have L (E : Family V) (Ecover : EdgeCover G E) := cover_lower_of_shape30 G hm hs Ecover
    obtain ⟨E,Ecover,up⟩ := PlanarTheorem.planar_edge_cover G hG conn tri plane
    refine ⟨⟨E,Ecover,le_antisymm ?_ (L E Ecover)⟩,L⟩
    rw [ord] at up
    omega

#print axioms characterized_at_30
end CubicExtremalCut
