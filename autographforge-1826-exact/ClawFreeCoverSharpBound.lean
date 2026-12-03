import BlockCoverLower
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace ClawFreeCoverSharpBound
open Finset SimpleGraph ClawFreeRemovableEdge ClawFreeEdgeCover ClawFreeDegreeCoverBound
open private liftEdge mem_map inherit from ClawFreeEdgeCover
open scoped BigOperators Sym2
universe u
variable {V : Type u} [Fintype V]
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

def cubicVertices (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter (fun v=>G.degree v=3)

private theorem odd_fewer_cubic (G : SimpleGraph V) [DecidableRel G.Adj]
    (odd : Fintype.card V%2=1) : (cubicVertices G).card+1≤Fintype.card V := by
  have q := card_le_univ (cubicVertices G)
  by_contra! too
  have all : cubicVertices G=univ := by
    apply eq_univ_of_card
    omega
  have d (v : V) : G.degree v=3 := (mem_filter.mp (show v∈cubicVertices G by rw [all]; simp)).2
  have h := G.sum_degrees_eq_twice_card_edges
  simp_rw [d,sum_const,card_univ,Nat.nsmul_eq_mul] at h
  omega

private theorem small_no_cubic (G : SimpleGraph V) [DecidableRel G.Adj]
    (sz : Fintype.card V≤3) : (cubicVertices G).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro v h
  have d : G.degree v=3 := (mem_filter.mp h).2
  have c := G.degree_lt_card_verts v
  omega

theorem local_cost (G : SimpleGraph V) [DecidableRel G.Adj] (sz : 2≤Fintype.card V) :
    12*((Fintype.card V+1)/2)+(cubicVertices G).card≤8*Fintype.card V := by
  have a := card_le_univ (cubicVertices G)
  by_cases even : Fintype.card V%2=0
  · omega
  · by_cases three : Fintype.card V≤3
    · rw [small_no_cubic G three]
      omega
    · have z := odd_fewer_cubic G (by omega)
      omega

private theorem two_subtotal (G : SimpleGraph V) [DecidableRel G.Adj] (w : (SubtotalSizes G).Nonempty)
    (bound : ∀ v,G.degree v≤3) : Fintype.card V≤2*subtotal G+(cubicVertices G).card := by
  obtain ⟨S,h,n⟩ := Nat.sInf_mem w
  change S.card=subtotal G at n
  let A := S.filter (fun v=>G.degree v=3)
  have ea : A⊆cubicVertices G := fun v a=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2⟩
  have le : (∑ v∈S,G.degree v) ≤ ∑ v∈S,(2+if G.degree v=3 then 1 else 0) := by
    apply sum_le_sum
    intro v _
    have cap := bound v
    split <;> omega
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm,n,←sum_filter,sum_const,
    Nat.nsmul_eq_mul,mul_one] at le
  exact h.trans (le.trans (Nat.add_le_add_left (card_le_card ea) _))

private theorem comp_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.ConnectedComponent) [Fintype C] [DecidableRel C.toSimpleGraph.Adj]
    (v : C) : C.toSimpleGraph.degree v=G.degree v.val := by
  let e : C.toSimpleGraph.neighborSet v ≃ G.neighborSet v.val :=
    ⟨fun w=>⟨w.val.val,w.prop⟩,
      fun w=>⟨⟨w.val,C.mem_supp_of_adj_mem_supp v.prop w.prop⟩,w.prop⟩,
      fun _=>rfl,fun _=>rfl⟩
  rw [←C.toSimpleGraph.card_neighborSet_eq_degree v,←G.card_neighborSet_eq_degree v.val]
  exact Fintype.card_congr e

private theorem component_cover (G : SimpleGraph V) [DecidableRel G.Adj]
    (cl : ClawFree G) (pos : ∀ v,0<G.degree v) :
    ∃ E : Finset (Sym2 V),E⊆G.edgeFinset ∧ Covered E ∧
      12*E.card+(cubicVertices G).card≤8*Fintype.card V := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let C := G.ConnectedComponent
  let nn (c : C) := Fintype.card c
  let xx (c : C) := (cubicVertices c.toSimpleGraph).card
  have sz (c : C) : 2≤nn c := by
    obtain ⟨v⟩ := c.connected_toSimpleGraph.nonempty
    have d := pos v.val
    have k := c.toSimpleGraph.degree_lt_card_verts v
    rw [comp_degree G c v] at k
    change 2≤Fintype.card c
    omega
  have one (c : C) := upper c.toSimpleGraph (sz c) c.connected_toSimpleGraph (inherit cl c.supp)
  choose E sub cov count using one
  let image (c : C) := (E c).image (Sym2.map (Subtype.val : c→V))
  let combined := univ.biUnion image
  have inc : combined⊆G.edgeFinset := by
    intro e ef
    obtain ⟨c,_,hh⟩ := mem_biUnion.mp ef
    obtain ⟨e',mem,rfl⟩ := mem_image.mp hh
    have eq := sub c mem
    induction e' using Sym2.inductionOn with
    | _ a b =>
      rw [Sym2.map_mk]
      exact G.mem_edgeFinset.mpr (c.toSimpleGraph.mem_edgeFinset.mp eq)
  have covers : Covered combined := by
    intro v
    let c := G.connectedComponentMk v
    let w : c := ⟨v,rfl⟩
    obtain ⟨e,h,vh⟩ := cov c w
    exact ⟨Sym2.map Subtype.val e,
      mem_biUnion.mpr ⟨c,mem_univ _,mem_image.mpr ⟨e,h,rfl⟩⟩,mem_map vh⟩
  have ndef (c : C) : nn c=(univ.filter (fun v=>G.connectedComponentMk v=c)).card := by
    change Fintype.card {v : V // G.connectedComponentMk v=c}=_
    rw [Fintype.card_subtype]
  have xdef (c : C) : xx c=((cubicVertices G).filter (fun v=>G.connectedComponentMk v=c)).card := by
    let H := univ.filter (fun v : V=>G.degree v=3 ∧ G.connectedComponentMk v=c)
    have h : H=(cubicVertices G).filter (fun v=>G.connectedComponentMk v=c) := by
      ext v
      simp [H,cubicVertices]
    rw [←h]
    let iso : (cubicVertices c.toSimpleGraph) ≃ H :=
      ⟨fun v=>⟨v.val.val,mem_filter.mpr ⟨mem_univ _,(comp_degree G c v.val).symm.trans
        (mem_filter.mp v.prop).2,v.val.prop⟩⟩,
      fun v=>⟨⟨v.val,(mem_filter.mp v.prop).2.2⟩,mem_filter.mpr ⟨mem_univ _,
        (comp_degree G c _).trans (mem_filter.mp v.prop).2.1⟩⟩,
      fun v=>by rfl,fun v=>by rfl⟩
    exact (Fintype.card_coe _).symm.trans ((Fintype.card_congr iso).trans (Fintype.card_coe _))
  have alln : (∑ c : C,nn c)=Fintype.card V := by
    simp_rw [ndef]
    simpa using (sum_card_fiberwise_eq_card_filter (univ : Finset V) (univ : Finset C) G.connectedComponentMk)
  have allx : (∑ c : C,xx c)=(cubicVertices G).card := by
    simp_rw [xdef]
    simpa using (sum_card_fiberwise_eq_card_filter (cubicVertices G) (univ : Finset C) G.connectedComponentMk)
  have bound := card_biUnion_le (s:=(univ : Finset C)) (t:=image)
  have b : (∑ c : C,(image c).card)≤∑ c : C,(nn c+1)/2 :=
    sum_le_sum (fun c _=>card_image_le.trans (count c))
  have lc (c : C) : 12*((nn c+1)/2)+xx c≤8*nn c := local_cost c.toSimpleGraph (sz c)
  have g : (∑ c : C,(12*((nn c+1)/2)+xx c))≤∑ c : C,8*nn c := sum_le_sum (fun c _=>lc c)
  rw [sum_add_distrib,←mul_sum,allx,←mul_sum,alln] at g
  change combined.card≤∑ c : C,(image c).card at bound
  exact ⟨combined,inc,covers,by omega⟩

/-- In the disconnected, isolate-free class, 23/12 replaces 5/3. -/
theorem general_bound (G : SimpleGraph V) [DecidableRel G.Adj] (cl : ClawFree G)
    (pos : ∀ v,0<G.degree v) (maxDeg : ∀ v,G.degree v≤3) :
    12*edgeCover G≤23*subtotal G := by
  have w := existence G pos
  have a := three_subtotal G w maxDeg
  have b := two_subtotal G w maxDeg
  obtain ⟨E,sub,cov,e⟩ := component_cover G cl pos
  have u : edgeCover G≤E.card := Nat.sInf_le (show E.card∈CoverSizes G from ⟨E,sub,cov,rfl⟩)
  omega

#print axioms general_bound
end ClawFreeCoverSharpBound
