import ClawFreeEdgeCover
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace ClawFreeDegreeCoverBound
open Finset SimpleGraph ClawFreeRemovableEdge ClawFreeEdgeCover
open scoped BigOperators Sym2
universe u
variable {V : Type u} [Fintype V]
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def CoverSizes (G : SimpleGraph V) [DecidableRel G.Adj] : Set ℕ :=
  {k|∃ E : Finset (Sym2 V),E⊆G.edgeFinset ∧ Covered E ∧ E.card=k}

noncomputable def edgeCover (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ := sInf (CoverSizes G)

def SubtotalSizes (G : SimpleGraph V) [DecidableRel G.Adj] : Set ℕ :=
  {k|∃ S : Finset V,Fintype.card V≤∑ v∈S,G.degree v ∧ S.card=k}

noncomputable def subtotal (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf (SubtotalSizes G)

theorem existence (G : SimpleGraph V) [DecidableRel G.Adj] (deg : ∀ v,0<G.degree v) :
    (SubtotalSizes G).Nonempty := by
  refine ⟨Fintype.card V,univ,?_,card_univ⟩
  have eq : Fintype.card V = ∑ _v : V, 1 := by simp
  rw [eq]
  exact sum_le_sum (fun v _=>Nat.succ_le_iff.mpr (deg v))

theorem edge_cover_lower (E : Finset (Sym2 V)) (cov : Covered E) :
    Fintype.card V≤2*E.card := by
  classical
  have h : (univ : Finset V)⊆E.biUnion Sym2.toFinset := by
    intro v _
    obtain ⟨e,he,ev⟩ := cov v
    exact mem_biUnion.mpr ⟨e,he,Sym2.mem_toFinset.mpr ev⟩
  have b := card_le_card h
  rw [card_univ] at b
  have c := card_biUnion_le (s:=E) (t:=Sym2.toFinset)
  have d : (∑ e∈E,e.toFinset.card)≤∑ _e∈E,(2:ℕ) := by
    apply sum_le_sum
    intro e _
    rw [Sym2.card_toFinset]
    split <;> omega
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at d
  exact b.trans (c.trans d)

theorem exact_edge_cover (G : SimpleGraph V) [DecidableRel G.Adj]
    (low : 2≤Fintype.card V) (con : G.Connected) (cl : ClawFree G) :
    edgeCover G=(Fintype.card V+1)/2 := by
  obtain ⟨E,ee,cov,cap⟩ := upper G low con cl
  have e : E.card∈CoverSizes G := ⟨E,ee,cov,rfl⟩
  have h : edgeCover G≤E.card := Nat.sInf_le e
  obtain ⟨F,_,fc,fs⟩ := Nat.sInf_mem (show (CoverSizes G).Nonempty from ⟨_,e⟩)
  change F.card=edgeCover G at fs
  have fl := edge_cover_lower F fc
  omega

theorem three_subtotal (G : SimpleGraph V) [DecidableRel G.Adj] (w : (SubtotalSizes G).Nonempty)
    (bound : ∀ v,G.degree v≤3) : Fintype.card V≤3*subtotal G := by
  obtain ⟨S,h,count⟩ := Nat.sInf_mem w
  change S.card=subtotal G at count
  have u : (∑ v∈S,G.degree v)≤∑ _v∈S,3 := sum_le_sum (fun v _=>bound v)
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm,count] at u
  exact h.trans u

theorem two_le_subtotal (G : SimpleGraph V) [DecidableRel G.Adj]
    (nv : 2≤Fintype.card V) (w : (SubtotalSizes G).Nonempty) : 2≤subtotal G := by
  obtain ⟨S,ih,count⟩ := Nat.sInf_mem w
  change S.card=subtotal G at count
  by_contra! h
  by_cases e : S.card=0
  · rw [card_eq_zero.mp e,sum_empty] at ih
    omega
  · have one : S.card=1 := by omega
    obtain ⟨v,rfl⟩ := card_eq_one.mp one
    rw [sum_singleton] at ih
    have z := G.degree_lt_card_verts v
    omega

/-- The catalogue's 5/3 edge-cover inequality is valid under connectedness. -/
theorem connected_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (nv : 2≤Fintype.card V) (con : G.Connected) (cl : ClawFree G) (maxDeg : ∀ v,G.degree v≤3) :
    3*edgeCover G≤5*subtotal G := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have w := existence G (fun v=>con.preconnected.degree_pos_of_nontrivial v)
  have a := three_subtotal G w maxDeg
  have b := two_le_subtotal G nv w
  rw [exact_edge_cover G nv con cl]
  omega

#print axioms exact_edge_cover
#print axioms connected_bound
end ClawFreeDegreeCoverBound
