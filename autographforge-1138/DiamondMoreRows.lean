import DiamondCover

namespace ClawRegularTriameter.DiamondChain
open Finset SimpleGraph
set_option linter.unusedSimpArgs false

theorem normalized_744_gap (m : ℕ) :
    (family m).card+(3*m+1)≤(net (2*m)).dist (L 1) (R 1) := by
  have C := family_budget m
  have D := far (2*m)
  omega

private def capDom : Finset T := {0,1,3,7}
private def midDom : Fin 2 → D := ![2,3]

private theorem cap_total : ∀ a : T,∃ b∈capDom,cap.Adj a b := by decide
private theorem d_total : ∀ a : D,∃ i : Fin 2,diamond.Adj a (midDom i) := by decide

private def DS (k : ℕ) := (univ : Finset (Fin k×Fin 2)).image fun p=>mid p.1 (midDom p.2)
def domset (k : ℕ) : Finset (Vertex k) := ((capDom.image L)∪(capDom.image R))∪DS k

theorem domset_total (k : ℕ) : ∀ v,∃ a∈domset k,(net k).Adj v a := by
  rintro (v|(⟨i,v⟩|v))
  · obtain ⟨a,ma,e⟩ := cap_total v
    exact ⟨L a,mem_union_left _ (mem_union_left _ (mem_image_of_mem _ ma)),l_in e⟩
  · obtain ⟨a,e⟩ := d_total v
    exact ⟨mid i (midDom a),mem_union_right _ (mem_image_of_mem _ (mem_univ (i,a))),d_in i e⟩
  · obtain ⟨a,ma,e⟩ := cap_total v
    exact ⟨R a,mem_union_left _ (mem_union_right _ (mem_image_of_mem _ ma)),r_in e⟩

theorem domset_bound (k : ℕ) : (domset k).card≤2*k+8 := by
  have N : capDom.card=4 := by decide
  have H := card_union_le ((capDom.image (L (k:=k)))∪(capDom.image R)) (DS k)
  have I := card_union_le (capDom.image (L (k:=k))) (capDom.image (R (k:=k)))
  have F : (capDom.image (L (k:=k))).card≤4 := (card_image_le (s:=capDom)).trans_eq N
  have G : (capDom.image (R (k:=k))).card≤4 := (card_image_le (s:=capDom)).trans_eq N
  have P : (DS k).card≤2*k := by
    simpa [DS,Nat.mul_comm] using (card_image_le (s:=(univ : Finset (Fin k×Fin 2)))
      (f:=fun p=>mid p.1 (midDom p.2)))
  change (domset k).card≤_ at H
  omega

theorem normalized_1116_gap (k : ℕ) (hk : 9≤k) :
    4*(domset k).card+(k-9)≤3*(net k).dist (L 1) (R 1)+2 := by
  have C := domset_bound k
  have D := far k
  omega

theorem normalized_1116_counterexample :
    4*(domset 10).card<3*(net 10).dist (L 1) (R 1)+2 := by
  have H := normalized_1116_gap 10 (by decide)
  omega

#print axioms normalized_744_gap
#print axioms domset_total
#print axioms normalized_1116_counterexample
end ClawRegularTriameter.DiamondChain
