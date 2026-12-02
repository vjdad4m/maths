import FifteenUnrestrictedGlue
import FifteenUnrestrictedShoreSizes

/-! Exact fifteen-vertex bridge-bearing one-exit classification without planarity. -/
namespace CubicAttachment.FifteenUnrestricted
open Finset SimpleGraph CubicLocalCut BridgeShore
open scoped Sym2
set_option maxHeartbeats 0

theorem exact_classification {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    {A : Finset V} (size : A.card=15) (one : crossing G A=1)
    {u v : (A : Set V)} (uv : (G.induce (A : Set V)).Adj u v)
    (br : (G.induce (A : Set V)).IsBridge s(u,v)) :
    ∃! m : Model, Nonempty (G.induce (A : Set V) ≃g model m) := by
  obtain ⟨S⟩ := internal_bridge_splits_one_exit G one uv br
  have ex : ∃ m : Model, Nonempty (G.induce (A : Set V) ≃g model m) := by
    rcases fifteen_unrestricted_shore_sizes G cub tri size S with X|Y
    · obtain ⟨l,r⟩ := X
      obtain ⟨F⟩ := SevenBranch.normalize_seven (G.induce (S.B : Set V))
        ((Fintype.card_coe S.B).trans l) (fun a b c=>tri a.val b.val c.val)
        (one_edge_degree_profile G cub S.oneExit)
      have fa : F ⟨S.a,S.aB⟩=Prisms.p0.port := by
        have d := F.degree_eq ⟨S.a,S.aB⟩
        rw [detached_port_degree_two G S cub,Prisms.p0.deg] at d
        by_contra no
        simp [no] at d
      by_cases sh : S.b=S.outer
      · obtain ⟨E,eb,_⟩ := EightCommonPort.common_rooted_iso G S cub tri r sh
        exact ⟨fromCommon,glueShared G S F E fa eb⟩
      · obtain ⟨m,E,eb,_⟩ := eight_distinct_unrestricted G S cub tri r sh
        exact ⟨fromEight m,glue78 G S m F E fa eb⟩
    · obtain ⟨l,r⟩ := Y
      obtain ⟨p,hp⟩ := one_edge_degree_profile G cub S.oneExit
      have ep : (⟨S.a,S.aB⟩ : (S.B : Set V))=p := by
        have d := hp ⟨S.a,S.aB⟩
        rw [detached_port_degree_two G S cub] at d
        by_contra no
        simp [no] at d
      obtain ⟨m,F,fa⟩ := NinePort.nine_unrestricted (G.induce (S.B : Set V))
        ((Fintype.card_coe S.B).trans l) hp (fun a b c=>tri a.val b.val c.val)
      obtain ⟨E₀⟩ := SixTwoExit.six_with_two_exits_is_k33_minus_edge G cub tri r S.twoExits
      obtain ⟨E,eb,_⟩ := rooted_k33minus_iso G S cub E₀
      exact ⟨fromNine m,glue96 G S m F E (ep.symm ▸ fa) eb⟩
  obtain ⟨m,⟨F⟩⟩ := ex
  refine ⟨m,⟨F⟩,?_⟩
  rintro n ⟨J⟩
  by_contra ne
  exact (distinct_models ne).false (J.symm.trans F)

#print axioms exact_classification
end CubicAttachment.FifteenUnrestricted
