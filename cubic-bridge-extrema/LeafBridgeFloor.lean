import CubicNearBridges

/-! Every one-exit component contributes its own bridge. -/
namespace CubicExtremalCut
open Finset SimpleGraph CubicLocalCut CubicOddDeficiency SharpCoverTranslation MatchingTotal
open scoped Sym2 Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem bridge_count_ge_one_exit (S : Set V) :
    {c : CC G S | crossing G (region G S c)=1}.ncard≤bridgeCount G := by
  classical
  let C : Set (CC G S) := {c | crossing G (region G S c)=1}
  let B := G.edgeFinset.filter G.IsBridge
  let : Fintype C := Fintype.ofFinite _
  have ex (c : C) : ∃ a∈region G S c.val,∃ b∈S,G.Adj a b ∧ G.IsBridge s(a,b) := by
    obtain ⟨a,ha,b,hb,adj,br,_⟩ := single_crossing_is_bridge G c.prop
    have bS : b∈S := by by_contra h; exact hb (region_near G S c.val ha h adj)
    exact ⟨a,ha,b,bS,adj,br⟩
  choose a ha b hb adj br using ex
  let φ (c : C) : B := ⟨s(a c,b c),mem_filter.mpr ⟨G.mem_edgeFinset.mpr (adj c),br c⟩⟩
  have f : Function.Injective φ := by
    intro d e same
    by_contra ne
    have de : d.val≠e.val := fun e=>ne (Subtype.ext e)
    have equal : s(a d,b d)=s(a e,b e) := congrArg Subtype.val same
    rcases (Sym2.mk_eq_mk_iff (p:=(a d,b d)) (q:=(a e,b e))).mp equal with h|h
    · have ep : a d=a e := congrArg Prod.fst h
      exact Finset.disjoint_left.mp (region_disjoint G S de) (ha d) (ep.symm ▸ ha e)
    · have ep : a d=b e := congrArg Prod.fst h
      exact region_out G S d.val (ha d) (ep.symm ▸ hb e)
  have h := Fintype.card_le_of_injective φ f
  change C.ncard≤B.card
  rw [←Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  simpa only [Fintype.card_coe] using h

theorem shape32_at_least_three_m_bridges {m : ℕ} {S : Set V}
    (hs : Shape32 G m S) : 3*m≤bridgeCount G := by
  have h := bridge_count_ge_one_exit G S
  rwa [hs.lightCount] at h

theorem cubic_near_at_least_three_m_bridges {m r : ℕ} {S : Set V}
    (hs : CubicNear G m r S) : 3*m≤bridgeCount G := by
  have h := bridge_count_ge_one_exit G S
  rwa [hs.lightCount] at h

#print axioms bridge_count_ge_one_exit
#print axioms shape32_at_least_three_m_bridges
#print axioms cubic_near_at_least_three_m_bridges
end CubicExtremalCut
