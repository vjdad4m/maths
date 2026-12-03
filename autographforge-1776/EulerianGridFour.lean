import EulerGridCore
import EulerianGridPlanar

namespace EulerianGrid
open SimpleGraph Finset
set_option linter.style.haveILetI false
set_option maxHeartbeats 14000000

theorem giant_four (S : Finset V) (small : S.card≤4) :
    let T : Finset V := univ \ S
    ∃ u : T,27≤Nat.card {v : T // (G.induce (T : Set V)).Reachable u v} := by
  let T := (univ : Finset V) \ S
  let J := G.induce (T : Set V)
  let R := markedRows S
  let C := markedCols S
  let W := removedGrid S
  let A := core S
  have ws : W.card≤S.card := removed_grid_card S
  have wr : R.card≤W.card := card_image_le
  have wc : C.card≤W.card := card_image_le
  have limR : R.card≤4 := wr.trans (ws.trans small)
  have limC : C.card≤4 := wc.trans (ws.trans small)
  obtain ⟨u,reach⟩ := core_reachable S limR limC
  change T at u
  have cases' : ∀ p : A,∃ v : T,v.val=grid p.val.1 p.val.2 ∧ J.Reachable u v := reach
  choose v veq vo using cases'
  let Q := {x : T // J.Reachable u x}
  let pick (p : A) : Q := ⟨v p,vo p⟩
  have inj : Function.Injective pick := by
    intro p q e
    apply Subtype.ext
    apply grid_injective
    have h := congrArg (fun x : Q=>x.val.val) e
    change (v p).val=(v q).val at h
    rwa [veq p,veq q] at h
  have count : A.card+R.card*C.card=36 := core_card S
  by_cases few : W.card≤3
  · have n := Nat.mul_le_mul (wr.trans few) (wc.trans few)
    have l := Nat.card_le_card_of_injective pick inj
    rw [Nat.card_eq_fintype_card,Fintype.card_coe] at l
    exact ⟨u,(show 27≤A.card by omega).trans l⟩
  · have ar : 20≤A.card := by
      have n := Nat.mul_le_mul limR limC
      omega
    have exactly : W.card=4 := by omega
    have allGrid : W.image (fun p=>grid p.1 p.2)=S := by
      apply eq_of_subset_of_card_le
      · intro x h
        obtain ⟨p,wp,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp wp).2
      · rw [card_image_of_injective _ grid_injective,exactly]
        exact small
    have retained (i : Fin 8) (b : Bool) : extra i b∈T := by
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro h
      rw [←allGrid] at h
      obtain ⟨p,hp,e⟩ := mem_image.mp h
      have ce := congrArg Fin.val e
      have lo := extra_outside i b
      have hi := grid_inside p.1 p.2
      omega
    let Good := working R C
    have g4 : 4≤Good.card := at_least_four_paths R C limR limC
    have extra_reached (i : Good) (b : Bool) : J.Reachable u ⟨extra i.val b,retained i.val b⟩ := by
      obtain ⟨g,good⟩ := (mem_filter.mp i.prop).2
      let a : A := ⟨attachment i.val g,mem_sdiff.mpr ⟨mem_univ _,good⟩⟩
      let e : T := ⟨extra i.val g,retained i.val g⟩
      have attachEdge : J.Adj (v a) e := by
        change G.Adj (v a).val (extra i.val g)
        rw [veq a]
        exact attached i.val g
      have r := (vo a).trans attachEdge.reachable
      by_cases eq : g=b
      · subst b
        exact r
      · have extEdge : J.Adj e ⟨extra i.val b,retained i.val b⟩ := by
          change G.Adj (extra i.val g) (extra i.val b)
          cases g <;> cases b
          · exact (eq rfl).elim
          · exact extra_adj _
          · exact (extra_adj _).symm
          · exact (eq rfl).elim
        exact r.trans extEdge.reachable
    let take : A⊕(Good×Bool) → Q
      | .inl p => pick p
      | .inr (j,b) => ⟨⟨extra j.val b,retained j.val b⟩,extra_reached j b⟩
    have into : Function.Injective take := by
      rintro (p|⟨i,b⟩) (q|⟨j,c⟩) eq
      · exact congrArg Sum.inl (inj eq)
      · have e := congrArg (fun z : Q=>z.val.val) eq
        change (v p).val=extra j.val c at e
        rw [veq p] at e
        have q := congrArg Fin.val e
        have low := extra_outside j.val c
        have high := grid_inside p.val.1 p.val.2
        omega
      · have e := congrArg (fun z : Q=>z.val.val) eq
        change extra i.val b=(v q).val at e
        rw [veq q] at e
        have q' := congrArg Fin.val e
        have low := extra_outside i.val b
        have high := grid_inside q.val.1 q.val.2
        omega
      · have e := congrArg (fun z : Q=>z.val.val) eq
        change extra i.val b=extra j.val c at e
        have pair : (i.val,b)=(j.val,c) := extra_inj e
        have a : i=j := Subtype.ext (congrArg Prod.fst pair)
        have d : b=c := congrArg Prod.snd pair
        exact congrArg Sum.inr (Prod.ext a d)
    have l := Nat.card_le_card_of_injective take into
    rw [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_bool] at l
    exact ⟨u,(show 27≤A.card+Good.card*2 by omega).trans l⟩

theorem no_four_split (S : Finset V) (small : S.card≤4) :
    ¬WellSplit (univ \ S) := by
  intro y
  obtain ⟨u,l⟩ := giant_four S small
  have p := y u
  have k : ((univ : Finset V) \ S).card≤52 := by simpa using card_le_univ ((univ : Finset V) \ S)
  omega

theorem splitting_ge_five : 5≤splitting := by
  let A : Set ℕ := {n | ∃ S : Finset V,S.card=n ∧ WellSplit (univ \ S)}
  have non : A.Nonempty := ⟨52,(univ : Finset V),by decide,by
    intro x
    have p := x.prop
    simp at p⟩
  obtain ⟨S,size,yes⟩ := Nat.sInf_mem (s:=A) non
  change S.card=splitting at size
  by_contra! h
  exact no_four_split S (by omega) yes

theorem both_rows_false :
    G.Connected ∧ (∀ v : V,Even (G.degree v)) ∧
    CubicAttachment.PlanarTheorem.HasIndependentEdgeDrawing G ∧
    ¬splitting≤3*G.cliqueNum-3 ∧ ¬splitting≤2*G.cliqueNum := by
  refine ⟨connected,even_degree,planar,?_⟩
  have h := clique_cap
  have q := splitting_ge_five
  omega

#print axioms both_rows_false
end EulerianGrid
