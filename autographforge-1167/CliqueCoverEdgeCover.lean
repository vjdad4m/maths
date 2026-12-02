import RainbowClique
import PlanarAllOrders

/-! On triangle-free graphs with no isolated vertices, edge covers and
vertex clique covers have the same minimum size. -/
namespace CubicAttachment.CliqueCoverEdgeCover
open Finset SimpleGraph MatchingTotal SharpCoverTranslation
open scoped Sym2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem pair_in_edges {a b : V} (h : G.Adj a b) : ({a,b}:Finset V)∈edges G :=
  mem_image.mpr ⟨s(a,b),G.mem_edgeFinset.mpr h,Sym2.toFinset_mk_eq⟩

theorem to_edge_cover
    (tri : ∀ a b c,G.Adj a b → G.Adj a c → ¬G.Adj b c)
    (hi : ∀ a,∃ b,G.Adj a b) {C : Family V}
    (hc : RainbowClique.CliqueCover G C) :
    ∃ E : Family V,EdgeCover G E ∧ E.card≤C.card := by
  classical
  let T := C.filter Finset.Nonempty
  have pick (U : T) : ∃ e∈edges G,U.val⊆e := by
    obtain ⟨u,hu⟩ := (mem_filter.mp U.prop).2
    have cl := hc.1 U.val (mem_filter.mp U.prop).1
    by_cases two : ∃ v∈U.val,v≠u
    · obtain ⟨v,hv,vu⟩ := two
      have uv := cl u hu v hv vu.symm
      refine ⟨{u,v},pair_in_edges G uv,?_⟩
      intro w hw
      by_cases wu : w=u
      · exact mem_insert.mpr (Or.inl wu)
      · by_cases wv : w=v
        · exact mem_insert.mpr (Or.inr (mem_singleton.mpr wv))
        · exact False.elim (tri u v w uv (cl u hu w hw (fun e=>wu e.symm)) (cl v hv w hw (fun e=>wv e.symm)))
    · obtain ⟨v,uv⟩ := hi u
      refine ⟨{u,v},pair_in_edges G uv,?_⟩
      intro w hw
      have eq : w=u := by_contra (fun he=>two ⟨w,hw,he⟩)
      exact mem_insert.mpr (Or.inl eq)
  choose e he hc' using pick
  let E := T.attach.image e
  have sub : E⊆edges G := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact he u
  have covers (v : V) : ∃ q∈E,v∈q := by
    obtain ⟨u,hu,vu⟩ := hc.2 v
    let x : T := ⟨u,mem_filter.mpr ⟨hu,⟨v,vu⟩⟩⟩
    exact ⟨e x,mem_image_of_mem _ (mem_attach _ _),hc' x vu⟩
  have card : E.card≤C.card := by
    have h : E.card≤T.attach.card := card_image_le
    rw [card_attach] at h
    exact h.trans (card_le_card (filter_subset _ _))
  exact ⟨E,⟨sub,covers⟩,card⟩

theorem to_clique_cover {E : Family V} (he : EdgeCover G E) : RainbowClique.CliqueCover G E := by
  refine ⟨?_,he.2⟩
  intro u hu a ha b hb ab
  obtain ⟨p,hp,rfl⟩ := mem_image.mp (he.1 hu)
  induction p using Sym2.inductionOn with
  | _ x y =>
    rw [Sym2.toFinset_mk_eq] at ha hb
    obtain X|X : a=x ∨ a=y := by simpa using ha
    all_goals
      obtain Y|Y : b=x ∨ b=y := by simpa using hb
    · exact (ab (X.trans Y.symm)).elim
    · rw [X,Y]; exact G.mem_edgeFinset.mp hp
    · rw [X,Y]; exact (G.mem_edgeFinset.mp hp).symm
    · exact (ab (X.trans Y.symm)).elim

noncomputable def cliqueNumber : ℕ := sInf {n | ∃ C : Family V,RainbowClique.CliqueCover G C ∧ C.card=n}
noncomputable def edgeCoverNumber : ℕ := sInf {n | ∃ C : Family V,EdgeCover G C ∧ C.card=n}

theorem equal_numbers (tri : ∀ a b c,G.Adj a b → G.Adj a c → ¬G.Adj b c)
    (hi : ∀ a,∃ b,G.Adj a b) : cliqueNumber G=edgeCoverNumber G := by
  have e : EdgeCover G (edges G) := ⟨subset_rfl,fun x=>by
    obtain ⟨y,h⟩ := hi x
    exact ⟨{x,y},pair_in_edges G h,mem_insert_self _ _⟩⟩
  have minE : ∃ E : Family V,EdgeCover G E ∧ E.card=edgeCoverNumber G :=
    Nat.sInf_mem (s:={n | ∃ C : Family V,EdgeCover G C ∧ C.card=n})
      ⟨_,edges G,e,rfl⟩
  have minC : ∃ C : Family V,RainbowClique.CliqueCover G C ∧ C.card=cliqueNumber G :=
    Nat.sInf_mem (s:={n | ∃ C : Family V,RainbowClique.CliqueCover G C ∧ C.card=n})
      ⟨_,edges G,to_clique_cover G e,rfl⟩
  obtain ⟨E,hE,qE⟩ := minE
  obtain ⟨C,hC,qC⟩ := minC
  have d : cliqueNumber G≤E.card :=
    Nat.sInf_le (s:={n | ∃ C : Family V,RainbowClique.CliqueCover G C ∧ C.card=n})
      ⟨E,to_clique_cover G hE,rfl⟩
  obtain ⟨E',hE',q⟩ := to_edge_cover G tri hi hC
  have z : edgeCoverNumber G≤E'.card :=
    Nat.sInf_le (s:={n | ∃ C : Family V,EdgeCover G C ∧ C.card=n}) ⟨E',hE',rfl⟩
  exact le_antisymm (qE ▸ d) (qC ▸ z.trans q)

theorem normalized_947_1167 :
    let G := PlanarWitness28.G
    Fintype.card PlanarWitness28.V=28 ∧ G.Connected ∧ (∀ v,G.degree v=3) ∧
    (∀ a b c,G.Adj a b → G.Adj a c → ¬G.Adj b c) ∧
    ProperDrawing.HasGeometricDrawing G ∧ cliqueNumber G=15 ∧
    CubicResidue.Replay ((univ : Finset PlanarWitness28.V).val.map (fun v=>G.degree v)) 7 := by
  obtain ⟨n,conn,cub,tri,⟨E,e,es⟩,all,r⟩ := PlanarWitness28.exact_edge_cover_and_residue
  refine ⟨n,conn,cub,tri,ProperDrawing.improve _ (by rw [n]; decide) PlanarTheorem.example_drawn,?_,r⟩
  rw [equal_numbers _ tri (CubicSharpUniversal.incident _ cub)]
  have up : edgeCoverNumber PlanarWitness28.G≤15 :=
    Nat.sInf_le (s:={n | ∃ C : Family PlanarWitness28.V,EdgeCover PlanarWitness28.G C ∧ C.card=n})
      ⟨E,e,es⟩
  obtain ⟨T,ht,tq⟩ := Nat.sInf_mem
    (s:={n | ∃ C : Family PlanarWitness28.V,EdgeCover PlanarWitness28.G C ∧ C.card=n})
    ⟨15,E,e,es⟩
  have low := all T ht
  change T.card=edgeCoverNumber PlanarWitness28.G at tq
  rw [tq] at low
  exact le_antisymm up low

#print axioms equal_numbers
#print axioms normalized_947_1167
end CubicAttachment.CliqueCoverEdgeCover
