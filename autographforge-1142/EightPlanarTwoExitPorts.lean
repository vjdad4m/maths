import BridgeShoreSplit
import PlanarTheorem

/-! The two exits of an eight-vertex planar shore cannot use the same vertex. -/
namespace CubicAttachment.BridgeShore
open Finset SimpleGraph CubicLocalCut

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem eight_planar_shore_has_distinct_ports
    (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {A : Finset V} (S : Split G A) (size : (A\S.B).card=8) :
    S.b≠S.outer := by
  intro same
  let C := A\S.B
  let p := S.outer
  let D := C.erase p
  have pC : p∈C := S.portRest
  have pA : p∈A := (mem_sdiff.mp pC).1
  have pB : p∉S.B := (mem_sdiff.mp pC).2
  have aC : S.a∉C := fun h=>(mem_sdiff.mp h).2 S.aB
  have qC : S.exterior∉C := fun h=>S.exteriorOut (mem_sdiff.mp h).1
  have aq : S.a≠S.exterior := fun h=>S.exteriorOut (h ▸ S.subset S.aB)
  have p_a : G.Adj p S.a := by
    change G.Adj S.outer S.a
    rw [←same]
    exact S.bridgeAdj.symm
  have outside (x : V) (xC : x∈C) (y : V) (yC : y∉C) (xy : G.Adj x y) :
      x=p ∧ (y=S.a∨y=S.exterior) := by
    obtain ⟨xA,xB⟩ := mem_sdiff.mp xC
    by_cases yA : y∈A
    · have yB : y∈S.B := by
        by_contra q
        exact yC (mem_sdiff.mpr ⟨yA,q⟩)
      obtain ⟨ya,xb⟩ := S.onlyBridge y yB x xB xy.symm
      exact ⟨xb.trans same,Or.inl ya⟩
    · obtain ⟨xp,yq⟩ := S.onlyExterior x xA y yA xy
      exact ⟨xp,Or.inr yq⟩
  have eqBoundary : boundary G C p={S.a,S.exterior} := by
    ext y
    rw [mem_insert,mem_singleton]
    constructor
    · intro hy
      obtain ⟨na,ny⟩ := mem_sdiff.mp hy
      exact (outside p pC y ny ((G.mem_neighborFinset _ _).mp na)).2
    · rintro (rfl|rfl)
      · exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr p_a,aC⟩
      · exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr S.exteriorAdj,qC⟩
  have e := card_sdiff_add_card_inter (G.neighborFinset p) C
  change (boundary G C p).card+((G.neighborFinset p)∩C).card=G.degree p at e
  rw [eqBoundary,card_pair aq,cub] at e
  have n : ((G.neighborFinset p)∩C).card=1 := by omega
  obtain ⟨z,sz⟩ := Finset.card_eq_one.mp n
  have zN : z∈(G.neighborFinset p)∩C := by rw [sz]; simp
  obtain ⟨zadj,zC⟩ := mem_inter.mp zN
  have pz : G.Adj p z := (G.mem_neighborFinset _ _).mp zadj
  have zD : z∈D := mem_erase.mpr ⟨pz.ne.symm,zC⟩
  have pOut : p∉D := notMem_erase _ _
  have E : exitPairs G D={(z,p)} := by
    ext w
    obtain ⟨x,y⟩ := w
    rw [mem_exitPairs,mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨xD,yD,xy⟩
      obtain ⟨xp,xC⟩ := mem_erase.mp xD
      have yp : y=p := by
        by_cases yc : y∈C
        · by_contra hp
          exact yD (mem_erase.mpr ⟨hp,yc⟩)
        · exact False.elim (xp (outside x xC y yc xy).1)
      subst y
      have xN : x∈(G.neighborFinset p)∩C :=
        mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy.symm,xC⟩
      exact ⟨by simpa [sz] using xN,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨zD,pOut,pz.symm⟩
  have one : crossing G D=1 := by rw [←exit_count G D,E,card_singleton]
  have seven : D.card=7 := by
    change (C.erase p).card=7
    rw [card_erase_of_mem pC,size]
  obtain ⟨f⟩ := PlanarCutBound.seven_cut_subdivision G cub tri seven one
  exact (PlanarTheorem.geometric_exclusion plane).false f

#print axioms eight_planar_shore_has_distinct_ports
end CubicAttachment.BridgeShore
