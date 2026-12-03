import EulerianDiameterSharp
import EulerianTriameterBounds

namespace EulerianDiameter.SquareChain
open SimpleGraph Finset
open private walk_coord from EulerianDiameterSharp

theorem triameter_exact (t : ℕ) (pos : 0<t) : triameter (graph t)=4*t := by
  have B := row5254 (graph t) (connected t) (even_degree t)
  rw [order] at B
  apply le_antisymm (by omega)
  let a : V t := spine 0
  let b : V t := spine (Fin.last t)
  let c : V t := branch ⟨0,pos⟩ false
  have ab : a≠b := by
    intro e
    have q := congrArg Fin.val (Sum.inl.inj e)
    change 0=t at q
    omega
  have ac : a≠c := by intro e; unfold a c at e; cases e
  have bc : b≠c := by intro e; unfold b c at e; cases e
  obtain ⟨w,wd⟩ := ((connected t) a b).exists_walk_length_eq_dist
  have h := walk_coord w
  change 2*t≤0+w.length at h
  have C : (graph t).dist a b≤(graph t).dist a c+(graph t).dist b c := by
    rw [dist_comm (u:=b) (v:=c)]
    exact (connected t).dist_triangle
  have L : (graph t).dist a b+(graph t).dist a c+(graph t).dist b c≤
      triameter (graph t) := by
    let score (x y z : V t) := (graph t).dist x y+(graph t).dist x z+(graph t).dist y z
    have hc : c∈((univ : Finset (V t)).erase a).erase b :=
      mem_erase.mpr ⟨bc.symm,mem_erase.mpr ⟨ac.symm,mem_univ c⟩⟩
    have hb : b∈(univ : Finset (V t)).erase a := mem_erase.mpr ⟨ab.symm,mem_univ b⟩
    exact (le_sup (f:=score a b) hc).trans
      ((le_sup (f:=fun y=>((univ.erase a).erase y).sup (score a y)) hb).trans
        (le_sup (f:=fun x=>(univ.erase x).sup fun y=>((univ.erase x).erase y).sup (score x y))
          (mem_univ a)))
  omega

#print axioms triameter_exact
end EulerianDiameter.SquareChain
