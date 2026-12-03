import SmallCappedGraph
import AttachmentDrawing
import PlanarTheorem

namespace SmallCapped
open SimpleGraph Finset PlanarCertificates PlaneDiagram CubicAttachment
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

private def lookup (a b : V) : E :=
  ((List.finRange 84).find? fun i=>edge i==(a,b) || edge i==(b,a)).getD 0

private theorem cover_ok : ∀ a b : V,G.Adj a b →
    edge (lookup a b)=(a,b) ∨ edge (lookup a b)=(b,a) := by
  intro a
  fin_cases a <;> decide +kernel

private theorem unique_edges : Function.Injective (PlanarCertificates.ends edge) := by
  intro i
  fin_cases i <;> decide +kernel
private theorem nondeg :
    ∀ i x,x∉PlanarCertificates.ends edge i → zDet SmallCapped.pos (edge i).1 (edge i).2 x≠0 := by
  intro i
  fin_cases i <;> decide +kernel
private theorem sep : ∀ i j,Disjoint (PlanarCertificates.ends edge i) (PlanarCertificates.ends edge j) →
    ZSide SmallCapped.pos edge i j ∨ ZSide SmallCapped.pos edge j i := by
  intro i
  fin_cases i <;> decide +kernel

theorem planar : PlanarTheorem.HasIndependentEdgeDrawing G :=
  ⟨_,drawingOfInteger G SmallCapped.pos edge (fun a b h=>⟨lookup a b,cover_ok a b h⟩)
    (by decide +kernel) unique_edges nondeg sep (by decide +kernel)⟩

#print axioms planar
end SmallCapped
