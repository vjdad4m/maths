import NineteenBridgeAmbient
import AttachmentDrawing
import PlanarTheorem

namespace CubicAttachment.NineteenBridge
open Finset SimpleGraph PlanarCertificates PlaneDiagram
set_option maxHeartbeats 0
set_option maxRecDepth 35000


private def p0 : X→ℤ×ℤ := ![(-19998, -6813),(7139, -4349),(8981, -4966),(8985, -5581),(12076, -6817),(8366, -3103),(8367, -3727),(10223, -6195),(6530, -3715),(-16299, -3110),(-1487, 4305),(-5811, 6770),(-3342, 5537),(-6426, 5529),(-5197, 8003),(-5816, 4907),(-4570, 7370),(5292, -2499),(-873, 3678),(4063, -1867),(-871, 2436),(-1491, 1204),(-3348, -1265),(350, -25),(-264, 1204),(-872, 585),(-2727, -643),(-889, 3065)]
private def e0 : Fin 42→X×X := ![(0, 3),(0, 4),(0, 8),(1, 2),(1, 5),(1, 8),(2, 3),(2, 6),(3, 7),(4, 5),(4, 7),(5, 6),(6, 7),(8, 17),(9, 13),(9, 14),(9, 17),(10, 15),(10, 16),(10, 18),(11, 12),(11, 13),(11, 14),(12, 15),(12, 16),(13, 15),(14, 16),(17, 18),(18, 27),(19, 22),(19, 23),(19, 27),(20, 21),(20, 24),(20, 27),(21, 22),(21, 25),(22, 26),(23, 24),(23, 26),(24, 25),(25, 26)]
private def lookup0 (a b : X) : Fin 42 :=
  ((List.finRange 42).find? fun j=>e0 j==(a,b) || e0 j==(b,a)).getD 0
private theorem ck0 : ∀ a b : X,(ambient 0).Adj a b→
    e0 (lookup0 a b)=(a,b) ∨ e0 (lookup0 a b)=(b,a) := by decide
theorem ambient_planar0 : PlanarTheorem.HasIndependentEdgeDrawing (ambient 0) :=
  ⟨_,drawingOfInteger _ p0 e0 (fun a b h=>⟨lookup0 a b,ck0 a b h⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private def p1 : X→ℤ×ℤ := ![(-20007, -6957),(7724, -4425),(9596, -5063),(9606, -5691),(12747, -6961),(8987, -3172),(8986, -3794),(10877, -6331),(7084, -3798),(-16227, -3171),(-4873, 8175),(-2352, 4380),(-4887, 6270),(-7409, 5655),(-6150, 6909),(-4244, 5013),(-4263, 6911),(5836, -2536),(4568, -1918),(-7394, -1285),(1420, -16),(-2370, 3750),(-3633, 2507),(-1106, 1229),(-483, 611),(-1731, 2504),(-2361, 1858),(2055, -642)]
private def e1 : Fin 42→X×X := ![(0, 3),(0, 4),(0, 8),(1, 2),(1, 5),(1, 8),(2, 3),(2, 6),(3, 7),(4, 5),(4, 7),(5, 6),(6, 7),(8, 17),(9, 13),(9, 17),(9, 18),(10, 14),(10, 16),(10, 17),(11, 15),(11, 16),(11, 18),(12, 14),(12, 15),(12, 16),(13, 14),(13, 15),(18, 27),(19, 22),(19, 23),(19, 27),(20, 21),(20, 24),(20, 27),(21, 22),(21, 25),(22, 26),(23, 24),(23, 26),(24, 25),(25, 26)]
private def lookup1 (a b : X) : Fin 42 :=
  ((List.finRange 42).find? fun j=>e1 j==(a,b) || e1 j==(b,a)).getD 0
private theorem ck1 : ∀ a b : X,(ambient 1).Adj a b→
    e1 (lookup1 a b)=(a,b) ∨ e1 (lookup1 a b)=(b,a) := by decide
theorem ambient_planar1 : PlanarTheorem.HasIndependentEdgeDrawing (ambient 1) :=
  ⟨_,drawingOfInteger _ p1 e1 (fun a b h=>⟨lookup1 a b,ck1 a b h⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private def p2 : X→ℤ×ℤ := ![(-19996, -7505),(9934, -4782),(11992, -5465),(11973, -6148),(15377, -7515),(11293, -3428),(11296, -4096),(13336, -6823),(9249, -4103),(-15918, -3421),(7208, -2058),(-10463, 2007),(4488, 661),(-11838, -695),(-9784, -1392),(-11155, 657),(-10469, -19),(7903, -2736),(2458, 2692),(-9103, 3378),(405, 4736),(-3670, 8832),(-5032, 7460),(-2315, 6092),(-1624, 5414),(-2978, 7453),(-3678, 6783),(1100, 4069)]
private def e2 : Fin 42→X×X := ![(0, 3),(0, 4),(0, 8),(1, 2),(1, 5),(1, 8),(2, 3),(2, 6),(3, 7),(4, 5),(4, 7),(5, 6),(6, 7),(8, 17),(9, 11),(9, 13),(9, 17),(10, 12),(10, 14),(10, 17),(11, 15),(11, 18),(12, 16),(12, 18),(13, 14),(13, 15),(14, 16),(15, 16),(18, 27),(19, 22),(19, 23),(19, 27),(20, 21),(20, 24),(20, 27),(21, 22),(21, 25),(22, 26),(23, 24),(23, 26),(24, 25),(25, 26)]
private def lookup2 (a b : X) : Fin 42 :=
  ((List.finRange 42).find? fun j=>e2 j==(a,b) || e2 j==(b,a)).getD 0
private theorem ck2 : ∀ a b : X,(ambient 2).Adj a b→
    e2 (lookup2 a b)=(a,b) ∨ e2 (lookup2 a b)=(b,a) := by decide
theorem ambient_planar2 : PlanarTheorem.HasIndependentEdgeDrawing (ambient 2) :=
  ⟨_,drawingOfInteger _ p2 e2 (fun a b h=>⟨lookup2 a b,ck2 a b h⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private def p3 : X→ℤ×ℤ := ![(-20003, -6676),(8587, -4095),(10525, -4730),(10544, -5392),(13780, -6690),(9895, -2776),(9883, -3438),(11842, -6023),(7944, -3438),(-16099, -2774),(5991, -1494),(-4418, 8901),(783, 456),(3377, 1109),(4027, -831),(4027, -177),(2735, 1758),(6639, -2146),(-11545, 1125),(-5709, 6962),(-9609, 2402),(-3112, 3071),(-4403, 5012),(-6346, 5657),(-7652, 4354),(-6364, 3715),(-5055, 4352),(-10255, 1769)]
private def e3 : Fin 42→X×X := ![(0, 3),(0, 4),(0, 8),(1, 2),(1, 5),(1, 8),(2, 3),(2, 6),(3, 7),(4, 5),(4, 7),(5, 6),(6, 7),(8, 17),(9, 11),(9, 14),(9, 17),(10, 13),(10, 14),(10, 17),(11, 16),(11, 18),(12, 15),(12, 16),(12, 18),(13, 15),(13, 16),(14, 15),(18, 27),(19, 22),(19, 23),(19, 27),(20, 21),(20, 24),(20, 27),(21, 22),(21, 25),(22, 26),(23, 24),(23, 26),(24, 25),(25, 26)]
private def lookup3 (a b : X) : Fin 42 :=
  ((List.finRange 42).find? fun j=>e3 j==(a,b) || e3 j==(b,a)).getD 0
private theorem ck3 : ∀ a b : X,(ambient 3).Adj a b→
    e3 (lookup3 a b)=(a,b) ∨ e3 (lookup3 a b)=(b,a) := by decide
theorem ambient_planar3 : PlanarTheorem.HasIndependentEdgeDrawing (ambient 3) :=
  ⟨_,drawingOfInteger _ p3 e3 (fun a b h=>⟨lookup3 a b,ck3 a b h⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end CubicAttachment.NineteenBridge
