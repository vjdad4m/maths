import NineteenBridgeAmbientData

namespace CubicAttachment.NineteenBridge
open Finset SimpleGraph CubicLocalCut
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem check_cubic0 : ∀ w,(ambient 0).degree w=3 := by decide
theorem check_tri0 : ∀ a b : X,(ambient 0).Adj a b→(ambMasks 0 a &&& ambMasks 0 b)=0 := by decide
theorem check_parent0 : ∀ a : X,a≠0→(ambient 0).Adj a (ambParent 0 a) ∧ ambLevel 0 (ambParent 0 a)<ambLevel 0 a := by decide
theorem check_exit0 : crossing (ambient 0) piece=1 := by decide
theorem check_inside0 : ∀ a b : W,(ambient 0).Adj (inside a).val (inside b).val ↔ (model 0).Adj a b := by decide
theorem check_cubic1 : ∀ w,(ambient 1).degree w=3 := by decide
theorem check_tri1 : ∀ a b : X,(ambient 1).Adj a b→(ambMasks 1 a &&& ambMasks 1 b)=0 := by decide
theorem check_parent1 : ∀ a : X,a≠0→(ambient 1).Adj a (ambParent 1 a) ∧ ambLevel 1 (ambParent 1 a)<ambLevel 1 a := by decide
theorem check_exit1 : crossing (ambient 1) piece=1 := by decide
theorem check_inside1 : ∀ a b : W,(ambient 1).Adj (inside a).val (inside b).val ↔ (model 1).Adj a b := by decide
theorem check_cubic2 : ∀ w,(ambient 2).degree w=3 := by decide
theorem check_tri2 : ∀ a b : X,(ambient 2).Adj a b→(ambMasks 2 a &&& ambMasks 2 b)=0 := by decide
theorem check_parent2 : ∀ a : X,a≠0→(ambient 2).Adj a (ambParent 2 a) ∧ ambLevel 2 (ambParent 2 a)<ambLevel 2 a := by decide
theorem check_exit2 : crossing (ambient 2) piece=1 := by decide
theorem check_inside2 : ∀ a b : W,(ambient 2).Adj (inside a).val (inside b).val ↔ (model 2).Adj a b := by decide

end CubicAttachment.NineteenBridge
