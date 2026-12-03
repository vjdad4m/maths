import NineteenBridgeAmbientData

namespace CubicAttachment.NineteenBridge
open Finset SimpleGraph CubicLocalCut
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem check_cubic27 : ∀ w,(ambient 27).degree w=3 := by decide
theorem check_tri27 : ∀ a b : X,(ambient 27).Adj a b→(ambMasks 27 a &&& ambMasks 27 b)=0 := by decide
theorem check_parent27 : ∀ a : X,a≠0→(ambient 27).Adj a (ambParent 27 a) ∧ ambLevel 27 (ambParent 27 a)<ambLevel 27 a := by decide
theorem check_exit27 : crossing (ambient 27) piece=1 := by decide
theorem check_inside27 : ∀ a b : W,(ambient 27).Adj (inside a).val (inside b).val ↔ (model 27).Adj a b := by decide
theorem check_cubic28 : ∀ w,(ambient 28).degree w=3 := by decide
theorem check_tri28 : ∀ a b : X,(ambient 28).Adj a b→(ambMasks 28 a &&& ambMasks 28 b)=0 := by decide
theorem check_parent28 : ∀ a : X,a≠0→(ambient 28).Adj a (ambParent 28 a) ∧ ambLevel 28 (ambParent 28 a)<ambLevel 28 a := by decide
theorem check_exit28 : crossing (ambient 28) piece=1 := by decide
theorem check_inside28 : ∀ a b : W,(ambient 28).Adj (inside a).val (inside b).val ↔ (model 28).Adj a b := by decide

end CubicAttachment.NineteenBridge
