import NineteenBridgeAmbientData

namespace CubicAttachment.NineteenBridge
open Finset SimpleGraph CubicLocalCut
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem check_cubic18 : ∀ w,(ambient 18).degree w=3 := by decide
theorem check_tri18 : ∀ a b : X,(ambient 18).Adj a b→(ambMasks 18 a &&& ambMasks 18 b)=0 := by decide
theorem check_parent18 : ∀ a : X,a≠0→(ambient 18).Adj a (ambParent 18 a) ∧ ambLevel 18 (ambParent 18 a)<ambLevel 18 a := by decide
theorem check_exit18 : crossing (ambient 18) piece=1 := by decide
theorem check_inside18 : ∀ a b : W,(ambient 18).Adj (inside a).val (inside b).val ↔ (model 18).Adj a b := by decide
theorem check_cubic19 : ∀ w,(ambient 19).degree w=3 := by decide
theorem check_tri19 : ∀ a b : X,(ambient 19).Adj a b→(ambMasks 19 a &&& ambMasks 19 b)=0 := by decide
theorem check_parent19 : ∀ a : X,a≠0→(ambient 19).Adj a (ambParent 19 a) ∧ ambLevel 19 (ambParent 19 a)<ambLevel 19 a := by decide
theorem check_exit19 : crossing (ambient 19) piece=1 := by decide
theorem check_inside19 : ∀ a b : W,(ambient 19).Adj (inside a).val (inside b).val ↔ (model 19).Adj a b := by decide
theorem check_cubic20 : ∀ w,(ambient 20).degree w=3 := by decide
theorem check_tri20 : ∀ a b : X,(ambient 20).Adj a b→(ambMasks 20 a &&& ambMasks 20 b)=0 := by decide
theorem check_parent20 : ∀ a : X,a≠0→(ambient 20).Adj a (ambParent 20 a) ∧ ambLevel 20 (ambParent 20 a)<ambLevel 20 a := by decide
theorem check_exit20 : crossing (ambient 20) piece=1 := by decide
theorem check_inside20 : ∀ a b : W,(ambient 20).Adj (inside a).val (inside b).val ↔ (model 20).Adj a b := by decide

end CubicAttachment.NineteenBridge
