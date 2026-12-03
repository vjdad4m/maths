import NineteenBridgeAmbientData

namespace CubicAttachment.NineteenBridge
open Finset SimpleGraph CubicLocalCut
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem check_cubic24 : ∀ w,(ambient 24).degree w=3 := by decide
theorem check_tri24 : ∀ a b : X,(ambient 24).Adj a b→(ambMasks 24 a &&& ambMasks 24 b)=0 := by decide
theorem check_parent24 : ∀ a : X,a≠0→(ambient 24).Adj a (ambParent 24 a) ∧ ambLevel 24 (ambParent 24 a)<ambLevel 24 a := by decide
theorem check_exit24 : crossing (ambient 24) piece=1 := by decide
theorem check_inside24 : ∀ a b : W,(ambient 24).Adj (inside a).val (inside b).val ↔ (model 24).Adj a b := by decide
theorem check_cubic25 : ∀ w,(ambient 25).degree w=3 := by decide
theorem check_tri25 : ∀ a b : X,(ambient 25).Adj a b→(ambMasks 25 a &&& ambMasks 25 b)=0 := by decide
theorem check_parent25 : ∀ a : X,a≠0→(ambient 25).Adj a (ambParent 25 a) ∧ ambLevel 25 (ambParent 25 a)<ambLevel 25 a := by decide
theorem check_exit25 : crossing (ambient 25) piece=1 := by decide
theorem check_inside25 : ∀ a b : W,(ambient 25).Adj (inside a).val (inside b).val ↔ (model 25).Adj a b := by decide
theorem check_cubic26 : ∀ w,(ambient 26).degree w=3 := by decide
theorem check_tri26 : ∀ a b : X,(ambient 26).Adj a b→(ambMasks 26 a &&& ambMasks 26 b)=0 := by decide
theorem check_parent26 : ∀ a : X,a≠0→(ambient 26).Adj a (ambParent 26 a) ∧ ambLevel 26 (ambParent 26 a)<ambLevel 26 a := by decide
theorem check_exit26 : crossing (ambient 26) piece=1 := by decide
theorem check_inside26 : ∀ a b : W,(ambient 26).Adj (inside a).val (inside b).val ↔ (model 26).Adj a b := by decide

end CubicAttachment.NineteenBridge
