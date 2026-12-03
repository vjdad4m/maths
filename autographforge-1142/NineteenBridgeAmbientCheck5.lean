import NineteenBridgeAmbientData

namespace CubicAttachment.NineteenBridge
open Finset SimpleGraph CubicLocalCut
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem check_cubic15 : ∀ w,(ambient 15).degree w=3 := by decide
theorem check_tri15 : ∀ a b : X,(ambient 15).Adj a b→(ambMasks 15 a &&& ambMasks 15 b)=0 := by decide
theorem check_parent15 : ∀ a : X,a≠0→(ambient 15).Adj a (ambParent 15 a) ∧ ambLevel 15 (ambParent 15 a)<ambLevel 15 a := by decide
theorem check_exit15 : crossing (ambient 15) piece=1 := by decide
theorem check_inside15 : ∀ a b : W,(ambient 15).Adj (inside a).val (inside b).val ↔ (model 15).Adj a b := by decide
theorem check_cubic16 : ∀ w,(ambient 16).degree w=3 := by decide
theorem check_tri16 : ∀ a b : X,(ambient 16).Adj a b→(ambMasks 16 a &&& ambMasks 16 b)=0 := by decide
theorem check_parent16 : ∀ a : X,a≠0→(ambient 16).Adj a (ambParent 16 a) ∧ ambLevel 16 (ambParent 16 a)<ambLevel 16 a := by decide
theorem check_exit16 : crossing (ambient 16) piece=1 := by decide
theorem check_inside16 : ∀ a b : W,(ambient 16).Adj (inside a).val (inside b).val ↔ (model 16).Adj a b := by decide
theorem check_cubic17 : ∀ w,(ambient 17).degree w=3 := by decide
theorem check_tri17 : ∀ a b : X,(ambient 17).Adj a b→(ambMasks 17 a &&& ambMasks 17 b)=0 := by decide
theorem check_parent17 : ∀ a : X,a≠0→(ambient 17).Adj a (ambParent 17 a) ∧ ambLevel 17 (ambParent 17 a)<ambLevel 17 a := by decide
theorem check_exit17 : crossing (ambient 17) piece=1 := by decide
theorem check_inside17 : ∀ a b : W,(ambient 17).Adj (inside a).val (inside b).val ↔ (model 17).Adj a b := by decide

end CubicAttachment.NineteenBridge
