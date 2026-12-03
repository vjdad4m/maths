import NineteenBridgeAmbientData

namespace CubicAttachment.NineteenBridge
open Finset SimpleGraph CubicLocalCut
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem check_cubic21 : ∀ w,(ambient 21).degree w=3 := by decide
theorem check_tri21 : ∀ a b : X,(ambient 21).Adj a b→(ambMasks 21 a &&& ambMasks 21 b)=0 := by decide
theorem check_parent21 : ∀ a : X,a≠0→(ambient 21).Adj a (ambParent 21 a) ∧ ambLevel 21 (ambParent 21 a)<ambLevel 21 a := by decide
theorem check_exit21 : crossing (ambient 21) piece=1 := by decide
theorem check_inside21 : ∀ a b : W,(ambient 21).Adj (inside a).val (inside b).val ↔ (model 21).Adj a b := by decide
theorem check_cubic22 : ∀ w,(ambient 22).degree w=3 := by decide
theorem check_tri22 : ∀ a b : X,(ambient 22).Adj a b→(ambMasks 22 a &&& ambMasks 22 b)=0 := by decide
theorem check_parent22 : ∀ a : X,a≠0→(ambient 22).Adj a (ambParent 22 a) ∧ ambLevel 22 (ambParent 22 a)<ambLevel 22 a := by decide
theorem check_exit22 : crossing (ambient 22) piece=1 := by decide
theorem check_inside22 : ∀ a b : W,(ambient 22).Adj (inside a).val (inside b).val ↔ (model 22).Adj a b := by decide
theorem check_cubic23 : ∀ w,(ambient 23).degree w=3 := by decide
theorem check_tri23 : ∀ a b : X,(ambient 23).Adj a b→(ambMasks 23 a &&& ambMasks 23 b)=0 := by decide
theorem check_parent23 : ∀ a : X,a≠0→(ambient 23).Adj a (ambParent 23 a) ∧ ambLevel 23 (ambParent 23 a)<ambLevel 23 a := by decide
theorem check_exit23 : crossing (ambient 23) piece=1 := by decide
theorem check_inside23 : ∀ a b : W,(ambient 23).Adj (inside a).val (inside b).val ↔ (model 23).Adj a b := by decide

end CubicAttachment.NineteenBridge
