import NineteenBridgeAmbientData

namespace CubicAttachment.NineteenBridge
open Finset SimpleGraph CubicLocalCut
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem check_cubic6 : ∀ w,(ambient 6).degree w=3 := by decide
theorem check_tri6 : ∀ a b : X,(ambient 6).Adj a b→(ambMasks 6 a &&& ambMasks 6 b)=0 := by decide
theorem check_parent6 : ∀ a : X,a≠0→(ambient 6).Adj a (ambParent 6 a) ∧ ambLevel 6 (ambParent 6 a)<ambLevel 6 a := by decide
theorem check_exit6 : crossing (ambient 6) piece=1 := by decide
theorem check_inside6 : ∀ a b : W,(ambient 6).Adj (inside a).val (inside b).val ↔ (model 6).Adj a b := by decide
theorem check_cubic7 : ∀ w,(ambient 7).degree w=3 := by decide
theorem check_tri7 : ∀ a b : X,(ambient 7).Adj a b→(ambMasks 7 a &&& ambMasks 7 b)=0 := by decide
theorem check_parent7 : ∀ a : X,a≠0→(ambient 7).Adj a (ambParent 7 a) ∧ ambLevel 7 (ambParent 7 a)<ambLevel 7 a := by decide
theorem check_exit7 : crossing (ambient 7) piece=1 := by decide
theorem check_inside7 : ∀ a b : W,(ambient 7).Adj (inside a).val (inside b).val ↔ (model 7).Adj a b := by decide
theorem check_cubic8 : ∀ w,(ambient 8).degree w=3 := by decide
theorem check_tri8 : ∀ a b : X,(ambient 8).Adj a b→(ambMasks 8 a &&& ambMasks 8 b)=0 := by decide
theorem check_parent8 : ∀ a : X,a≠0→(ambient 8).Adj a (ambParent 8 a) ∧ ambLevel 8 (ambParent 8 a)<ambLevel 8 a := by decide
theorem check_exit8 : crossing (ambient 8) piece=1 := by decide
theorem check_inside8 : ∀ a b : W,(ambient 8).Adj (inside a).val (inside b).val ↔ (model 8).Adj a b := by decide

end CubicAttachment.NineteenBridge
