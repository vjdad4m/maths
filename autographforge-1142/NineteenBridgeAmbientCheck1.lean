import NineteenBridgeAmbientData

namespace CubicAttachment.NineteenBridge
open Finset SimpleGraph CubicLocalCut
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem check_cubic3 : ∀ w,(ambient 3).degree w=3 := by decide
theorem check_tri3 : ∀ a b : X,(ambient 3).Adj a b→(ambMasks 3 a &&& ambMasks 3 b)=0 := by decide
theorem check_parent3 : ∀ a : X,a≠0→(ambient 3).Adj a (ambParent 3 a) ∧ ambLevel 3 (ambParent 3 a)<ambLevel 3 a := by decide
theorem check_exit3 : crossing (ambient 3) piece=1 := by decide
theorem check_inside3 : ∀ a b : W,(ambient 3).Adj (inside a).val (inside b).val ↔ (model 3).Adj a b := by decide
theorem check_cubic4 : ∀ w,(ambient 4).degree w=3 := by decide
theorem check_tri4 : ∀ a b : X,(ambient 4).Adj a b→(ambMasks 4 a &&& ambMasks 4 b)=0 := by decide
theorem check_parent4 : ∀ a : X,a≠0→(ambient 4).Adj a (ambParent 4 a) ∧ ambLevel 4 (ambParent 4 a)<ambLevel 4 a := by decide
theorem check_exit4 : crossing (ambient 4) piece=1 := by decide
theorem check_inside4 : ∀ a b : W,(ambient 4).Adj (inside a).val (inside b).val ↔ (model 4).Adj a b := by decide
theorem check_cubic5 : ∀ w,(ambient 5).degree w=3 := by decide
theorem check_tri5 : ∀ a b : X,(ambient 5).Adj a b→(ambMasks 5 a &&& ambMasks 5 b)=0 := by decide
theorem check_parent5 : ∀ a : X,a≠0→(ambient 5).Adj a (ambParent 5 a) ∧ ambLevel 5 (ambParent 5 a)<ambLevel 5 a := by decide
theorem check_exit5 : crossing (ambient 5) piece=1 := by decide
theorem check_inside5 : ∀ a b : W,(ambient 5).Adj (inside a).val (inside b).val ↔ (model 5).Adj a b := by decide

end CubicAttachment.NineteenBridge
