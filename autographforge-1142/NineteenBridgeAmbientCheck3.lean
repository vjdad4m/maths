import NineteenBridgeAmbientData

namespace CubicAttachment.NineteenBridge
open Finset SimpleGraph CubicLocalCut
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem check_cubic9 : ∀ w,(ambient 9).degree w=3 := by decide
theorem check_tri9 : ∀ a b : X,(ambient 9).Adj a b→(ambMasks 9 a &&& ambMasks 9 b)=0 := by decide
theorem check_parent9 : ∀ a : X,a≠0→(ambient 9).Adj a (ambParent 9 a) ∧ ambLevel 9 (ambParent 9 a)<ambLevel 9 a := by decide
theorem check_exit9 : crossing (ambient 9) piece=1 := by decide
theorem check_inside9 : ∀ a b : W,(ambient 9).Adj (inside a).val (inside b).val ↔ (model 9).Adj a b := by decide
theorem check_cubic10 : ∀ w,(ambient 10).degree w=3 := by decide
theorem check_tri10 : ∀ a b : X,(ambient 10).Adj a b→(ambMasks 10 a &&& ambMasks 10 b)=0 := by decide
theorem check_parent10 : ∀ a : X,a≠0→(ambient 10).Adj a (ambParent 10 a) ∧ ambLevel 10 (ambParent 10 a)<ambLevel 10 a := by decide
theorem check_exit10 : crossing (ambient 10) piece=1 := by decide
theorem check_inside10 : ∀ a b : W,(ambient 10).Adj (inside a).val (inside b).val ↔ (model 10).Adj a b := by decide
theorem check_cubic11 : ∀ w,(ambient 11).degree w=3 := by decide
theorem check_tri11 : ∀ a b : X,(ambient 11).Adj a b→(ambMasks 11 a &&& ambMasks 11 b)=0 := by decide
theorem check_parent11 : ∀ a : X,a≠0→(ambient 11).Adj a (ambParent 11 a) ∧ ambLevel 11 (ambParent 11 a)<ambLevel 11 a := by decide
theorem check_exit11 : crossing (ambient 11) piece=1 := by decide
theorem check_inside11 : ∀ a b : W,(ambient 11).Adj (inside a).val (inside b).val ↔ (model 11).Adj a b := by decide

end CubicAttachment.NineteenBridge
