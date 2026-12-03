import NineteenBridgeAmbientData

namespace CubicAttachment.NineteenBridge
open Finset SimpleGraph CubicLocalCut
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem check_cubic12 : ∀ w,(ambient 12).degree w=3 := by decide
theorem check_tri12 : ∀ a b : X,(ambient 12).Adj a b→(ambMasks 12 a &&& ambMasks 12 b)=0 := by decide
theorem check_parent12 : ∀ a : X,a≠0→(ambient 12).Adj a (ambParent 12 a) ∧ ambLevel 12 (ambParent 12 a)<ambLevel 12 a := by decide
theorem check_exit12 : crossing (ambient 12) piece=1 := by decide
theorem check_inside12 : ∀ a b : W,(ambient 12).Adj (inside a).val (inside b).val ↔ (model 12).Adj a b := by decide
theorem check_cubic13 : ∀ w,(ambient 13).degree w=3 := by decide
theorem check_tri13 : ∀ a b : X,(ambient 13).Adj a b→(ambMasks 13 a &&& ambMasks 13 b)=0 := by decide
theorem check_parent13 : ∀ a : X,a≠0→(ambient 13).Adj a (ambParent 13 a) ∧ ambLevel 13 (ambParent 13 a)<ambLevel 13 a := by decide
theorem check_exit13 : crossing (ambient 13) piece=1 := by decide
theorem check_inside13 : ∀ a b : W,(ambient 13).Adj (inside a).val (inside b).val ↔ (model 13).Adj a b := by decide
theorem check_cubic14 : ∀ w,(ambient 14).degree w=3 := by decide
theorem check_tri14 : ∀ a b : X,(ambient 14).Adj a b→(ambMasks 14 a &&& ambMasks 14 b)=0 := by decide
theorem check_parent14 : ∀ a : X,a≠0→(ambient 14).Adj a (ambParent 14 a) ∧ ambLevel 14 (ambParent 14 a)<ambLevel 14 a := by decide
theorem check_exit14 : crossing (ambient 14) piece=1 := by decide
theorem check_inside14 : ∀ a b : W,(ambient 14).Adj (inside a).val (inside b).val ↔ (model 14).Adj a b := by decide

end CubicAttachment.NineteenBridge
