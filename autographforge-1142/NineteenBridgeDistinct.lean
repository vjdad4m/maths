import NineteenBridgeSignaturePart0
import NineteenBridgeSignaturePart1
import NineteenBridgeSignaturePart2
import NineteenBridgeSignaturePart3
import NineteenBridgeSignaturePart4
import NineteenBridgeSignaturePart5
import NineteenBridgeSignaturePart6
import NineteenBridgeSignaturePart7

namespace CubicAttachment.NineteenBridge
open Finset SimpleGraph
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000


theorem key_values (m : Model) : key m=keys m := by
  fin_cases m
  · exact key0
  · exact key1
  · exact key2
  · exact key3
  · exact key4
  · exact key5
  · exact key6
  · exact key7
  · exact key8
  · exact key9
  · exact key10
  · exact key11
  · exact key12
  · exact key13
  · exact key14
  · exact key15
  · exact key16
  · exact key17
  · exact key18
  · exact key19
  · exact key20
  · exact key21
  · exact key22
  · exact key23
  · exact key24
  · exact key25
  · exact key26
  · exact key27
  · exact key28

private theorem iso_root {m n : Model} (F : model m ≃g model n) : F (root m)=root n := by
  have d := F.degree_eq (root m)
  rw [model_degree,model_degree,if_pos rfl] at d
  by_contra hn
  simp [hn] at d

theorem distinct_models {m n : Model} (ne : m≠n) : IsEmpty (model m ≃g model n) := by
  constructor
  intro F
  have V := CommonNeighbor.rootedSignature_iso F (root m)
  rw [iso_root F] at V
  have K : key m=key n := V
  rw [key_values,key_values] at K
  exact ne ((by decide : Function.Injective keys) K)

#print axioms distinct_models
end CubicAttachment.NineteenBridge
