import HoffmanSingletonPacked

open Finset
namespace HoffmanSingleton
set_option linter.unusedSimpArgs false

def packedOkay (u v : Vertex) : Prop :=
  if u=v then fastCommon u v=7
  else if fastEdge u v then word u.val &&& word v.val=0
  else
    let m := word u.val &&& word v.val
    m.log2<50 ∧ m=2^m.log2

instance (u v : Vertex) : Decidable (packedOkay u v) := by
  unfold packedOkay
  infer_instance

theorem packedOkay_sound {u v : Vertex} (h : packedOkay u v) :
    fastCommon u v=fastExpected u v := by
  by_cases eq : u=v
  · simpa only [packedOkay,fastExpected,if_pos eq] using h
  · by_cases hit : fastEdge u v=true
    · simp only [packedOkay,if_neg eq,if_pos hit] at h
      rw [fastCommon,fastExpected,if_neg eq,if_pos hit,h]
      simp
    · simp only [packedOkay,if_neg eq,if_neg hit] at h
      rw [fastCommon,fastExpected,if_neg eq,if_neg hit,h.2]
      let a : Vertex := ⟨(word u.val &&& word v.val).log2,h.1⟩
      have e : (univ.filter (fun w : Vertex=>(2^(word u.val &&& word v.val).log2).testBit w.val)) =
          {a} := by
        ext w
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Nat.testBit_two_pow,
          decide_eq_true_eq,Finset.mem_singleton]
        exact ⟨fun h=>Fin.ext h.symm,fun h=>(congrArg Fin.val h).symm⟩
      rw [e,Finset.card_singleton]

end HoffmanSingleton
