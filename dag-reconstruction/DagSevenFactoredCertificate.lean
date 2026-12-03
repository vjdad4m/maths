import DagSevenCertificateCore

open DagPathSquare
namespace DagSeven

/-- Validate the expensive deck lookup once, independently of the
adjacency/permutation check. -/
def ValidPair (m r : Mask) (c : Nat) : Prop :=
  (∀ i,
      mapCode (c >>> 20) (mapCode (c % 2^20) i)=i ∧
      mapCode (c % 2^20) (mapCode (c >>> 20) i)=i) ∧
    ∀ i j,graph m i j=graph r (mapCode (c % 2^20) i) (mapCode (c % 2^20) j)

instance (m r : Mask) (c : Nat) : Decidable (ValidPair m r c) := by
  unfold ValidPair
  infer_instance

theorem iso_of_valid_pair {m r : Mask} {c : Nat} (h : ValidPair m r c) :
    Iso (graph m) (graph r) :=
  ⟨⟨mapCode (c%2^20),mapCode (c>>>20),fun i=>(h.1 i).1,fun i=>(h.1 i).2⟩,h.2⟩

theorem factored_cert_iso {m r : Mask} {c : Nat} {tag : DagSix.Mask→Nat}
    {bucket : Nat→Nat} {fuel : Nat} (t : ∀ i,tag i=tagAt i)
    (lookup : decode bucket fuel (quickKey tag (graph m))=r)
    (valid : ValidPair m r c) :
    Iso (graph m) (graph (decode bucket fuel (key (graph m)))) := by
  rw [←quickKey_eq (graph_forward _) (fun _=>t _),lookup]
  exact iso_of_valid_pair valid

#print axioms factored_cert_iso
end DagSeven
