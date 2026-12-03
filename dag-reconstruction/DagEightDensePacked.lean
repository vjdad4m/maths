import DagEightDenseSound

namespace DagEightDense

def storedKey (p : ℕ) : ℕ := p % 2^64
def storedCode (p : ℕ) : ℕ := (p / 2^64)%2^15
def storedPerm (p : ℕ) : ℕ := p / 2^79
def extractRow (r : ℕ) (c : Fin 29) : ℕ := (r >>> (103*c.val)) % 2^103

def PackedValid (lookup : ℕ→ℕ) (a b c : Fin 29) (p : ℕ) : Prop :=
  key (ofMissing a b c)=storedKey p ∧ lookup (storedKey p)=storedCode p ∧
  (∀ i j : Fin 8,mapAt (storedPerm p) i=mapAt (storedPerm p) j → i=j) ∧
  ∀ i j : Fin 8,ofMissing a b c i j=
    graphOfCode (storedCode p) (mapAt (storedPerm p) i) (mapAt (storedPerm p) j)

instance (lookup : ℕ→ℕ) (a b c : Fin 29) (p : ℕ) :
    Decidable (PackedValid lookup a b c p) := by
  unfold PackedValid
  infer_instance

theorem packed_valid {lookup : ℕ→ℕ} {a b c : Fin 29} {p : ℕ}
    (h : PackedValid lookup a b c p) : Verify lookup a b c (storedPerm p) := by
  obtain ⟨eq,e,inj,hit⟩ := h
  refine ⟨inj,fun i j=>?_⟩
  rw [eq,e]
  exact hit i j

end DagEightDense
