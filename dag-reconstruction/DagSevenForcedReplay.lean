import DagSevenFactoredCertificate
import DagSevenFastMinimum

open DagPathSquare
namespace DagSeven

/-- Expose a closed numeral to the kernel evaluator before reusing it at
several positions in a certificate. No compiler evaluation is assumed. -/
def forceNat (n : Nat) (f : Nat→Bool) : Bool :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

theorem forceNat_eq (n : Nat) (f : Nat→Bool) : forceNat n f=f n := by
  cases n <;> rfl

def verifyFactored (tag : DagSix.Mask→Nat) (bucket : Nat→Nat) (fuel : Nat)
    (data : Nat) (m : Mask) : Bool :=
  if IsFastMinimum m then
    forceNat (data % 2^21) fun r =>
    forceNat (data >>> 21) fun w =>
      let target : Mask := Fin.ofNat (2^21) r
      decide (decode bucket fuel (quickKey tag (graph m))=target) && decide (ValidPair m target w)
  else true

theorem verifyFactored_sound {tag : DagSix.Mask→Nat} {bucket : Nat→Nat} {fuel data : Nat} {m : Mask}
    (h : verifyFactored tag bucket fuel data m=true) (low : IsFastMinimum m)
    (t : ∀ i,tag i=tagAt i) :
    Iso (graph m) (graph (decode bucket fuel (key (graph m)))) := by
  rw [verifyFactored,if_pos low,forceNat_eq,forceNat_eq] at h
  have lookup := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have valid := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  exact factored_cert_iso t lookup valid

#print axioms verifyFactored_sound
end DagSeven
