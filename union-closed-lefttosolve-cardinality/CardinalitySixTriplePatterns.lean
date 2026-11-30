import CardinalityElevenSixLargeBlock
import CardinalityElevenLPFast
import CardinalityFixedUpperTransport

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 45000
set_option maxHeartbeats 30000000

def sixTripleMask : ℕ := 32317006071311007298962968279540718385743779249013532025977814927265418155473863564923148252728620067025631888179711202666879006157272580407903395267699928242936908068071859786958233625017789797332918652460948953964804480194713616273729991361881788913500468086159579768785212805915738406575169279010750227176929355638472885818338197298532552611436285739223221139684589265621411795429881725745352373042155029019372094911939568219708728031093207674151149642734301035844922890014906732644428659018194119458953914921762279707711770239162252620232142528441495628852366898725574149215093175790114498607092970031884217673857
theorem sixTripleMask_ok : binaryLPSlots 11 sixLargeShape sixTripleMask := by decide +kernel

def sixTriplePatterns : Array ℕ := #[3901261967,3901262543,3901401231,3901409423,3901410511,3901679759,3903499407,3903507599,3903638159,3937053359,3937053391,3937061583,3937062095,3937331887,3939429071,4008636143]

def sixTripleFixed (p : ℕ) : List (ℕ×Bool) :=
  ((List.range 32).filter (fun a => !(shapeKnown 11 sixLargeShape).contains (2016+a))).map
    (fun a => (2016+a,p.testBit a))

def sixTripleUpper (p : ℕ) : Finset ℕ :=
  (range 32).filter (fun a => p.testBit a=true) |>.image (fun a => 2016+a)

theorem sixTripleFixed_values (p : ℕ) :
    ∀ q∈sixTripleFixed p, q.1.testBit 5=true ∧ (q.1∈sixTripleUpper p ↔ q.2=true) := by
  intro q hq
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
  have al := List.mem_range.mp (List.mem_filter.mp ha).1
  have bit : ∀ a : Fin 32, (2016+a.val).testBit 5=true := by decide +kernel
  refine ⟨bit ⟨a,al⟩,?_⟩
  simp only [sixTripleUpper, mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨b,⟨_,hb⟩,eq⟩
    obtain rfl : b=a := by omega
    exact hb
  · exact fun hb => ⟨a,⟨al,hb⟩,rfl⟩

#print axioms sixTripleFixed_values
end UnionClosedBoundary.FiniteMask
