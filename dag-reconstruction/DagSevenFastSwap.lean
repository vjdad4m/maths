import DagSevenLocalMinimum

open DagPathSquare
namespace DagSeven

/-- Precomputed masks separate unaffected, incoming, and outgoing arc bits
when two consecutive topological positions are exchanged. -/
def fastSwapNat (m : ℕ) (i : Fin 6) : ℕ :=
  match i.val with
  | 0 => (m &&& 0x1e7321) ||| ((m &&& 0x0) <<< 0) ||| ((m &&& 0x0) >>> 0) |||
      ((m &&& 0x844a) <<< 1) ||| ((m &&& 0x10894) >>> 1)
  | 1 => (m &&& 0x1ce64c) ||| ((m &&& 0x1) <<< 1) ||| ((m &&& 0x2) >>> 1) |||
      ((m &&& 0x10890) <<< 1) ||| ((m &&& 0x21120) >>> 1)
  | 2 => (m &&& 0x19cce1) ||| ((m &&& 0x6) <<< 2) ||| ((m &&& 0x18) >>> 2) |||
      ((m &&& 0x21100) <<< 1) ||| ((m &&& 0x42200) >>> 1)
  | 3 => (m &&& 0x139e07) ||| ((m &&& 0x38) <<< 3) ||| ((m &&& 0x1c0) >>> 3) |||
      ((m &&& 0x42000) <<< 1) ||| ((m &&& 0x84000) >>> 1)
  | 4 => (m &&& 0x7c03f) ||| ((m &&& 0x3c0) <<< 4) ||| ((m &&& 0x3c00) >>> 4) |||
      ((m &&& 0x80000) <<< 1) ||| ((m &&& 0x100000) >>> 1)
  | 5 => (m &&& 0x1003ff) ||| ((m &&& 0x7c00) <<< 5) ||| ((m &&& 0xf8000) >>> 5) |||
      ((m &&& 0x0) <<< 1) ||| ((m &&& 0x0) >>> 1)
  | _ => m

def fastSwapMask (m : Mask) (i : Fin 6) : Mask :=
  Fin.ofNat (2^21) (fastSwapNat m.val i)

theorem graph_as_testBit (m : Mask) (a b : Fin 7) :
    graph m a b = if a<b then m.val.testBit (b.val*(b.val-1)/2+a.val) else false := rfl

theorem swap_mask_of_nat_value (m : Mask) (i : Fin 6) :
    (fastSwapMask m i).val = (fastSwapNat m.val i)%(2^21) := rfl

end DagSeven
