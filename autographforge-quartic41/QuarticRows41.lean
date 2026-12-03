import QuarticSupport41
namespace Quartic41
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0

def classOf (d : V) : Nat :=
  match d.val with
  | 0 => 0
  | 1 | 4 | 10 | 16 | 18 | 23 | 25 | 31 | 37 | 40 => 1
  | 2 | 5 | 8 | 9 | 20 | 21 | 32 | 33 | 36 | 39 => 2
  | 3 | 7 | 11 | 12 | 13 | 28 | 29 | 30 | 34 | 38 => 3
  | _ => 4

def coeffs : Nat→Nat→ℤ
  | 0, 0 => 1
  | 1, 0 => 5
  | 1, 1 => 1
  | 2, 0 => 35
  | 2, 1 => 10
  | 2, 2 => 3
  | 2, 3 => 2
  | 2, 4 => 4
  | 3, 0 => 275
  | 3, 1 => 114
  | 3, 2 => 66
  | 3, 3 => 52
  | 3, 4 => 78
  | 4, 0 => 2515
  | 4, 1 => 1459
  | 4, 2 => 1130
  | 4, 3 => 984
  | 4, 4 => 1238
  | 5, 0 => 27165
  | 5, 1 => 20120
  | 5, 2 => 17861
  | 5, 3 => 16510
  | 5, 4 => 18730
  | _, _ => 0

def mass (n : Nat) (d : V) : ℤ := coeffs n (classOf d)

theorem mass_zero (d : V) : mass 0 d=delta d := (by decide +kernel : ∀ i : V,mass 0 i=delta i) d
theorem mass_one (d : V) : mass 1 d=(if d=0 then 5 else if d∈S then 1 else 0) :=
  (by decide +kernel : ∀ i : V,mass 1 i=(if i=0 then 5 else if i∈S then 1 else 0)) d

theorem annihilator (d : V) :
    -mass 5 d+34*mass 4 d-405*mass 3 d+2057*mass 2 d-3886*mass 1 d+465*mass 0 d=0 :=
  (by decide +kernel : ∀ i : V,
    -mass 5 i+34*mass 4 i-405*mass 3 i+2057*mass 2 i-3886*mass 1 i+465*mass 0 i=0) d

end Quartic41
