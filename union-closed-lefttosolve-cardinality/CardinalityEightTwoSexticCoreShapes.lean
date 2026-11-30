import CardinalityEightTwoSexticQuarticsCore

namespace UnionClosedBoundary.TwoSexticQuartics
open EightOneSeven

def triples : List ℕ := (List.range 256).filter (fun a => width a == 3)

def contained (a d : ℕ) : Bool := a ||| d == d

def allowed6 (d e a : ℕ) : Bool := width a != 6 || a == d || a == e

def twoRootGood (d e r s x y : ℕ) : Bool :=
  let u := x ||| y
  allowed6 d e u && allowed6 d e (u ||| r) && allowed6 d e (u ||| s) &&
    allowed6 d e (u ||| r ||| s)

def exclusive (d e : ℕ) : List ℕ := triples.filter (fun a => contained a d && !(contained a e))

def mixedBoard (d e r s : ℕ) : List ℕ :=
  triples.filter (fun a => (contained a d || contained a e) &&
    a != r && a != s && twoRootGood d e r s a a)

def mixedCap (d e r s : ℕ) : Prop :=
  searchPairedClique (twoRootGood d e r s) 64 13 (mixedBoard d e r s) = false

instance (d e r s : ℕ) : Decidable (mixedCap d e r s) := by unfold mixedCap; infer_instance

def outerQuartics (d e : ℕ) : List ℕ := quarts.filter (fun a => contained a e && !(contained a d))

def innerTriplesForOuterQuartic (d e q : ℕ) : List ℕ :=
  triples.filter (fun a => contained a d && allowed6 d e (a ||| q))

theorem mixedBoard_len (d e r s : ℕ) : (mixedBoard d e r s).length ≤ 64 := by
  have ht : triples.length ≤ 64 := by decide +kernel
  exact (List.length_filter_le ..).trans ht

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem mixed_95 : ∀ r ∈ exclusive 63 95, ∀ s ∈ exclusive 95 63,
    allowed6 63 95 (r ||| s) = true → mixedCap 63 95 r s := by decide +kernel

theorem mixed_207 : ∀ r ∈ exclusive 63 207, ∀ s ∈ exclusive 207 63,
    allowed6 63 207 (r ||| s) = true → mixedCap 63 207 r s := by decide +kernel

theorem outer_95 :
    (∀ q ∈ outerQuartics 63 95, (innerTriplesForOuterQuartic 63 95 q).length ≤ 14) ∧
    (∀ q ∈ outerQuartics 95 63, (innerTriplesForOuterQuartic 95 63 q).length ≤ 14) := by decide +kernel

theorem outer_207 :
    (∀ q ∈ outerQuartics 63 207, (innerTriplesForOuterQuartic 63 207 q).length ≤ 14) ∧
    (∀ q ∈ outerQuartics 207 63, (innerTriplesForOuterQuartic 207 63 q).length ≤ 14) := by decide +kernel

#print axioms mixed_95
#print axioms mixed_207
#print axioms outer_95
#print axioms outer_207
end UnionClosedBoundary.TwoSexticQuartics
