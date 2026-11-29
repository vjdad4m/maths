import SmallOrderSpec

namespace UnionClosedBoundary.SmallOrder

structure Profile where
  free : Nat
  oneDep : Nat
  twoDep : Nat
  block2 : Nat
  block3 : Nat
  deriving DecidableEq, Repr

def Profile.size (p : Profile) : Nat :=
  p.free + 2*p.oneDep + 3*p.twoDep + 2*p.block2 + 3*p.block3

def Profile.blocks (p : Profile) : List (List Nat) :=
  List.replicate p.free [1] ++ List.replicate p.oneDep [1,3] ++
    List.replicate p.twoDep [1,3,5] ++ List.replicate p.block2 [3,3] ++
    List.replicate p.block3 [7,7,7]

def placeBlocks (offset : Nat) : List (List Nat) → List Nat
  | [] => []
  | block :: rest => block.map (fun a => a <<< offset) ++ placeBlocks (offset + block.length) rest

def Profile.coreMasks (p : Profile) : List Nat := placeBlocks 0 p.blocks

def profiles (n : Nat) : List Profile :=
  (List.range 4).flatMap fun p =>
    (List.range 3).flatMap fun q =>
      (List.range 4).flatMap fun b =>
        (List.range 3).filterMap fun c =>
          let used := 2*p + 3*q + 2*b + 3*c
          if used ≤ n && p + q != 0 then some ⟨n - used,p,q,b,c⟩ else none

/-- The profile list uses no assumption about the structure of a family:
it contains all nonnegative count vectors with the prescribed size. -/
theorem mem_profiles (n : Nat) (hi : n ≤ 7) (p : Profile)
    (hn : p.size = n) (asym : 1 ≤ p.oneDep + p.twoDep) :
    p ∈ profiles n := by
  rcases p with ⟨s,p,q,b,c⟩
  change s + 2*p + 3*q + 2*b + 3*c = n at hn
  change 1 ≤ p + q at asym
  simp only [profiles,List.mem_flatMap,List.mem_range,List.mem_filterMap]
  refine ⟨p,by omega,q,by omega,b,by omega,c,by omega,?_⟩
  have h : 2*p + 3*q + 2*b + 3*c ≤ n := by omega
  have a : p + q ≠ 0 := by omega
  have e : n - (2*p + 3*q + 2*b + 3*c) = s := by omega
  simp [h,a,e]
  omega

#print axioms mem_profiles
end UnionClosedBoundary.SmallOrder
