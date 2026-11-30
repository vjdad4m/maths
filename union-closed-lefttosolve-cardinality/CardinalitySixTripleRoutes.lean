import CardinalitySixTripleAtlasData
import CardinalitySixTriplePatterns

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 47000
set_option maxHeartbeats 26000000

abbrev SixTripleRoute := ℕ × (Fin 16 × MaskRewire 11)

def sixTripleRouteChunk0 : List SixTripleRoute := [
  (3901261967,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
  (3901262543,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
  (3901263023,(1,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10])),
  (3901393103,(1,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10])),
  (3901394063,(1,[0, 1, 4, 2, 3, 5, 6, 7, 8, 9, 10])),
  (3901401231,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
  (3901409423,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
  (3901410511,(4,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
  (3901524143,(1,[0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10])),
  (3901524623,(1,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]))]
theorem sixTripleRouteChunk0_ok : ∀ r∈sixTripleRouteChunk0,
    shapeOrbitValid sixLargeShape r.2.2 ∧ rewireFn r.2.2 (5 : Fin 11)=5 ∧
    (sixTripleUpper r.1).image (rewireMask r.2.2) =
      sixTripleUpper sixTriplePatterns[r.2.1.val] := by
  decide +kernel

def sixTripleRouteChunk1 : List SixTripleRoute := [
  (3901532303,(3,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
  (3901532847,(4,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
  (3901540495,(2,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
  (3901679759,(5,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
  (3903359631,(2,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10])),
  (3903360143,(3,[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10])),
  (3903491247,(4,[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10])),
  (3903499407,(6,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
  (3903507599,(7,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
  (3903629967,(6,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]))]
theorem sixTripleRouteChunk1_ok : ∀ r∈sixTripleRouteChunk1,
    shapeOrbitValid sixLargeShape r.2.2 ∧ rewireFn r.2.2 (5 : Fin 11)=5 ∧
    (sixTripleUpper r.1).image (rewireMask r.2.2) =
      sixTripleUpper sixTriplePatterns[r.2.1.val] := by
  decide +kernel

def sixTripleRouteChunk2 : List SixTripleRoute := [
  (3903638159,(8,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
  (3905456783,(3,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10])),
  (3905457295,(2,[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10])),
  (3905596559,(8,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10])),
  (3905604751,(6,[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10])),
  (3905718991,(4,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10])),
  (3905727119,(7,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10])),
  (3905735311,(6,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
  (3907554959,(5,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10])),
  (3934816431,(2,[0, 1, 4, 2, 3, 5, 6, 7, 8, 9, 10]))]
theorem sixTripleRouteChunk2_ok : ∀ r∈sixTripleRouteChunk2,
    shapeOrbitValid sixLargeShape r.2.2 ∧ rewireFn r.2.2 (5 : Fin 11)=5 ∧
    (sixTripleUpper r.1).image (rewireMask r.2.2) =
      sixTripleUpper sixTriplePatterns[r.2.1.val] := by
  decide +kernel

def sixTripleRouteChunk3 : List SixTripleRoute := [
  (3934816463,(3,[1, 0, 4, 2, 3, 5, 6, 7, 8, 9, 10])),
  (3934948047,(4,[1, 0, 4, 2, 3, 5, 6, 7, 8, 9, 10])),
  (3934955727,(6,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10])),
  (3934963919,(7,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10])),
  (3935086767,(6,[0, 1, 4, 2, 3, 5, 6, 7, 8, 9, 10])),
  (3935094959,(8,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10])),
  (3936914127,(6,[0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10])),
  (3936914607,(6,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10])),
  (3937053359,(9,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
  (3937053391,(10,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]))]
theorem sixTripleRouteChunk3_ok : ∀ r∈sixTripleRouteChunk3,
    shapeOrbitValid sixLargeShape r.2.2 ∧ rewireFn r.2.2 (5 : Fin 11)=5 ∧
    (sixTripleUpper r.1).image (rewireMask r.2.2) =
      sixTripleUpper sixTriplePatterns[r.2.1.val] := by
  decide +kernel

def sixTripleRouteChunk4 : List SixTripleRoute := [
  (3937053871,(10,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10])),
  (3937061583,(11,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
  (3937062063,(11,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10])),
  (3937062095,(12,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
  (3937184431,(10,[0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10])),
  (3937331887,(13,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
  (3939011279,(7,[0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10])),
  (3939011759,(8,[0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10])),
  (3939150543,(11,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10])),
  (3939158735,(12,[1, 0, 4, 2, 3, 5, 6, 7, 8, 9, 10]))]
theorem sixTripleRouteChunk4_ok : ∀ r∈sixTripleRouteChunk4,
    shapeOrbitValid sixLargeShape r.2.2 ∧ rewireFn r.2.2 (5 : Fin 11)=5 ∧
    (sixTripleUpper r.1).image (rewireMask r.2.2) =
      sixTripleUpper sixTriplePatterns[r.2.1.val] := by
  decide +kernel

def sixTripleRouteChunk5 : List SixTripleRoute := [
  (3939159247,(11,[1, 0, 4, 3, 2, 5, 6, 7, 8, 9, 10])),
  (3939281583,(11,[0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10])),
  (3939281615,(12,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10])),
  (3939289807,(11,[1, 0, 4, 2, 3, 5, 6, 7, 8, 9, 10])),
  (3939429071,(14,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
  (3941248687,(13,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10])),
  (3941256911,(14,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10])),
  (3968370863,(3,[0, 1, 4, 2, 3, 5, 6, 7, 8, 9, 10])),
  (3968370895,(2,[1, 0, 4, 2, 3, 5, 6, 7, 8, 9, 10])),
  (3968510159,(8,[0, 1, 4, 2, 3, 5, 6, 7, 8, 9, 10]))]
theorem sixTripleRouteChunk5_ok : ∀ r∈sixTripleRouteChunk5,
    shapeOrbitValid sixLargeShape r.2.2 ∧ rewireFn r.2.2 (5 : Fin 11)=5 ∧
    (sixTripleUpper r.1).image (rewireMask r.2.2) =
      sixTripleUpper sixTriplePatterns[r.2.1.val] := by
  decide +kernel

def sixTripleRouteChunk6 : List SixTripleRoute := [
  (3968518351,(6,[1, 0, 4, 2, 3, 5, 6, 7, 8, 9, 10])),
  (3968634031,(4,[0, 1, 4, 2, 3, 5, 6, 7, 8, 9, 10])),
  (3968641199,(7,[0, 1, 4, 2, 3, 5, 6, 7, 8, 9, 10])),
  (3968649391,(6,[1, 0, 3, 2, 4, 5, 6, 7, 8, 9, 10])),
  (3970468559,(8,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10])),
  (3970469039,(7,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10])),
  (3970608303,(11,[0, 1, 4, 2, 3, 5, 6, 7, 8, 9, 10])),
  (3970616495,(12,[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10])),
  (3970616527,(11,[1, 0, 3, 4, 2, 5, 6, 7, 8, 9, 10])),
  (3970738863,(11,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]))]
theorem sixTripleRouteChunk6_ok : ∀ r∈sixTripleRouteChunk6,
    shapeOrbitValid sixLargeShape r.2.2 ∧ rewireFn r.2.2 (5 : Fin 11)=5 ∧
    (sixTripleUpper r.1).image (rewireMask r.2.2) =
      sixTripleUpper sixTriplePatterns[r.2.1.val] := by
  decide +kernel

def sixTripleRouteChunk7 : List SixTripleRoute := [
  (3970739375,(12,[0, 1, 4, 2, 3, 5, 6, 7, 8, 9, 10])),
  (3970747567,(11,[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10])),
  (3970886831,(14,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10])),
  (3972565711,(6,[1, 0, 4, 3, 2, 5, 6, 7, 8, 9, 10])),
  (3972566191,(6,[1, 0, 3, 4, 2, 5, 6, 7, 8, 9, 10])),
  (3972713679,(10,[1, 0, 3, 4, 2, 5, 6, 7, 8, 9, 10])),
  (3972836015,(12,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
  (3972836047,(11,[1, 0, 3, 2, 4, 5, 6, 7, 8, 9, 10])),
  (3972836527,(11,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
  (3972844239,(10,[1, 0, 3, 2, 4, 5, 6, 7, 8, 9, 10]))]
theorem sixTripleRouteChunk7_ok : ∀ r∈sixTripleRouteChunk7,
    shapeOrbitValid sixLargeShape r.2.2 ∧ rewireFn r.2.2 (5 : Fin 11)=5 ∧
    (sixTripleUpper r.1).image (rewireMask r.2.2) =
      sixTripleUpper sixTriplePatterns[r.2.1.val] := by
  decide +kernel

def sixTripleRouteChunk8 : List SixTripleRoute := [
  (3972844719,(10,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
  (3972844751,(9,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
  (3972984015,(13,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
  (3974934191,(14,[0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10])),
  (3974942415,(13,[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10])),
  (4001925359,(5,[0, 1, 4, 2, 3, 5, 6, 7, 8, 9, 10])),
  (4004162287,(13,[0, 1, 4, 2, 3, 5, 6, 7, 8, 9, 10])),
  (4004170991,(14,[0, 1, 4, 2, 3, 5, 6, 7, 8, 9, 10])),
  (4006390511,(14,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10])),
  (4006399215,(13,[1, 0, 4, 2, 3, 5, 6, 7, 8, 9, 10]))]
theorem sixTripleRouteChunk8_ok : ∀ r∈sixTripleRouteChunk8,
    shapeOrbitValid sixLargeShape r.2.2 ∧ rewireFn r.2.2 (5 : Fin 11)=5 ∧
    (sixTripleUpper r.1).image (rewireMask r.2.2) =
      sixTripleUpper sixTriplePatterns[r.2.1.val] := by
  decide +kernel

def sixTripleRouteChunk9 : List SixTripleRoute := [
  (4008636143,(15,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]))]
theorem sixTripleRouteChunk9_ok : ∀ r∈sixTripleRouteChunk9,
    shapeOrbitValid sixLargeShape r.2.2 ∧ rewireFn r.2.2 (5 : Fin 11)=5 ∧
    (sixTripleUpper r.1).image (rewireMask r.2.2) =
      sixTripleUpper sixTriplePatterns[r.2.1.val] := by
  decide +kernel

def sixTripleRoutes : List SixTripleRoute := sixTripleRouteChunk0 ++ sixTripleRouteChunk1 ++ sixTripleRouteChunk2 ++ sixTripleRouteChunk3 ++ sixTripleRouteChunk4 ++ sixTripleRouteChunk5 ++ sixTripleRouteChunk6 ++ sixTripleRouteChunk7 ++ sixTripleRouteChunk8 ++ sixTripleRouteChunk9
theorem sixTriple_route_raw :
    sixTripleRoutes.map Prod.fst = sixTripleRawAtlas := by decide +kernel

theorem sixTriple_route_sound (r : SixTripleRoute) (h : r∈sixTripleRoutes) :
    shapeOrbitValid sixLargeShape r.2.2 ∧ rewireFn r.2.2 (5 : Fin 11)=5 ∧
    (sixTripleUpper r.1).image (rewireMask r.2.2) =
      sixTripleUpper sixTriplePatterns[r.2.1.val] := by
  simp only [sixTripleRoutes,List.mem_append] at h
  rcases h with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)
  · exact sixTripleRouteChunk0_ok r h
  · exact sixTripleRouteChunk1_ok r h
  · exact sixTripleRouteChunk2_ok r h
  · exact sixTripleRouteChunk3_ok r h
  · exact sixTripleRouteChunk4_ok r h
  · exact sixTripleRouteChunk5_ok r h
  · exact sixTripleRouteChunk6_ok r h
  · exact sixTripleRouteChunk7_ok r h
  · exact sixTripleRouteChunk8_ok r h
  · exact sixTripleRouteChunk9_ok r h

#print axioms sixTriple_route_sound
end UnionClosedBoundary.FiniteMask
