import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard168Trace : SixTripleTrace :=
  .forceUnion 1 6 (.split 18 (.split 20 (.split 24 (.split 11 (.forbidScore 0 13 (.forbidScore 0 14 (.forceScore 0
  19 (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 25 (.badScore 2))))))) (.split 13 (.split 14 (.split 19
  (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1)))) (.split 21 (.split 22 (.split 25
  (.forceScore 0 26 (.forbidScore 0 28 (.covered))) (.forbidScore 1 26 (.forbidScore 0 28 (.covered)))) (.forceScore
  0 25 (.badScore 2))) (.forbidScore 0 22 (.forceScore 0 25 (.badScore 2))))) (.forceScore 0 19 (.forbidScore 0 21
  (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1)))))) (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 21
  (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1)))))))) (.forceUnion 1 24 (.forceUnion 2 24 (.split 11
  (.forceScore 2 13 (.forbidScore 0 14 (.badScore 2))) (.forbidScore 1 13 (.forbidScore 1 14 (.badScore 2)))))))
  (.forceUnion 1 20 (.forceUnion 2 20 (.badScore 0)))) (.forceUnion 1 18 (.forceUnion 6 18 (.split 20 (.split 24
  (.split 11 (.forbidScore 0 13 (.badScore 2)) (.split 13 (.forceScore 2 14 (.forbidScore 0 21 (.forceScore 0 25
  (.badScore 2)))) (.forbidScore 0 14 (.forbidScore 0 21 (.forceScore 0 25 (.badScore 2)))))) (.forceUnion 1 24
  (.badScore 2))) (.forceUnion 1 20 (.badScore 2))))))

theorem sixTripleShard168 : UpperAtlasSound sixTripleRawAtlas 3900735567 202544 :=
  upperAtlas_from_check _ _ _ sixTripleShard168Trace (by decide +kernel)

def sixTripleShard169Trace : SixTripleTrace :=
  .forceUnion 1 6 (.forceUnion 2 17 (.split 18 (.split 20 (.split 24 (.split 11 (.split 13 (.forceScore 2 14
  (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 25 (.badScore 2))))) (.forbidScore 0 14 (.forbidScore 0 21
  (.forbidScore 0 22 (.forceScore 0 25 (.badScore 2)))))) (.split 13 (.split 14 (.forbidScore 2 21 (.forbidScore 2
  22 (.forbidScore 2 25 (.forbidScore 2 26 (.forbidScore 0 28 (.covered)))))) (.split 21 (.split 22 (.split 25
  (.forceScore 0 26 (.forbidScore 0 28 (.covered))) (.forbidScore 1 26 (.forbidScore 0 28 (.covered)))) (.forceScore
  0 25 (.badScore 2))) (.forbidScore 0 22 (.forceScore 0 25 (.badScore 2))))) (.split 14 (.split 21 (.split 22
  (.split 25 (.forceScore 0 26 (.forbidScore 0 28 (.covered))) (.forbidScore 1 26 (.forbidScore 0 28 (.covered))))
  (.forceScore 0 25 (.badScore 2))) (.forbidScore 0 22 (.forceScore 0 25 (.badScore 2)))) (.forbidScore 0 21
  (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1))))))) (.forceUnion 1 24 (.forceUnion 2 24 (.badScore 2))))
  (.forceUnion 1 20 (.forceUnion 2 20 (.badScore 2)))) (.forceUnion 6 18 (.forceScore 2 11 (.forceScore 2 13
  (.forceScore 2 14 (.forbidScore 2 20 (.forbidScore 2 21 (.forbidScore 2 24 (.forceScore 0 25 (.badScore
  2)))))))))))

theorem sixTripleShard169 : UpperAtlasSound sixTripleRawAtlas 3900866639 71472 :=
  upperAtlas_from_check _ _ _ sixTripleShard169Trace (by decide +kernel)

def sixTripleShard170Trace : SixTripleTrace :=
  .forceUnion 1 6 (.forceUnion 1 12 (.forceUnion 2 12 (.split 17 (.forceScore 0 11 (.forceScore 0 18 (.forceUnion 1
  18 (.forceUnion 6 18 (.badScore 0))))) (.forceUnion 2 17 (.split 18 (.forceScore 0 11 (.forbidScore 0 20
  (.forbidScore 0 21 (.forbidScore 0 22 (.badScore 1))))) (.forceUnion 6 18 (.forceScore 0 11 (.forbidScore 0 20
  (.forbidScore 0 21 (.forceScore 0 24 (.forceUnion 1 24 (.badScore 1))))))))))))

theorem sixTripleShard170 : UpperAtlasSound sixTripleRawAtlas 3900739663 67376 :=
  upperAtlas_from_check _ _ _ sixTripleShard170Trace (by decide +kernel)

def sixTripleShard171Trace : SixTripleTrace :=
  .forceUnion 1 6 (.forceUnion 1 10 (.forceUnion 6 10 (.split 12 (.split 17 (.split 18 (.split 20 (.split 24 (.split
  13 (.split 19 (.forbidScore 0 21 (.badScore 1)) (.split 21 (.forceScore 1 22 (.forceScore 0 25 (.badScore 1)))
  (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1))))) (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1))))
  (.forceUnion 1 24 (.badScore 1))) (.forceUnion 1 20 (.forceUnion 2 20 (.badScore 0)))) (.forceUnion 1 18
  (.forceUnion 6 18 (.forceUnion 10 18 (.split 20 (.split 24 (.split 13 (.forbidScore 2 21 (.forbidScore 1 25
  (.forbidScore 0 28 (.covered)))) (.forbidScore 0 21 (.badScore 1))) (.forceUnion 1 24 (.badScore 1))) (.forceUnion
  1 20 (.badScore 2))))))) (.forceUnion 2 17 (.split 18 (.split 20 (.split 24 (.split 13 (.split 21 (.split 22
  (.forbidScore 1 25 (.forbidScore 1 26 (.forbidScore 0 28 (.covered)))) (.split 25 (.forceScore 0 26 (.forbidScore
  0 28 (.covered))) (.forbidScore 1 26 (.forbidScore 0 28 (.covered))))) (.split 22 (.split 25 (.forceScore 0 26
  (.forbidScore 0 28 (.covered))) (.forbidScore 1 26 (.forbidScore 0 28 (.covered)))) (.forceScore 0 25 (.badScore
  2)))) (.split 21 (.forceScore 1 22 (.forceScore 0 25 (.badScore 1))) (.forbidScore 0 22 (.forceScore 0 25
  (.badScore 1))))) (.forceUnion 1 24 (.forceUnion 2 24 (.badScore 1)))) (.forceUnion 1 20 (.forceUnion 2 20
  (.forbidScore 0 13 (.badScore 2))))) (.forceUnion 6 18 (.forceUnion 10 18 (.forceScore 2 13 (.forbidScore 2 20
  (.forbidScore 2 21 (.forbidScore 1 24 (.forbidScore 1 25 (.forbidScore 0 28 (.covered)))))))))))) (.forceUnion 1
  12 (.split 17 (.split 18 (.forceScore 0 19 (.forbidScore 0 20 (.badScore 1))) (.forceUnion 1 18 (.forceUnion 6 18
  (.forceUnion 10 18 (.forbidScore 0 20 (.badScore 1)))))) (.forceUnion 2 17 (.split 18 (.split 20 (.forceScore 1 21
  (.forbidScore 0 22 (.badScore 1))) (.forceUnion 1 20 (.badScore 0))) (.forceUnion 6 18 (.forceUnion 10 18 (.split
  20 (.forceScore 1 21 (.forceScore 0 24 (.badScore 1))) (.forceUnion 1 20 (.badScore 0))))))))))))

theorem sixTripleShard171 : UpperAtlasSound sixTripleRawAtlas 3900736591 66352 :=
  upperAtlas_from_check _ _ _ sixTripleShard171Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
