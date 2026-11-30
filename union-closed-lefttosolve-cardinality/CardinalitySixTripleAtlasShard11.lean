import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard44Trace : SixTripleTrace :=
  .forceUnion 1 8 (.forceUnion 3 8 (.split 6 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 1 7
  (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 20 (.badScore 2)))))) (.forceUnion 1 18
  (.forceUnion 8 18 (.forceScore 1 7 (.forbidScore 1 13 (.badScore 2)))))) (.forceUnion 3 17 (.forceUnion 8 17
  (.forceScore 2 7 (.forceScore 2 13 (.forbidScore 1 14 (.badScore 2))))))) (.forceUnion 1 12 (.forceScore 1 7
  (.forbidScore 1 14 (.forceScore 1 17 (.forceUnion 3 17 (.forceUnion 8 17 (.badScore 1)))))))) (.split 12 (.split
  17 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1 18 (.forceUnion 1 18 (.forceUnion 8 18
  (.badScore 1))))))) (.forceUnion 3 17 (.forceUnion 8 17 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14
  (.badScore 2))))))) (.forceUnion 1 12 (.badScore 1)))) (.forceUnion 1 6 (.forceUnion 6 8 (.split 10 (.split 12
  (.split 17 (.split 18 (.forbidScore 1 13 (.forceScore 1 19 (.forceScore 1 20 (.forceUnion 1 20 (.badScore 0)))))
  (.forceUnion 1 18 (.forceUnion 6 18 (.forceUnion 8 18 (.forbidScore 1 13 (.badScore 2)))))) (.forceUnion 3 17
  (.forceUnion 8 17 (.split 18 (.forbidScore 1 13 (.forceScore 1 20 (.badScore 2))) (.forceUnion 6 18 (.badScore
  2)))))) (.forceUnion 1 12 (.forceScore 1 17 (.forceUnion 3 17 (.forceUnion 8 17 (.badScore 1)))))) (.split 12
  (.split 17 (.forbidScore 1 13 (.forceScore 1 18 (.forceUnion 1 18 (.forceUnion 6 18 (.forceUnion 8 18 (.badScore
  1)))))) (.forceUnion 3 17 (.forceUnion 8 17 (.forbidScore 1 13 (.forceScore 1 18 (.forceUnion 6 18 (.badScore
  2))))))) (.forceUnion 1 12 (.badScore 1))))))))

theorem sixTripleShard44 : UpperAtlasSound sixTripleRawAtlas 3900735754 65589 :=
  upperAtlas_from_check _ _ _ sixTripleShard44Trace (by decide +kernel)

def sixTripleShard45Trace : SixTripleTrace :=
  .forceUnion 1 8 (.forceUnion 3 5 (.forceUnion 3 8 (.forceUnion 5 8 (.split 6 (.split 10 (.split 12 (.split 17
  (.split 18 (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 20 (.forceUnion 1 20 (.badScore 0))))) (.forceUnion
  1 18 (.forceUnion 8 18 (.forbidScore 1 14 (.forceScore 1 20 (.badScore 2)))))) (.forceUnion 3 17 (.forceUnion 5 17
  (.forceUnion 8 17 (.forceScore 2 14 (.forceScore 1 18 (.badScore 2))))))) (.split 17 (.forbidScore 1 14
  (.forceScore 1 18 (.forceUnion 1 18 (.forceUnion 8 18 (.badScore 1))))) (.forceUnion 3 17 (.forceUnion 5 17
  (.forceUnion 8 17 (.forbidScore 1 14 (.forceScore 1 18 (.badScore 2)))))))) (.split 12 (.split 17 (.forbidScore 1
  14 (.forceScore 1 18 (.forceUnion 1 18 (.forceUnion 8 18 (.badScore 1))))) (.forceUnion 3 17 (.forceUnion 5 17
  (.forceUnion 8 17 (.forbidScore 1 14 (.forceScore 1 18 (.badScore 2))))))) (.forceUnion 10 12 (.badScore 1))))
  (.forceUnion 6 8 (.split 10 (.split 12 (.split 17 (.forceScore 0 18 (.forceUnion 1 18 (.forceUnion 6 18 (.badScore
  0)))) (.forceUnion 3 17 (.forceUnion 5 17 (.forceUnion 8 17 (.forceScore 0 18 (.forceUnion 6 18 (.badScore
  0))))))) (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.badScore 1))))) (.split 12 (.split 17
  (.forceScore 1 18 (.forceUnion 1 18 (.forceUnion 6 18 (.forceUnion 8 18 (.badScore 1))))) (.forceUnion 3 17
  (.forceUnion 5 17 (.forceUnion 8 17 (.forceScore 1 18 (.forceUnion 6 18 (.forceUnion 8 18 (.badScore 1))))))))
  (.forceScore 1 17 (.forceUnion 3 17 (.forceUnion 5 17 (.forceUnion 8 17 (.badScore 1))))))))))))

theorem sixTripleShard45 : UpperAtlasSound sixTripleRawAtlas 3900735786 65557 :=
  upperAtlas_from_check _ _ _ sixTripleShard45Trace (by decide +kernel)

def sixTripleShard46Trace : SixTripleTrace :=
  .forceUnion 1 8 (.forceUnion 1 16 (.forceUnion 8 16 (.forceUnion 1 24 (.split 3 (.split 5 (.split 6 (.split 10
  (.forceScore 2 7 (.forceScore 2 11 (.forbidScore 1 12 (.badScore 2)))) (.forceUnion 1 10 (.badScore 1)))
  (.forceUnion 1 6 (.forceUnion 6 8 (.forceUnion 6 16 (.split 10 (.forceScore 2 11 (.forbidScore 1 12 (.badScore
  2))) (.forceUnion 1 10 (.badScore 1))))))) (.forceUnion 5 8 (.forceUnion 5 16 (.split 6 (.split 10 (.forceScore 2
  7 (.forceScore 2 11 (.forbidScore 1 12 (.badScore 2)))) (.forceUnion 1 10 (.badScore 1))) (.forceUnion 1 6
  (.forceUnion 6 8 (.forceUnion 6 16 (.forceScore 0 10 (.forceUnion 1 10 (.badScore 1)))))))))) (.forceUnion 3 8
  (.forceUnion 3 16 (.split 5 (.split 6 (.split 10 (.forceScore 2 7 (.forceScore 2 12 (.forceUnion 1 12 (.badScore
  1)))) (.forceUnion 10 16 (.badScore 1))) (.forceUnion 1 6 (.forceUnion 6 8 (.forceUnion 6 16 (.split 10
  (.forceScore 2 12 (.forceUnion 1 12 (.badScore 1))) (.forceUnion 10 16 (.badScore 1))))))) (.forceUnion 3 5
  (.forceUnion 5 8 (.forceUnion 5 16 (.split 6 (.split 10 (.forceScore 2 12 (.forceUnion 12 16 (.badScore 1)))
  (.forceUnion 10 16 (.badScore 1))) (.forceUnion 6 8 (.forceUnion 6 16 (.split 10 (.forbidScore 0 12 (.badScore 2))
  (.forceUnion 10 16 (.badScore 1))))))))))))))))

theorem sixTripleShard46 : UpperAtlasSound sixTripleRawAtlas 3900801282 21 :=
  upperAtlas_from_check _ _ _ sixTripleShard46Trace (by decide +kernel)

def sixTripleShard47Trace : SixTripleTrace :=
  .forceUnion 1 4 (.split 6 (.split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 7 (.forceScore 0
  11 (.forbidScore 0 13 (.forbidScore 0 14 (.badScore 2))))) (.forceUnion 1 18 (.forceUnion 4 18 (.badScore 2))))
  (.forceUnion 4 17 (.forceScore 2 7 (.forceScore 0 11 (.forbidScore 0 13 (.badScore 2)))))) (.forceUnion 1 12
  (.forbidScore 0 7 (.forceScore 0 11 (.forbidScore 0 14 (.forceScore 0 17 (.forceUnion 4 17 (.badScore 0))))))))
  (.forceUnion 1 10 (.forceUnion 4 10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 7 (.badScore 1)) (.forceUnion
  1 18 (.forceUnion 4 18 (.forceUnion 10 18 (.badScore 2))))) (.forceUnion 4 17 (.split 18 (.forbidScore 0 7
  (.forbidScore 0 13 (.badScore 2))) (.forceUnion 1 18 (.badScore 2))))) (.forceUnion 1 12 (.forbidScore 0 7
  (.badScore 1))))))) (.forceUnion 4 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 7 (.forceScore 0
  11 (.badScore 1))) (.forceUnion 1 18 (.forceUnion 4 18 (.forbidScore 0 7 (.badScore 2))))) (.forceUnion 4 17
  (.forceUnion 9 17 (.forceScore 2 7 (.forceScore 0 11 (.forbidScore 0 14 (.badScore 2))))))) (.split 17
  (.forbidScore 0 7 (.forceScore 0 11 (.badScore 1))) (.forceUnion 4 17 (.forceUnion 9 17 (.forbidScore 0 7
  (.forceScore 0 11 (.badScore 1))))))) (.forceUnion 1 10 (.forceUnion 4 10 (.forceScore 1 7 (.forceScore 1 17
  (.forceUnion 4 17 (.forceUnion 9 17 (.badScore 1)))))))))) (.forceUnion 1 6 (.split 9 (.split 10 (.forceScore 0 11
  (.forbidScore 0 12 (.forbidScore 0 13 (.forbidScore 0 14 (.forceScore 0 17 (.forceUnion 4 17 (.badScore 0)))))))
  (.forceUnion 1 10 (.forceUnion 4 10 (.forbidScore 0 12 (.forbidScore 0 13 (.forceScore 0 17 (.forceUnion 4 17
  (.badScore 0)))))))) (.forceUnion 4 9 (.split 10 (.forceScore 0 11 (.forbidScore 0 12 (.forbidScore 0 14
  (.forceScore 0 17 (.forceUnion 4 17 (.badScore 0)))))) (.forceUnion 1 10 (.forceUnion 4 10 (.forbidScore 0 12
  (.forceScore 0 17 (.forceUnion 4 17 (.badScore 0)))))))))))

theorem sixTripleShard47 : UpperAtlasSound sixTripleRawAtlas 3900735506 65805 :=
  upperAtlas_from_check _ _ _ sixTripleShard47Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
