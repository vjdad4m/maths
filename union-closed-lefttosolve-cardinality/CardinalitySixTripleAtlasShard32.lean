import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard128Trace : SixTripleTrace :=
  .forceUnion 2 4 (.forceUnion 2 8 (.forceUnion 4 8 (.forceUnion 2 12 (.split 16 (.split 3 (.split 5 (.split 9
  (.split 17 (.split 18 (.forbidScore 0 7 (.badScore 1)) (.forceUnion 4 18 (.forceUnion 8 18 (.forbidScore 0 7
  (.badScore 1))))) (.forceUnion 2 17 (.forceUnion 4 17 (.forceUnion 8 17 (.split 18 (.forbidScore 0 7 (.badScore
  1)) (.forceUnion 4 18 (.forceUnion 8 18 (.badScore 2)))))))) (.forceUnion 2 9 (.forceUnion 4 9 (.forceScore 1 7
  (.forceScore 1 17 (.forceUnion 2 17 (.forceUnion 4 17 (.forceUnion 8 17 (.badScore 1))))))))) (.forceUnion 2 5
  (.forceUnion 5 8 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.badScore 1))))))))
  (.forceUnion 3 4 (.forceUnion 3 8 (.split 5 (.split 9 (.split 17 (.split 18 (.forbidScore 0 13 (.forceScore 0 19
  (.forbidScore 0 21 (.badScore 1)))) (.forceUnion 3 18 (.forceUnion 4 18 (.forceUnion 8 18 (.forbidScore 0 13
  (.forbidScore 0 21 (.badScore 1))))))) (.forceUnion 2 17 (.forceUnion 4 17 (.forceUnion 8 17 (.split 18
  (.forbidScore 0 13 (.forbidScore 0 22 (.badScore 1))) (.forceUnion 4 18 (.forceUnion 8 18 (.forbidScore 0 13
  (.badScore 2))))))))) (.forceUnion 4 9 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.forceScore 0 17
  (.forceUnion 8 17 (.forceScore 0 18 (.forceUnion 8 18 (.badScore 1)))))))))) (.forceUnion 5 8 (.split 9
  (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.forceScore 1 17 (.forceUnion 4 17 (.forceScore 0 18
  (.forceUnion 4 18 (.badScore 0)))))))) (.split 17 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.badScore
  1)))) (.forceUnion 2 17 (.forceUnion 4 17 (.forceUnion 8 17 (.forceScore 0 26 (.forceScore 1 18 (.forceUnion 4 18
  (.forbidScore 0 20 (.badScore 1))))))))))))))) (.forceUnion 2 16 (.forceUnion 4 16 (.forceUnion 2 20 (.forceUnion
  8 16 (.forceUnion 2 24 (.forceUnion 4 24 (.split 3 (.split 5 (.forceScore 1 7 (.forceScore 0 9 (.forceUnion 2 9
  (.badScore 1)))) (.forceUnion 2 5 (.forceUnion 5 8 (.badScore 0)))) (.forceUnion 3 4 (.forceUnion 3 8 (.forceUnion
  3 16 (.split 5 (.forbidScore 1 13 (.badScore 2)) (.forceUnion 5 8 (.forceUnion 5 16 (.badScore 0))))))))))))))))))

theorem sixTripleShard128 : UpperAtlasSound sixTripleRawAtlas 3900735765 2 :=
  upperAtlas_from_check _ _ _ sixTripleShard128Trace (by decide +kernel)

def sixTripleShard129Trace : SixTripleTrace :=
  .split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.split 24 (.split 7 (.forbidScore 1 11 (.badScore
  2)) (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 14 (.badScore 2))))) (.forceUnion 1 24 (.badScore 1)))
  (.forceUnion 1 20 (.badScore 2))) (.forceUnion 1 18 (.badScore 2))) (.forceScore 2 7 (.forceScore 2 11
  (.forceScore 2 13 (.forceScore 2 14 (.forbidScore 2 18 (.forceScore 0 19 (.badScore 2)))))))) (.forceUnion 1 12
  (.split 17 (.split 18 (.forbidScore 0 7 (.badScore 1)) (.forceUnion 1 18 (.forceScore 2 7 (.forceScore 0 11
  (.forbidScore 0 14 (.badScore 2)))))) (.split 18 (.split 20 (.forceScore 1 7 (.forceScore 0 11 (.badScore 1)))
  (.forceUnion 1 20 (.badScore 0))) (.forceUnion 1 18 (.badScore 2)))))) (.forceUnion 1 10 (.split 12 (.split 17
  (.split 18 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1 19 (.badScore 2))))) (.forceUnion
  1 18 (.forceUnion 10 18 (.badScore 2)))) (.split 18 (.split 20 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1
  14 (.badScore 2)))) (.forceUnion 1 20 (.badScore 2))) (.forceUnion 1 18 (.badScore 2)))) (.forceUnion 1 12
  (.forceUnion 10 12 (.badScore 1)))))) (.split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.forceScore 1 7
  (.forbidScore 1 11 (.forbidScore 1 13 (.forbidScore 1 14 (.badScore 2))))) (.forceUnion 1 20 (.forceScore 2 7
  (.forceScore 0 11 (.forbidScore 0 13 (.badScore 2)))))) (.forceUnion 1 18 (.forceScore 2 7 (.forceScore 2 11
  (.forceScore 2 13 (.forbidScore 1 14 (.badScore 2))))))) (.forceUnion 9 17 (.forceScore 2 7 (.forceScore 2 11
  (.forceScore 2 13 (.forbidScore 1 14 (.badScore 2))))))) (.forceUnion 1 12 (.split 17 (.forceScore 1 7
  (.forbidScore 1 11 (.forbidScore 0 14 (.forceScore 0 18 (.forceUnion 1 18 (.badScore 2)))))) (.forceUnion 9 17
  (.forceScore 1 7 (.forbidScore 1 11 (.forbidScore 1 14 (.badScore 2)))))))) (.forceUnion 1 10 (.split 12 (.split
  17 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1 18 (.forceUnion 1 18 (.badScore 2))))))
  (.forceUnion 9 17 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14 (.badScore 2)))))) (.forceUnion 1 12
  (.badScore 1)))))

theorem sixTripleShard129 : UpperAtlasSound sixTripleRawAtlas 3900735491 65916 :=
  upperAtlas_from_check _ _ _ sixTripleShard129Trace (by decide +kernel)

def sixTripleShard130Trace : SixTripleTrace :=
  .forceUnion 1 6 (.split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 0 11 (.forbidScore 0 13
  (.forbidScore 0 14 (.forceScore 0 19 (.badScore 2))))) (.forceUnion 1 18 (.forceUnion 6 18 (.badScore 2))))
  (.split 18 (.split 20 (.split 24 (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 14 (.badScore 2))))
  (.forceUnion 1 24 (.badScore 2))) (.forceUnion 1 20 (.badScore 0))) (.forceUnion 1 18 (.badScore 2))))
  (.forceUnion 1 12 (.forceUnion 6 12 (.badScore 0)))) (.forceUnion 1 10 (.forceUnion 6 10 (.split 12 (.split 17
  (.split 18 (.forbidScore 0 13 (.forceScore 0 19 (.forbidScore 0 20 (.badScore 1)))) (.forceUnion 1 18 (.forceUnion
  6 18 (.forceUnion 10 18 (.badScore 2))))) (.split 18 (.split 20 (.forbidScore 1 13 (.forceScore 1 19 (.forceScore
  1 21 (.badScore 2)))) (.forceUnion 1 20 (.badScore 0))) (.forceUnion 1 18 (.forceUnion 6 18 (.badScore 2)))))
  (.forceUnion 1 12 (.forceScore 0 17 (.forceScore 0 18 (.forceUnion 1 18 (.forceUnion 6 18 (.badScore 0))))))))))
  (.split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.split 24 (.forceScore 0 11 (.forbidScore 0 13
  (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1)))))) (.forceUnion 1 24 (.badScore 1)))
  (.forceUnion 1 20 (.badScore 0))) (.forceUnion 1 18 (.forceUnion 6 18 (.forceScore 2 11 (.forceScore 2 13
  (.forbidScore 0 14 (.badScore 2))))))) (.forceUnion 9 17 (.split 18 (.split 20 (.split 24 (.split 11 (.forbidScore
  0 13 (.badScore 2)) (.forbidScore 1 13 (.forbidScore 1 14 (.badScore 2)))) (.forbidScore 1 11 (.badScore 2)))
  (.forceUnion 1 20 (.badScore 2))) (.forceUnion 1 18 (.badScore 2))))) (.forceUnion 1 12 (.forceUnion 6 12
  (.forceScore 0 11 (.forceScore 0 17 (.forceUnion 9 17 (.badScore 1))))))) (.forceUnion 1 10 (.forceUnion 6 10
  (.split 12 (.split 17 (.forbidScore 1 13 (.forceScore 1 18 (.forceUnion 1 18 (.forceUnion 6 18 (.forceUnion 10 18
  (.badScore 1)))))) (.forceUnion 9 17 (.forbidScore 1 13 (.forceScore 1 18 (.forceUnion 1 18 (.badScore 2))))))
  (.forceUnion 1 12 (.badScore 1)))))))

theorem sixTripleShard130 : UpperAtlasSound sixTripleRawAtlas 3900735555 65852 :=
  upperAtlas_from_check _ _ _ sixTripleShard130Trace (by decide +kernel)

def sixTripleShard131Trace : SixTripleTrace :=
  .split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.split 24 (.forbidScore 0 7 (.forceScore 0 11 (.forbidScore
  0 13 (.forbidScore 0 14 (.badScore 2))))) (.forceUnion 1 24 (.forceScore 1 7 (.forceScore 0 11 (.badScore 1)))))
  (.forceUnion 1 20 (.badScore 0))) (.forceUnion 1 18 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 13
  (.forbidScore 0 14 (.badScore 2))))))) (.forceUnion 5 17 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 13
  (.forbidScore 0 14 (.badScore 2))))))) (.forceUnion 1 12 (.split 17 (.forbidScore 0 7 (.forceScore 0 11
  (.forbidScore 0 14 (.forceScore 0 18 (.forceUnion 1 18 (.badScore 2)))))) (.forceUnion 5 17 (.forbidScore 0 7
  (.forceScore 0 11 (.forbidScore 0 14 (.badScore 2)))))))) (.forceUnion 1 10 (.split 12 (.split 17 (.split 18
  (.split 20 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 21 (.badScore
  2)))))) (.forceUnion 1 20 (.forbidScore 0 7 (.forbidScore 0 13 (.badScore 2))))) (.forceUnion 1 18 (.forceUnion 10
  18 (.forceScore 2 7 (.forceScore 2 13 (.forbidScore 1 14 (.badScore 2))))))) (.forceUnion 5 17 (.split 18 (.split
  20 (.split 24 (.split 7 (.forbidScore 1 13 (.badScore 2)) (.forbidScore 0 13 (.forbidScore 0 14 (.badScore 2))))
  (.forceUnion 1 24 (.badScore 1))) (.forceScore 2 7 (.forbidScore 0 13 (.badScore 2)))) (.forceUnion 1 18
  (.badScore 2))))) (.forceUnion 1 12 (.forceUnion 10 12 (.forceScore 1 7 (.forceScore 0 17 (.forceUnion 5 17
  (.badScore 0))))))))

theorem sixTripleShard131 : UpperAtlasSound sixTripleRawAtlas 3900735523 66396 :=
  upperAtlas_from_check _ _ _ sixTripleShard131Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
