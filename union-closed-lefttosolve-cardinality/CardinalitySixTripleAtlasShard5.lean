import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard20Trace : SixTripleTrace :=
  .split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.split 24 (.split 7 (.forbidScore 1 11 (.badScore
  2)) (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 14 (.badScore 2))))) (.forceUnion 2 24 (.badScore 1)))
  (.forceUnion 2 20 (.badScore 2))) (.forceUnion 3 18 (.badScore 2))) (.forceUnion 2 17 (.badScore 2))) (.forceUnion
  2 12 (.split 17 (.split 18 (.forbidScore 0 7 (.badScore 1)) (.forceUnion 3 18 (.forceScore 2 7 (.forceScore 0 11
  (.forbidScore 0 13 (.badScore 2)))))) (.forceUnion 2 17 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 13
  (.forceScore 0 18 (.forbidScore 0 21 (.badScore 1)))))))))) (.forceUnion 3 10 (.split 12 (.split 17 (.split 18
  (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1 19 (.badScore 2))))) (.forceUnion 3 18
  (.forceUnion 10 18 (.badScore 2)))) (.forceUnion 2 17 (.forceScore 2 7 (.forceScore 2 13 (.forceScore 2 14
  (.forceScore 1 18 (.forceUnion 10 18 (.badScore 1)))))))) (.forceUnion 2 12 (.forceScore 1 7 (.forceScore 1 19
  (.forceScore 1 21 (.forceScore 1 22 (.forbidScore 0 13 (.badScore 2)))))))))) (.forceUnion 2 9 (.split 10 (.split
  12 (.split 17 (.split 18 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1 19 (.badScore
  2))))) (.forceUnion 3 18 (.forceScore 2 7 (.forceScore 2 13 (.forbidScore 1 14 (.badScore 2)))))) (.forceUnion 2
  17 (.forceUnion 9 17 (.badScore 2)))) (.forceUnion 2 12 (.forceUnion 9 12 (.forceScore 1 7 (.forceScore 1 17
  (.forceUnion 2 17 (.forceUnion 9 17 (.badScore 1)))))))) (.split 12 (.split 17 (.forceScore 1 7 (.forceScore 1 19
  (.forceScore 1 21 (.forceScore 1 22 (.forceScore 2 13 (.forbidScore 1 14 (.badScore 2))))))) (.forceUnion 2 17
  (.forceUnion 9 17 (.forceScore 1 7 (.forceScore 1 21 (.badScore 2)))))) (.forceUnion 2 12 (.forceUnion 9 12
  (.badScore 1))))))

theorem sixTripleShard20 : UpperAtlasSound sixTripleRawAtlas 3900735500 65907 :=
  upperAtlas_from_check _ _ _ sixTripleShard20Trace (by decide +kernel)

def sixTripleShard21Trace : SixTripleTrace :=
  .forceUnion 3 6 (.split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 0 11 (.forbidScore 0 13
  (.forbidScore 0 14 (.forceScore 0 19 (.badScore 2))))) (.forceUnion 3 18 (.forceUnion 6 18 (.badScore 2))))
  (.forceUnion 2 17 (.forceScore 2 11 (.forceScore 2 13 (.forceScore 2 14 (.forceScore 0 18 (.forceUnion 6 18
  (.badScore 0)))))))) (.forceUnion 2 12 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26
  (.forbidScore 1 13 (.badScore 2)))))))) (.forceUnion 3 10 (.forceUnion 6 10 (.split 12 (.split 17 (.split 18
  (.forbidScore 0 13 (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1)))) (.forceUnion 3 18 (.forceUnion 6 18
  (.forceUnion 10 18 (.badScore 2))))) (.forceUnion 2 17 (.split 18 (.split 20 (.forbidScore 1 13 (.forceScore 1 21
  (.badScore 2))) (.forceUnion 2 20 (.forceUnion 17 20 (.badScore 0)))) (.forceUnion 6 18 (.forceUnion 10 18
  (.badScore 2)))))) (.split 17 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.badScore 1)))) (.forceUnion
  2 17 (.split 18 (.forceScore 0 25 (.forceScore 0 26 (.badScore 1))) (.forceUnion 6 18 (.forceUnion 10 18
  (.forceScore 0 25 (.badScore 2))))))))))) (.forceUnion 2 9 (.split 10 (.split 12 (.split 17 (.split 18 (.split 20
  (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 21 (.badScore 2))))) (.forceUnion 2 20
  (.forbidScore 0 13 (.forbidScore 0 14 (.badScore 2))))) (.forceUnion 3 18 (.forceUnion 6 18 (.forceScore 2 13
  (.forbidScore 0 14 (.badScore 2)))))) (.forceUnion 2 17 (.forceUnion 9 17 (.forceScore 2 13 (.forceScore 2 14
  (.forceScore 1 18 (.forceUnion 6 18 (.badScore 2)))))))) (.forceUnion 2 12 (.forceUnion 9 12 (.forceScore 0 19
  (.forceScore 0 25 (.forceScore 0 26 (.badScore 1))))))) (.forceUnion 6 10 (.split 12 (.split 17 (.forceScore 1 19
  (.forceScore 1 21 (.forceScore 1 22 (.forbidScore 0 13 (.forceScore 0 18 (.badScore 2)))))) (.forceUnion 2 17
  (.forceUnion 9 17 (.forceScore 1 21 (.forceScore 1 22 (.badScore 2)))))) (.forceUnion 9 12 (.forceScore 1 17
  (.forceUnion 2 17 (.forceUnion 9 17 (.badScore 1))))))))))

theorem sixTripleShard21 : UpperAtlasSound sixTripleRawAtlas 3900735564 65843 :=
  upperAtlas_from_check _ _ _ sixTripleShard21Trace (by decide +kernel)

def sixTripleShard22Trace : SixTripleTrace :=
  .forceUnion 2 5 (.split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 0 11 (.forbidScore 0 13
  (.forbidScore 0 14 (.forceScore 0 19 (.badScore 2))))) (.forceUnion 3 18 (.forceScore 2 11 (.forceScore 2 13
  (.forbidScore 0 14 (.badScore 2)))))) (.forceUnion 2 17 (.forceUnion 5 17 (.badScore 2)))) (.forceUnion 2 12
  (.forceUnion 5 12 (.forceScore 0 11 (.forceScore 0 17 (.forceUnion 2 17 (.forceUnion 5 17 (.badScore 0))))))))
  (.forceUnion 3 10 (.split 12 (.split 17 (.split 18 (.split 20 (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1
  19 (.forceScore 1 21 (.badScore 2))))) (.forceUnion 2 20 (.forceUnion 5 20 (.badScore 0)))) (.forceUnion 3 18
  (.forceUnion 10 18 (.forceScore 2 13 (.forbidScore 1 14 (.badScore 2)))))) (.forceUnion 2 17 (.forceUnion 5 17
  (.forceScore 2 13 (.forceScore 2 14 (.forceScore 0 18 (.forceUnion 10 18 (.badScore 2)))))))) (.forceUnion 2 12
  (.forceUnion 5 12 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.badScore 1))))))))) (.forceUnion 2 9
  (.forceUnion 5 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0
  21 (.badScore 1)))) (.forceUnion 3 18 (.split 20 (.forbidScore 1 14 (.forceScore 1 21 (.badScore 2))) (.forceUnion
  2 20 (.forceUnion 5 20 (.badScore 0)))))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 9 17 (.badScore 2)))))
  (.forceUnion 2 12 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.badScore 1)))))) (.split 12 (.split 17
  (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.forbidScore 0 14 (.forceScore 0 18 (.badScore 2))))))
  (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 9 17 (.forceScore 1 22 (.badScore 2)))))) (.forceUnion 2 12
  (.forceScore 1 17 (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 9 17 (.badScore 1)))))))))))

theorem sixTripleShard22 : UpperAtlasSound sixTripleRawAtlas 3900735532 65875 :=
  upperAtlas_from_check _ _ _ sixTripleShard22Trace (by decide +kernel)

def sixTripleShard23Trace : SixTripleTrace :=
  .forceUnion 2 5 (.split 9 (.split 10 (.split 12 (.split 17 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25
  (.forceScore 0 26 (.forceScore 2 13 (.forbidScore 0 14 (.badScore 2))))))) (.forceUnion 2 17 (.forceUnion 5 17
  (.forceScore 0 11 (.forceScore 0 25 (.badScore 2)))))) (.forceUnion 2 12 (.forceUnion 5 12 (.badScore 0))))
  (.forceUnion 3 10 (.forceUnion 6 10 (.split 12 (.split 17 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26
  (.forbidScore 1 13 (.forceScore 1 18 (.badScore 2)))))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceScore 0 25
  (.forceScore 0 26 (.badScore 2)))))) (.forceUnion 5 12 (.forceScore 0 17 (.forceUnion 2 17 (.forceUnion 5 17
  (.badScore 0))))))))) (.forceUnion 2 9 (.forceUnion 5 9 (.split 10 (.split 12 (.split 17 (.forceScore 0 19
  (.forceScore 0 25 (.forceScore 0 26 (.forbidScore 1 14 (.forceScore 1 18 (.badScore 2)))))) (.forceUnion 2 17
  (.forceUnion 5 17 (.forceUnion 9 17 (.forceScore 0 26 (.badScore 2)))))) (.forceUnion 2 12 (.forceScore 0 17
  (.forceUnion 2 17 (.forceUnion 5 17 (.badScore 0)))))) (.forceUnion 6 10 (.split 12 (.split 17 (.forceScore 0 19
  (.forceScore 0 25 (.forceScore 0 26 (.badScore 1)))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 9 17
  (.forceScore 0 26 (.forceScore 1 18 (.forceUnion 6 18 (.badScore 2)))))))) (.split 17 (.forceScore 0 18
  (.forceUnion 3 18 (.forceUnion 6 18 (.badScore 0)))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 9 17
  (.forceScore 0 18 (.forceUnion 6 18 (.badScore 0)))))))))))))

theorem sixTripleShard23 : UpperAtlasSound sixTripleRawAtlas 3900735596 65811 :=
  upperAtlas_from_check _ _ _ sixTripleShard23Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
